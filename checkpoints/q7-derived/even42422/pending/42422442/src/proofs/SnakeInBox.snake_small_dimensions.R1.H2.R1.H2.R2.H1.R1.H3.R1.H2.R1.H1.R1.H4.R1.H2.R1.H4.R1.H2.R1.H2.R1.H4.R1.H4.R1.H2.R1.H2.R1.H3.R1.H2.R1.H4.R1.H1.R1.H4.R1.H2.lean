import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s22031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297942725255005323292) (lf 57349) (lf 57349)) (node (lf 2039991) (lf 1117004869988352054) (lf 2039991) (lf 2039991)) (node (lf 1990887) (lf 1130537662861443182) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 112711552835717) (lf 1116988375703076894) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581121) (lf 1144050658485190732) (lf 1581121) (lf 1581121)) (node (lf 15638241481) (lf 134148203937800) (lf 15638241481) (lf 15638241481)) (lf 3285391)) (node (node (lf 303139) (lf 7822320299542938452008) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 1130534357749841932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990771) (lf 8560226076996030562318) (lf 1990771) (lf 1990771)) (lf 900827139132686376)) (node (node (lf 7315234829) (lf 1117015864433705004) (lf 7315234829) (lf 7315234829)) (node (lf 16376307908) (lf 1130517866820010022) (lf 16376307908) (lf 16376307908)) (node (lf 141303956283625) (lf 1153049061109858372) (lf 141303956283625) (lf 141303956283625)) (lf 954875276826345539))) (node (node (node (lf 1597579) (lf 8265006121918684200988) (lf 1597579) (lf 1597579)) (node (lf 1548459) (lf 1117004870659440704) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 140746883694600) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 86871016292486) (lf 9298059819944828796958) (lf 86871016292486) (lf 86871016292486)) (node (lf 125907840344261) (lf 1144050659827368032) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429720636300764741676) (lf 936825693675880460) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3441023)) (node (node (lf 8412526040113757855906) (lf 1117015864165269544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 1062934733740933134) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 90165859352598) (lf 139104664576181) (lf 139104664576181)) (lf 1008900885470511148)) (node (node (lf 131404458746023) (lf 1116998272381616174) (lf 131404458746023) (lf 131404458746023)) (node (lf 53332287348809) (lf 1130531062973005892) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609606910140) (lf 1098992666073038928) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 136353670258772))) (node (node (node (lf 107763146522757) (lf 136349911466012) (lf 107763146522757) (lf 107763146522757)) (node (lf 8389140541) (lf 1117015865775882304) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 114354578161672) (lf 7986815079) (lf 7986815079)) (lf 3227975)) (node (node (lf 115460667555987) (lf 7084324435803647606824) (lf 115460667555987) (lf 115460667555987)) (node (lf 98531217785703672605851654) (lf 138001863180296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 7674737324360576057356) (lf 139104127590573) (lf 139104127590573)) (lf 954848888547205148)) (node (node (lf 8486322024707362447522) (lf 7084369473998944649260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028331806735) (lf 17181925396) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023543) (lf 936838888352776228) (lf 2023543) (lf 2023543)) (lf 954862087988478004)) (node (node (lf 3691421747) (lf 9371909855430677545006) (lf 3691421747) (lf 3691421747)) (node (lf 794701) (lf 1130538759688732742) (lf 794701) (lf 794701)) (lf 141304358969569) (lf 6198817663272125448220))) (node (node (node (lf 4899282953) (lf 7379454321087469649950) (lf 4899282953) (lf 4899282953)) (node (lf 8523358271) (lf 9298113886230101524552) (lf 8523358271) (lf 8523358271)) (node (lf 16577781959) (lf 140750642249736) (lf 16577781959) (lf 16577781959)) (lf 3539297)) (node (node (lf 1302559) (lf 1116988376374165544) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 17181925384) (lf 48933703852103) (lf 48933703852103)) (node (lf 1144045712696983726) (lf 936826793187524622) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 954849988058832926)) (node (node (lf 128104447402149) (lf 9298059827641410191404) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 1130512369127571492) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 1044926379995103270) (lf 135805995245751) (lf 135805995245751)) (lf 109962102161480)) (node (node (lf 1098981675319574692) (lf 1135043457619820596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288977) (lf 129752774836312) (lf 6510288977) (lf 6510288977)) (lf 3219847) (lf 9371702679952213475356)))) (node (node (node (node (lf 286739) (lf 1116991674103791644) (lf 286739) (lf 286739)) (node (lf 1482921) (lf 9298167919530025418806) (lf 1482921) (lf 1482921)) (node (lf 1990851) (lf 140754334695542) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 918828891447050372) (lf 7379517371482252951582) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 565315) (lf 1008923970718318670) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 140753058463752) (lf 15638012073) (lf 15638012073)) (lf 3195253)) (node (node (lf 1400995) (lf 9298059825442386935848) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747652) (lf 738675560569667598) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662515) (lf 140747018534926) (lf 16443662515) (lf 16443662515)) (lf 1008898686447255592)) (node (node (lf 1062944631225090188) (lf 1144050656337707052) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254295) (lf 1062940781927301158) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315284712) (lf 8560226107782356140102) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 136353132675139))) (node (node (node (lf 1409359877) (lf 7527172387765978988572) (lf 1409359877) (lf 1409359877)) (node (lf 1564843) (lf 1008911876090347584) (lf 1564843) (lf 1564843)) (node (lf 16443580645) (lf 747675606019325960) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 783713206178758790) (lf 9298077834343338311710) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 125907571875973) (lf 137998104625160) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726093) (lf 76971719704588) (lf 15906726093) (lf 15906726093)) (lf 734173611149213724)) (node (node (lf 1368103) (lf 9372080988917983051816) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 140747891392526) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 1098992666072973334) (lf 139104933028021) (lf 139104933028021)) (lf 1144008874291871788)) (node (node (lf 1071952929991475342) (lf 7896107279136445759534) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549291054346960968) (lf 1130537660042870852) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 210015244632126) (lf 9076861048134287851600) (lf 210015244632126) (lf 210015244632126)) (lf 1135023662652096579))) (node (node (node (lf 2617319431) (lf 9298113862040845713436) (lf 2617319431) (lf 2617319431)) (node (lf 12953559213) (lf 1144050657679884352) (lf 12953559213) (lf 12953559213)) (node (lf 7449927751) (lf 5905760264) (lf 7449927751) (lf 7449927751)) (lf 3457359)) (node (node (lf 10182981059645083369476) (lf 7895981175048344272936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 127007083520135) (lf 138002668584968) (lf 127007083520135) (lf 127007083520135)) (node (lf 1957999) (lf 1153030365653811212) (lf 1957999) (lf 1957999)) (lf 136349911375900)) (node (node (lf 1384489) (lf 1116992774689177644) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 16845045782) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 9002947946860493013028) (lf 69826975031351) (lf 69826975031351)) (lf 1135007172595253302)) (node (node (lf 12282388627) (lf 1135043457217167406) (lf 12282388627) (lf 12282388627)) (node (lf 1024085) (lf 1044949473161969744) (lf 1024085) (lf 1024085)) (lf 141304358772929) (lf 9371657643955939688476))) (node (node (node (lf 11476787339) (lf 9297915704756752678942) (lf 11476787339) (lf 11476787339)) (node (lf 8523341871) (lf 1117015866312753224) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1098987168514752520) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 1288063580368977934) (lf 8264952085320225423400) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 48933166964745) (lf 85221546573836) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248936169) (lf 7674593210272011567118) (lf 17248936169) (lf 17248936169)) (lf 136350381883422)) (node (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1044925283906158628) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 7674737355146901635140) (lf 135805189939383) (lf 135805189939383)) (lf 954873085252239432)) (node (node (lf 11437512784544503578646) (lf 7822284278442500816950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821457) (lf 138005219033176) (lf 17248821457) (lf 17248821457)) (lf 3482023) (lf 7379472334386467536924)))) (node (node (node (node (lf 1335429) (lf 1116992773615435804) (lf 1335429) (lf 1335429)) (node (lf 16711688361) (lf 7822320312737077985344) (lf 16711688361) (lf 16711688361)) (node (lf 1876069) (lf 747674506507681800) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 1171471) (lf 7379562407478526738462) (lf 1171471) (lf 1171471)) (node (lf 1663171) (lf 1117015867118059604) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 7231763265011608305676) (lf 15906726091) (lf 15906726091)) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 8265060171711282511912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557309112518) (lf 882790748645785614) (lf 127557309112518) (lf 127557309112518)) (node (lf 9224480056519836713138) (lf 107758045659156) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 810742501865848876)) (node (node (lf 1433647) (lf 7379517380278345973806) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 1130538757541249062) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 1044943972181147718) (lf 2056427) (lf 2056427)) (lf 116553870327875))) (node (node (node (lf 2483134469) (lf 9371846795140289593372) (lf 2483134469) (lf 2483134469)) (node (lf 2056371) (lf 8265096213702441074752) (lf 2056371) (lf 2056371)) (node (lf 15906676933) (lf 78071231266824) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 663567) (lf 8265105202209998159902) (lf 663567) (lf 663567)) (node (lf 7822338331541218279556) (lf 16844488712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307900154029) (lf 7231871351402665394188) (lf 130307900154029) (lf 130307900154029)) (lf 774704902311346204)) (node (node (lf 88859811120682653817520134) (lf 7527055302971760164908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 107762541953044) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664330421) (lf 140753863868438) (lf 139104664330421) (lf 139104664330421)) (lf 918829992434565166)) (node (node (lf 3154485289) (lf 1117004869451481134) (lf 3154485289) (lf 3154485289)) (node (lf 1826971) (lf 1130517868967493702) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 140753863868504) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 136354475827296))) (node (node (node (lf 2617434119) (lf 9298122869240100470812) (lf 2617434119) (lf 2617434119)) (node (lf 12684992669) (lf 1117004871196311624) (lf 12684992669) (lf 12684992669)) (node (lf 6912794663) (lf 936839987327189000) (lf 6912794663) (lf 6912794663)) (lf 3211609)) (node (node (lf 10256777044239291965458) (lf 6641611585233067819048) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1035937878814244998) (lf 138004279394312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503516619794991923246) (lf 9002947933666353479692) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 774706001822973982)) (node (node (lf 2751782921) (lf 8265006130714777223212) (lf 2751782921) (lf 2751782921)) (node (lf 5436448841) (lf 138004682096662) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538359) (lf 1107975676206186532) (lf 136905775538359) (lf 136905775538359)) (lf 1008911876090257472)) (node (node (lf 64324987297813) (lf 8265006135112823734324) (lf 64324987297813) (lf 64324987297813)) (node (lf 1024029) (lf 1071971070926241872) (lf 1024029) (lf 1024029)) (lf 17249050849) (lf 7379454319987958022172))) (node (node (node (lf 1946263563) (lf 7379472335485979164702) (lf 1946263563) (lf 1946263563)) (node (lf 12953575583) (lf 9372081006510169096264) (lf 12953575583) (lf 12953575583)) (node (lf 13282128667113555558440) (lf 1044949469739221000) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342697)) (node (node (lf 15100797085) (lf 7527136365566029725736) (lf 15100797085) (lf 15100797085)) (node (lf 44535120437257) (lf 1130511268005314572) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709713) (lf 882783598196326414) (lf 15906709713) (lf 15906709713)) (lf 1144003926154002462)) (node (node (lf 15772000427) (lf 1008900880974069804) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 1130537657895387172) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150697582724241866934) (lf 1153030369411907652) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 136352864952392)) (node (node (lf 1107989974220161190) (lf 9371810780636921724982) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 827427) (lf 1130537662458789992) (lf 827427) (lf 827427)) (lf 3260681) (lf 9297933718055750565916)))) (node (node (node (node (lf 1335431) (lf 7527136358968959959068) (lf 1335431) (lf 1335431)) (node (lf 499763) (lf 918839882334961728) (lf 499763) (lf 499763)) (node (lf 7047258149) (lf 76971719622664) (lf 7047258149) (lf 7047258149)) (lf 3260711)) (node (node (lf 43433863667727) (lf 1116998271307874334) (lf 43433863667727) (lf 43433863667727)) (node (lf 97926681115943860034904130) (lf 9298167937122211463254) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224444023324234301610) (lf 8707502790911056789516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325)) (node (node (lf 125905692598437) (lf 136350716772392) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772246155) (lf 1130517865209397262) (lf 15772246155) (lf 15772246155)) (node (lf 13724904574675183108148) (lf 1108015258624950292) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 900827139401121836)) (node (node (lf 61026049777679) (lf 864786791201767470) (lf 61026049777679) (lf 61026049777679)) (node (lf 135254360342726) (lf 936856485035114564) (lf 135254360342726) (lf 135254360342726)) (node (lf 139104664527037) (lf 1153055658313941062) (lf 139104664527037) (lf 139104664527037)) (lf 138546787237955))) (node (node (node (lf 4630814725) (lf 1117004868243521564) (lf 4630814725) (lf 4630814725)) (node (lf 9224227824150015983770) (lf 8265105220901695832128) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15369543845) (lf 1098956382188716040) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 663561) (lf 9371954882630858309662) (lf 663561) (lf 663561)) (node (lf 1630279) (lf 137999715434504) (lf 1630279) (lf 1630279)) (node (lf 16980484301) (lf 7305793435686459179020) (lf 16980484301) (lf 16980484301)) (lf 900805692213452828)) (node (node (lf 100616656707719) (lf 7527082324569524437036) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062962225558880396) (lf 138004279394324) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298276040563618382004) (lf 7674728330355460833316) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1008901984982138926)) (node (node (lf 4362444841) (lf 9298113871936450363438) (lf 4362444841) (lf 4362444841)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (node (lf 141304359002361) (lf 1153056760375722092) (lf 141304359002361) (lf 141304359002361)) (lf 138555109113923))) (node (node (node (lf 13355835527) (lf 9372080982320913285148) (lf 13355835527) (lf 13355835527)) (node (lf 1564735) (lf 963880277192065096) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 936856480001851400) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 1302683) (lf 783718699374067752) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 138004682096648) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 1153049057351761932) (lf 16040911023) (lf 16040911023)) (lf 900827138461597726)) (node (node (lf 7046766629) (lf 7527172396562072010796) (lf 7046766629) (lf 7046766629)) (node (lf 14027432137) (lf 1130494776941264932) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440087) (lf 882796792335859750) (lf 136905775440087) (lf 136905775440087)) (lf 1135012667535679552)) (node (node (lf 134702322573477) (lf 8265060178308352278580) (lf 134702322573477) (lf 134702322573477)) (node (lf 17114587351) (lf 140751448268880) (lf 17114587351) (lf 17114587351)) (lf 17248821441) (lf 7895963154052764991516))) (node (node (node (lf 5167751181) (lf 1116987276191432734) (lf 5167751181) (lf 5167751181)) (node (lf 17114325175) (lf 9371900864724097204300) (lf 17114325175) (lf 17114325175)) (node (lf 15638257865) (lf 140751447654408) (lf 15638257865) (lf 15638257865)) (lf 3309933)) (node (node (lf 1581213) (lf 1116998271978962984) (lf 1581213) (lf 1581213)) (node (lf 57730333810761) (lf 137998105247756) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857723298000) (lf 891790797451083790) (lf 130857723298000) (lf 130857723298000)) (lf 810740302842593320)) (node (node (lf 8633859947400709554314) (lf 1117009267363840044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134154714497220) (lf 1130511269750145062) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905775554793) (lf 1153035866970128452) (lf 136905775554793) (lf 136905775554793)) (lf 1144024267454660680)) (node (node (lf 12953510057) (lf 9298059833138968330294) (lf 12953510057) (lf 12953510057)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (lf 3195157) (lf 7527055294175667142684))))) (node (node (node (node (node (lf 155653) (lf 9371729701549977747484) (lf 155653) (lf 155653)) (node (lf 12953493673) (lf 9298077847537477845046) (lf 12953493673) (lf 12953493673)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 112711552966797) (lf 9297942726354516951070) (lf 112711552966797) (lf 112711552966797)) (node (lf 175926223028284) (lf 9372081008709192351820) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241449) (lf 135247849783304) (lf 15638241449) (lf 15638241449)) (lf 3309935)) (node (node (lf 319523) (lf 7896107275837910876200) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 1130537656284774412) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986913395) (lf 9076734911060837531662) (lf 7986913395) (lf 7986913395)) (lf 918841537642201128)) (node (node (lf 130303739076749) (lf 9298167914032467279916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 137999850078246) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 9076861041537218084932) (lf 17249018101) (lf 17249018101)) (lf 954875284275494988))) (node (node (node (lf 1597587) (lf 1116998271173656604) (lf 1597587) (lf 1597587)) (node (lf 1548443) (lf 9298077853035035983936) (lf 1548443) (lf 1548443)) (node (lf 7852564517) (lf 78066667864072) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 95667109314694) (lf 7822338308443889827870) (lf 95667109314694) (lf 95667109314694)) (node (lf 112713432342661) (lf 9372081019704308629600) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429788191944845393964) (lf 1044912086343385100) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3473791)) (node (node (lf 8412490009117514285188) (lf 9298167911833444024360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551661581) (lf 1071941932995690510) (lf 59928551661581) (lf 59928551661581)) (node (lf 134706483601589) (lf 1107975676205760534) (lf 134706483601589) (lf 134706483601589)) (lf 1008900880973979692)) (node (node (lf 131403384938639) (lf 7527172397661583638574) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287332425) (lf 1062957274601717828) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054703804) (lf 1107999865461997648) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 136353669611587))) (node (node (node (lf 1105927) (lf 1134992876326469660) (lf 1105927) (lf 1105927)) (node (lf 4094074925) (lf 9298167925027583557696) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 5905743880) (lf 7047274567) (lf 7047274567)) (lf 3260743)) (node (node (lf 46732801187861) (lf 7379472340983537303592) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217821732469624815622) (lf 108862053597192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 891789697939456012) (lf 130307497500845) (lf 130307497500845)) (lf 1008895937198424092)) (node (node (lf 8486285992611741450374) (lf 7379517379178834346028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197523471) (lf 138001863180310) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975260727) (lf 8560226089090658467876) (lf 69826975260727) (lf 69826975260727)) (lf 136351522775092)) (node (node (lf 12282405043) (lf 1117015864567922734) (lf 12282405043) (lf 12282405043)) (node (lf 1024097) (lf 140754334302278) (lf 1024097) (lf 1024097)) (lf 141304358969537) (lf 7084261378811794538524))) (node (node (node (lf 9740205152082650513412) (lf 7527028273677414498334) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228309023) (lf 9371900862525073948744) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 936857579513495560) (lf 16577781927) (lf 16577781927)) (lf 3162467)) (node (node (lf 1288063580368977934) (lf 9297942731852075089960) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 57729796874311) (lf 698136016963354636) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960233) (lf 6125057700878335901710) (lf 16040960233) (lf 16040960233)) (lf 963857187447791646)) (node (node (lf 15637749927) (lf 9371846803936382615596) (lf 15637749927) (lf 15637749927)) (node (lf 16309199059) (lf 936838892849070116) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323415) (lf 1153049059096592422) (lf 140204310323415) (lf 140204310323415)) (lf 109956397858883)) (node (node (lf 1499191) (lf 9372080995515052818484) (lf 1499191) (lf 1499191)) (node (lf 193520556769360) (lf 138004547862616) (lf 193520556769360) (lf 193520556769360)) (lf 3285391) (lf 6641602571436743295004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297969746852769595420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711590057) (lf 1135043457754038326) (lf 16711590057) (lf 16711590057)) (node (lf 1990819) (lf 639588113840177160) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 918828892453707914) (lf 8264961087021922041886) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 581699) (lf 136353803845710) (lf 581699) (lf 581699)) (node (lf 9150634525732254580904) (lf 1108015258624950280) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162487)) (node (node (lf 1466531) (lf 9371846801737359360040) (lf 1466531) (lf 1466531)) (node (lf 114362699792580) (lf 1130493675953225742) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577880275) (lf 9076861011850404134926) (lf 16577880275) (lf 16577880275)) (lf 136350717468712)) (node (node (lf 1062952877763674252) (lf 7084360467899201519662) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426780905495) (lf 1130533259983028262) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 9002947965552190685254) (lf 2072827) (lf 2072827)) (lf 1135019264605519939))) (node (node (node (lf 2483101701) (lf 8265042150715703230492) (lf 2483101701) (lf 2483101701)) (node (lf 1564827) (lf 136352327385152) (lf 1564827) (lf 1564827)) (node (lf 15638241477) (lf 882783596853706760) (lf 15638241477) (lf 15638241477)) (lf 3440961)) (node (node (lf 1006739465) (lf 9371864810638310735902) (lf 1006739465) (lf 1006739465)) (node (lf 125908377247941) (lf 85221680726024) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 1044912086343401484) (lf 15906726061) (lf 15906726061)) (lf 711654507528044572)) (node (node (lf 30239724216359) (lf 6641611587432091074604) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323589) (lf 140754333843470) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905641205973) (lf 1107999865461932054) (lf 136905641205973) (lf 136905641205973)) (lf 819750800632234030)) (node (node (lf 1071961176664260750) (lf 1117002670428192814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827027) (lf 1130538759554515012) (lf 1827027) (lf 1827027)) (node (lf 1720444884563640382) (lf 1153056758496673872) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1135023667417153620))) (node (node (node (lf 4764803079) (lf 9371900838335818137628) (lf 4764803079) (lf 4764803079)) (node (lf 16980123837) (lf 9372081002112122585152) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 936838887815544840) (lf 7449927719) (lf 7449927719)) (lf 3539279)) (node (node (lf 47832447049751) (lf 8264916056523206393896) (lf 47832447049751) (lf 47832447049751)) (node (lf 127008023044231) (lf 10402594824) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826438324303) (lf 936825694213242892) (lf 69826438324303) (lf 69826438324303)) (lf 1134996726765027356)) (node (node (lf 2751782949) (lf 7379562415175108132908) (lf 2751782949) (lf 2751782949)) (node (lf 5436465229) (lf 138004279394326) (lf 5436465229) (lf 5436465229)) (node (lf 13798700558169410289718) (lf 9076734923155465437220) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 918839888039215168)) (node (node (lf 16308953267) (lf 1144050656471924782) (lf 16308953267) (lf 16308953267)) (node (lf 696349) (lf 1130531063778312272) (lf 696349) (lf 696349)) (lf 17249050873) (lf 6346436651858344083484))) (node (node (node (lf 13624270987) (lf 9371702681051725103134) (lf 13624270987) (lf 13624270987)) (node (lf 8523341855) (lf 9298167929425630068808) (lf 8523341855) (lf 8523341855)) (node (lf 1621353597059760200) (lf 1107994367903711240) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228009)) (node (node (lf 14966579343) (lf 1116991674909098024) (lf 14966579343) (lf 14966579343)) (node (lf 57729259986953) (lf 1130493675819008012) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927441) (lf 8560036925811680657422) (lf 16040927441) (lf 16040927441)) (lf 136350045593630)) (node (node (lf 3154485291) (lf 1117004869317263404) (lf 3154485291) (lf 3154485291)) (node (lf 8929188018558074372242) (lf 1130531060825522212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968363734) (lf 891820484265033796) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 963880282359513160)) (node (node (lf 16577388711) (lf 8265006136212335362102) (lf 16577388711) (lf 16577388711)) (node (lf 140752589668560) (lf 17181925464) (lf 140752589668560) (lf 140752589668560)) (lf 3547567) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597573) (lf 9297978754052024352796) (lf 1597573) (lf 1597573)) (node (lf 2040001) (lf 8265042170506912530496) (lf 2040001) (lf 2040001)) (node (lf 7315726437) (lf 882782497342062600) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 3154370575) (lf 7527136360068471586846) (lf 3154370575) (lf 3154370575)) (node (lf 1728707) (lf 1135043459767304276) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 7305550241306580729868) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 1117004869048827944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127557309112516) (lf 1130511268139532302) (lf 127557309112516) (lf 127557309112516)) (node (lf 2007157) (lf 1044942872669356052) (lf 2007157) (lf 2007157)) (lf 819749701120606252)) (node (node (lf 3154436111) (lf 1116992774823395374) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553951430) (lf 140754334040102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 140750776631366) (lf 2072701) (lf 2072701)) (lf 123151745400899))) (node (node (node (lf 4630618117) (lf 918820091125661724) (lf 4630618117) (lf 4630618117)) (node (lf 1400987) (lf 1117009268706017344) (lf 1400987) (lf 1400987)) (node (lf 15906676901) (lf 1044913185854963720) (lf 15906676901) (lf 15906676901)) (lf 3178821)) (node (node (lf 106505) (lf 1117010365935960094) (lf 106505) (lf 106505)) (node (lf 8412634141899923931268) (lf 10402054152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484325) (lf 7305658327697637818380) (lf 16980484325) (lf 16980484325)) (lf 783715955829489692)) (node (node (lf 100617059377319) (lf 7895990184446622285868) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062963875027697860) (lf 138001863180308) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 134705544077493) (lf 7674593222366639472676) (lf 134705544077493) (lf 134705544077493)) (lf 95662746656814)) (node (node (lf 385069) (lf 9298077843139431333934) (lf 385069) (lf 385069)) (node (lf 1728715) (lf 138001997561926) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 9076861061328427384936) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1135030262339436640))) (node (node (node (lf 4764917767) (lf 1117015863359963164) (lf 4764917767) (lf 4764917767)) (node (lf 16980091053) (lf 9298077857433082495048) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 91265370996744) (lf 16040927463) (lf 16040927463)) (lf 3277145)) (node (node (lf 10256777044238822162438) (lf 7084333443002902364200) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8486466154191170060422) (lf 129752774836232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718443) (lf 1153035863212032012) (lf 17114718443) (lf 17114718443)) (lf 783713201077731358)) (node (node (lf 7046766631) (lf 1116998272247398444) (lf 7046766631) (lf 7046766631)) (node (lf 6510223437) (lf 138005219033110) (lf 6510223437) (lf 6510223437)) (node (lf 140204444672231) (lf 140748494929956) (lf 140204444672231) (lf 140204444672231)) (lf 136352328081472)) (node (node (lf 11363716799950764785700) (lf 1116998272784269364) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101321431) (lf 1130534362313244752) (lf 15101321431) (lf 15101321431)) (lf 17249050817) (lf 7527028272577902870556))) (node (node (node (lf 3020005387) (lf 7527046288075924013086) (lf 3020005387) (lf 3020005387)) (node (lf 17114341567) (lf 136353132691532) (lf 17114341567) (lf 17114341567)) (node (lf 1621353597059530792) (lf 1071971067906097160) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3178861)) (node (node (lf 1581215) (lf 7822284270745919422504) (lf 1581215) (lf 1581215)) (node (lf 57730333745221) (lf 891797947766325260) (lf 57730333745221) (lf 57730333745221)) (node (lf 17248919761) (lf 8560172033800502018062) (lf 17248919761) (lf 17248919761)) (lf 1144001175226966046)) (node (node (lf 11745452171) (lf 136350985207852) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610133) (lf 1130538757407031332) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372063017957162926262) (lf 936856480538820676) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 136352864206915)) (node (node (lf 12282405033) (lf 900819986267308086) (lf 12282405033) (lf 12282405033)) (node (lf 942183) (lf 1130538761970434152) (lf 942183) (lf 942183)) (lf 3293449) (lf 9371720694350722990108)))) (node (node (node (node (lf 1597575) (lf 864776895597117468) (lf 1597575) (lf 1597575)) (node (lf 1414164371881738282) (lf 7822338327135587500096) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7852630117) (lf 1044912086343319560) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 96217938911371) (lf 9298023791147809767454) (lf 96217938911371) (lf 96217938911371)) (node (lf 97926681079912863791333380) (lf 1135043459901522006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 1152999579327774732) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 99517413499013) (lf 1117009267095404584) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053954476615417994) (lf 85221681332238) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104933028083) (lf 140753863868436) (lf 139104933028083) (lf 139104933028083)) (lf 918828892922937388)) (node (node (lf 96218744414351) (lf 7822284274044454305838) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254830145734) (lf 1130517868833275972) (lf 135254830145734) (lf 135254830145734)) (node (lf 1153060609606975724) (lf 1044949469739286608) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 138551552344142))) (node (node (node (lf 11074117765) (lf 9298077833243826683932) (lf 11074117765) (lf 11074117765)) (node (lf 4362575925) (lf 1117010368217661504) (lf 4362575925) (lf 4362575925)) (node (lf 9003074085041038983332) (lf 1107963581577674760) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661)) (node (node (lf 1225023080049508360) (lf 1135043456143425566) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 47834058006599) (lf 91269867290632) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484269) (lf 7674728317161321299980) (lf 16980484269) (lf 16980484269)) (lf 900827138327379996)) (node (node (lf 100617059360903) (lf 8264952087519248678956) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062963875027648652) (lf 138004547862548) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9150688575524852891828) (lf 7674737337554715590692) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 136351120121902)) (node (node (lf 368681) (lf 9371900848231422787630) (lf 368681) (lf 368681)) (node (lf 1663131) (lf 1071965573368102982) (lf 1663131) (lf 1663131)) (lf 17249067261) (lf 139654621061246))) (node (node (node (lf 13356032135) (lf 6346436652957855711262) (lf 13356032135) (lf 13356032135)) (node (lf 4362592311) (lf 136352864256072) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 107758045659144) (lf 16577847527) (lf 16577847527)) (lf 3473761)) (node (node (lf 1269907) (lf 7822203205952626606120) (lf 1269907) (lf 1269907)) (node (lf 48933166964805) (lf 138005084798984) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718383) (lf 9076861010750892507148) (lf 17114718383) (lf 17114718383)) (lf 918823944785068062)) (node (node (lf 57727112224777) (lf 900814488709169196) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206733) (lf 882795697320525860) (lf 15101206733) (lf 15101206733)) (node (lf 136905775440055) (lf 8560226090190170095654) (lf 136905775440055) (lf 136905775440055)) (lf 1144019866924638272)) (node (node (lf 12685058213) (lf 9371864822732938641460) (lf 12685058213) (lf 12685058213)) (node (lf 14967038111) (lf 140754334384208) (lf 14967038111) (lf 14967038111)) (lf 9482770506747171569856) (lf 8264898035527627112476))) (node (node (node (lf 95118293049483) (lf 9297933719155262193694) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226783) (lf 1117010369022967884) (lf 12819226783) (lf 12819226783)) (node (lf 15638257833) (lf 127550328864776) (lf 15638257833) (lf 15638257833)) (lf 3342701)) (node (node (lf 1843357) (lf 9298023796645367906344) (lf 1843357) (lf 1843357)) (node (lf 48933703852041) (lf 1044920335097200652) (lf 48933703852041) (lf 48933703852041)) (node (lf 140753462198480) (lf 8560181040999756775438) (lf 140753462198480) (lf 140753462198480)) (lf 819747502097350696)) (node (node (lf 1417261) (lf 9298113870836938735660) (lf 1417261) (lf 1417261)) (node (lf 14295908548) (lf 891803996086911014) (lf 14295908548) (lf 14295908548)) (node (lf 16712130805) (lf 1044942872669519940) (lf 16712130805) (lf 16712130805)) (lf 1144024264971190339)) (node (node (lf 1581239) (lf 9371846809433940754486) (lf 1581239) (lf 1581239)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885)) (lf 3162391) (lf 783712102304301084))))) (node (node (node (node (node (lf 286725) (lf 6715425576528734748700) (lf 286725) (lf 286725)) (node (lf 1581237) (lf 9371864823832450269238) (lf 1581237) (lf 1581237)) (node (lf 1990891) (lf 140754334629998) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 774704907278172292) (lf 7527082316872943042590) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1581245) (lf 136353669611598) (lf 1581245) (lf 1581245)) (node (lf 16712016073) (lf 17180590088) (lf 16712016073) (lf 16712016073)) (lf 3342703)) (node (node (lf 1351843) (lf 8265042157312772997160) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 140754333827084) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577896691) (lf 1153035863346249742) (lf 16577896691) (lf 16577896691)) (lf 107213658636328)) (node (node (lf 846771849111306380) (lf 9371954890327439704108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254343) (lf 1044926383417786406) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114409) (lf 1153055658179723332) (lf 16712114409) (lf 16712114409)) (lf 1008918473160097859))) (node (node (node (lf 7158066364012550996100) (lf 9298023790048298139676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2056381) (lf 9371864829330008408128) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 78066802081800) (lf 6778560549) (lf 6778560549)) (lf 3522875)) (node (node (lf 95668115988618) (lf 8265060166213724373022) (lf 95668115988618) (lf 95668115988618)) (node (lf 125908377215173) (lf 1144052860461236348) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788191944442740780) (lf 1071933684510261260) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3506559)) (node (node (lf 8412526037914533249156) (lf 1135043456814514216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082885) (lf 1130534357884059662) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104933028069) (lf 936857579513495574) (lf 139104933028069) (lf 139104933028069)) (lf 136350985904172)) (node (node (lf 855780147877691534) (lf 900815588220796974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549287205854937160) (lf 1130533261996294212) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2089087) (lf 140751447720016) (lf 2089087) (lf 2089087)) (lf 136353670520916))) (node (node (node (lf 1006706695) (lf 1144000075715428380) (lf 1006706695) (lf 1006706695)) (node (lf 4094074909) (lf 9371954901322555981888) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 127550328307720) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 10182836931262867980292) (lf 7527046293573482151976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 127008023060679) (lf 138001997414408) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 8560181039900245147660) (lf 139104127393965) (lf 139104127393965)) (lf 1008892084880957468)) (node (node (lf 8486322021408760414342) (lf 7527091331768779194412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1504246261309030414) (lf 138001997414422) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 65428660084791) (lf 8707800041680603316260) (lf 65428660084791) (lf 65428660084791)) (lf 1135006073083625524)) (node (node (lf 12148170899) (lf 9298167915131978907694) (lf 12148170899) (lf 12148170899)) (node (lf 794653) (lf 114359611883600) (lf 794653) (lf 794653)) (lf 17249067233) (lf 1116979579475705884))) (node (node (node (lf 9597722763) (lf 756691604051656734) (lf 9597722763) (lf 9597722763)) (node (lf 8523341879) (lf 1117010368754532424) (lf 8523341879) (lf 8523341879)) (node (lf 15503777959) (lf 108857557303304) (lf 15503777959) (lf 15503777959)) (lf 3195235)) (node (node (lf 157234323775510) (lf 7084360464600666636328) (lf 157234323775510) (lf 157234323775510)) (node (lf 44535120453641) (lf 85221546557452) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248936173) (lf 7674584203072756809742) (lf 17248936173) (lf 17248936173)) (lf 1008895937332641822)) (node (node (lf 15637749925) (lf 7822338316140471222316) (lf 15637749925) (lf 15637749925)) (node (lf 14295916691) (lf 1130517866685792292) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 9076861025044543668262) (lf 140204310323383) (lf 140204310323383)) (lf 109964249645128)) (node (node (lf 65424633159703) (lf 7379562420672666271798) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321425) (lf 138004682096728) (lf 15101321425) (lf 15101321425)) (lf 3350935) (lf 6715389547731715719196)))) (node (node (node (node (lf 1106053) (lf 7084369465202851627036) (lf 1106053) (lf 1106053)) (node (lf 2039989) (lf 9372080996614564446262) (lf 2039989) (lf 2039989)) (node (lf 1597603) (lf 76967156219912) (lf 1597603) (lf 1597603)) (lf 3195173)) (node (node (lf 7527046286980775231620) (lf 1116992773749653534) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1614019) (lf 138555109113934) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 140753863868424) (lf 7449976939) (lf 7449976939)) (lf 3252619)) (node (node (lf 1351717) (lf 918826688195428392) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 747682759824424974) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577880243) (lf 1153055654555844622) (lf 16577880243) (lf 16577880243)) (lf 1134999476013858856)) (node (node (lf 8707709974640019669132) (lf 1116991675311751214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1540295949585793046) (lf 1130534359494672422) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2089211) (lf 9076734941847163109446) (lf 2089211) (lf 2089211)) (lf 1144026466477916236))) (node (node (node (lf 4630585349) (lf 1117002669220233244) (lf 4630585349) (lf 4630585349)) (node (lf 2056383) (lf 1135012667535769664) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 891790796242665480) (lf 15638241445) (lf 15638241445)) (lf 3506497)) (node (node (lf 122893) (lf 136350045683742) (lf 122893) (lf 122893)) (node (lf 117111747289221) (lf 137998238859272) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127639757) (lf 6125057699778824273932) (lf 139104127639757) (lf 139104127639757)) (lf 756694358065217564)) (node (node (lf 88859811120685952419553314) (lf 7084333445201925619756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912724033677) (lf 137999715434516) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664461525) (lf 140751447654422) (lf 139104664461525) (lf 139104664461525)) (lf 864786796906020910)) (node (node (lf 1071961176664227982) (lf 9298059828740921819182) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827019) (lf 140754334285892) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 140753058463832) (lf 141304358953199) (lf 141304358953199)) (lf 1144030862041055299))) (node (node (node (lf 2617368583) (lf 8265105201110486532124) (lf 2617368583) (lf 2617368583)) (node (lf 12685058221) (lf 918844280381472840) (lf 12685058221) (lf 12685058221)) (node (lf 7986798663) (lf 90165859352584) (lf 7986798663) (lf 7986798663)) (lf 3424599)) (node (node (lf 10256632915856606773254) (lf 1116987276862521384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1035945575462789314) (lf 16845045768) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438094895) (lf 8560226075896518934540) (lf 69826438094895) (lf 69826438094895)) (lf 1134992876326379548)) (node (node (lf 22542605918217) (lf 7527136367765052981292) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465225) (lf 129752774836246) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672243) (lf 1153035864822644772) (lf 140204444672243) (lf 140204444672243)) (lf 918839882200670272)) (node (node (lf 8929043885775664726162) (lf 7527091336166825705524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1024077) (lf 1062963871671484496) (lf 1024077) (lf 1024077)) (lf 141304224751841) (lf 6420223628153316507676))) (node (node (node (lf 7453250302387237781643) (lf 6420241643651337650206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953575607) (lf 1135043458961997896) (lf 12953575607) (lf 12953575607)) (node (lf 1621353597059760168) (lf 140750776483848) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260777)) (node (node (lf 999903581552459918) (lf 1116992774420742184) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933703852101) (lf 747682759690207244) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248936145) (lf 7305793436785970806798) (lf 17248936145) (lf 17248936145)) (lf 1134996726899245086)) (node (node (lf 11745468587) (lf 9298077842039919706156) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 1130533259848810532) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 8560181070686570725444) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1008916274136809539)) (node (node (lf 135801968418983) (lf 1116998272918487094) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 1130533264412213352) (lf 843877) (lf 843877)) (lf 3178761) (lf 7895981168451274506268)))) (node (node (node (node (lf 1138823) (lf 9371765730346996776988) (lf 1138823) (lf 1138823)) (node (lf 2039977) (lf 1117002671636152384) (lf 2039977) (lf 2039977)) (node (lf 7852597349) (lf 891789696731021320) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 5301854223) (lf 864777995108745246) (lf 5301854223) (lf 5301854223)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 7674485122781442850828) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 88255274414894044026257412) (lf 9298077839840896450600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772262603) (lf 891797947900542990) (lf 15772262603) (lf 15772262603)) (node (lf 68727329169461) (lf 140751447654420) (lf 68727329169461) (lf 68727329169461)) (lf 864785697394393132)) (node (node (lf 7449468967) (lf 7379562416274619760686) (lf 7449468967) (lf 7449468967)) (node (lf 122060220809414) (lf 891820488761327684) (lf 122060220809414) (lf 122060220809414)) (node (lf 1711436585663037500) (lf 1153049061244076102) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 16643637315))) (node (node (node (lf 2483200005) (lf 7822338307344378200092) (lf 2483200005) (lf 2483200005)) (node (lf 2056363) (lf 9298113881832055013440) (lf 2056363) (lf 2056363)) (node (lf 16443547845) (lf 1062927584632881160) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 5435924489) (lf 1117015863494180894) (lf 5435924489) (lf 5435924489)) (node (lf 8412670170696942895236) (lf 16844505096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676941) (lf 8560036924712169029644) (lf 15906676941) (lf 15906676941)) (lf 864780749122306076)) (node (node (lf 96218610196615) (lf 8264925065921484406828) (lf 96218610196615) (lf 96218610196615)) (node (lf 936861435992506508) (lf 138002668584980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9298276040563618513108) (lf 747687704002871332) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107214061289518)) (node (node (lf 385065) (lf 136351119425582) (lf 385065) (lf 385065)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 1153055660595642472) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1135030259721961539))) (node (node (node (lf 4765048839) (lf 1135043456009207836) (lf 4765048839) (lf 4765048839)) (node (lf 16980091037) (lf 9371864833728054919240) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 140748628738056) (lf 16577798375) (lf 16577798375)) (lf 3293529)) (node (node (lf 10256777044239291965446) (lf 7379481348182792060968) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1035945575395639430) (lf 138004547862536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 1044912086343942156) (lf 16040943791) (lf 16040943791)) (lf 864777994370547742)) (node (node (lf 57727112241161) (lf 9298023798844391161900) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223433) (lf 17181925398) (lf 6510223433) (lf 6510223433)) (node (lf 140204444672215) (lf 1153049058962374692) (lf 140204444672215) (lf 140204444672215)) (lf 136352327295040)) (node (node (lf 12148170917) (lf 9298059832039456702516) (lf 12148170917) (lf 12148170917)) (node (lf 17114603743) (lf 1130537660848177232) (lf 17114603743) (lf 17114603743)) (lf 141304224555201) (lf 756690504540028956))) (node (node (node (lf 3020136461) (lf 7822194193255813709854) (lf 3020136461) (lf 3020136461)) (node (lf 12819292335) (lf 1117009269511323724) (lf 12819292335) (lf 12819292335)) (node (lf 1621353596925313064) (lf 1098992666072973320) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3195245)) (node (node (lf 1843359) (lf 7896071247040891846696) (lf 1843359) (lf 1843359)) (node (lf 48933166948361) (lf 1130517865075179532) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248886993) (lf 1153029266276384782) (lf 17248886993) (lf 17248886993)) (lf 774711505823563816)) (node (node (lf 15772016811) (lf 1135001672419491884) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 140748495478820) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 8560226106682844512324) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1135017065582231619)) (node (node (lf 1499317) (lf 7896107283534492270646) (lf 1499317) (lf 1499317)) (node (lf 106994141370981130044981282) (lf 140754334580840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217) (lf 6641611578635998052380)))) (node (node (node (node (lf 1204363) (lf 7822284264148849655836) (lf 1204363) (lf 1204363)) (node (lf 1564861) (lf 7896125303430559924288) (lf 1564861) (lf 1564861)) (node (lf 7315693637) (lf 1098955282677071880) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 96217938911367) (lf 9371810767442782191646) (lf 96217938911367) (lf 96217938911367)) (node (lf 97926681115941660810297348) (lf 1144050659156279382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478797) (lf 76967290503180) (lf 68726792478797) (lf 68726792478797)) (lf 3383707)) (node (node (lf 125906229502117) (lf 1117010366607048744) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 1044920335231418382) (lf 1679437) (lf 1679437)) (node (lf 136905641320661) (lf 891802890870751254) (lf 136905641320661) (lf 136905641320661)) (lf 954857689941966892)) (node (node (lf 131403384971431) (lf 7896071250339426730030) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951430) (lf 107762542116932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131196) (lf 1062963868517204048) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 139646433083459))) (node (node (node (lf 13221601413) (lf 9371864809538799108124) (lf 13221601413) (lf 13221601413)) (node (lf 4362575917) (lf 9298122889031309770816) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 140747017928712) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 1204243) (lf 1144050655398182942) (lf 1204243) (lf 1204243)) (node (lf 98531217821735768226848834) (lf 137999849668616) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906480301) (lf 882782498684698636) (lf 15906480301) (lf 15906480301)) (lf 918820090991370268)) (node (node (lf 127005875364007) (lf 1116991675177533484) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806791) (lf 138004682096660) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298262528114529304756) (lf 891802892078989348) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1135002774548742190)) (node (node (lf 532525) (lf 8265105211006091182126) (lf 532525) (lf 532525)) (node (lf 1126021966727823514) (lf 1130534361642156102) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 141304359002337) (lf 139654620758083))) (node (node (node (lf 108862792384647) (lf 6420223629252828135454) (lf 108862792384647) (lf 108862792384647)) (node (lf 4362592303) (lf 1135017065582280776) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 1044942872669356040) (lf 16040911047) (lf 16040911047)) (lf 3490145)) (node (node (lf 1269899) (lf 7895990182247599030312) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 138005219033096) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485231) (lf 1153051256375050252) (lf 140203773485231) (lf 140203773485231)) (lf 918821190502998046)) (node (node (lf 7046766601) (lf 7822320301741961707564) (lf 7046766601) (lf 7046766601)) (node (lf 15101206729) (lf 1130511269615927332) (lf 15101206729) (lf 15101206729)) (node (lf 140204310421719) (lf 9002947947960004640806) (lf 140204310421719) (lf 140204310421719)) (lf 918844286085726280)) (node (node (lf 16443220149) (lf 1117009267900710964) (lf 16443220149) (lf 16443220149)) (node (lf 17114587295) (lf 127553751547992) (lf 17114587295) (lf 17114587295)) (lf 3187075) (lf 1116985077033926684))) (node (node (node (lf 112711552835723) (lf 7084333437505344225310) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114325167) (lf 1117015866581188684) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 129749620555784) (lf 136904835915977) (lf 136904835915977)) (lf 3162479)) (node (node (lf 1843393) (lf 7527172394363048755240) (lf 1843393) (lf 1843393)) (node (lf 57729796874249) (lf 1130531059214909452) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753462165712) (lf 9076689875064563744782) (lf 140753462165712) (lf 140753462165712)) (lf 864783498371137576)) (node (node (lf 3020201997) (lf 8265105209906579554348) (lf 3020201997) (lf 3020201997)) (node (lf 16376307922) (lf 1130512369261789222) (lf 16376307922) (lf 16376307922)) (node (lf 17249018103) (lf 1098986069003272260) (lf 17249018103) (lf 17249018103)) (lf 112155421147203)) (node (node (lf 1499305) (lf 7822338321638029361206) (lf 1499305) (lf 1499305)) (node (lf 1876131) (lf 1130538762238869612) (lf 1876131) (lf 1876131)) (lf 3277079) (lf 7822203199355556839452))))) (node (node (node (node (node (lf 155655) (lf 8264952078723155656732) (lf 155655) (lf 155655)) (node (lf 16711688373) (lf 1117015865104793654) (lf 16711688373) (lf 16711688373)) (node (lf 1925283) (lf 140754334679156) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 918820095354028164) (lf 1116991674238009374) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2105537) (lf 1135023662652096590) (lf 2105537) (lf 2105537)) (node (lf 16712016041) (lf 1108013059601661960) (lf 16712016041) (lf 16712016041)) (lf 3482023)) (node (node (lf 1368227) (lf 1117002670025539624) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 85221680775182) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662547) (lf 1044913185855569934) (lf 16443662547) (lf 16443662547)) (lf 954870334661230632)) (node (node (lf 1062952877763674276) (lf 1135043457082949676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 1130531060959739942) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018089) (lf 936857580050448454) (lf 17249018089) (lf 17249018089)) (lf 136353133387852))) (node (node (node (lf 1089541) (lf 9371810766343270563868) (lf 1089541) (lf 1089541)) (node (lf 1564851) (lf 954868679756595264) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 738668406630367240) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 95668115988614) (lf 1117004868377739294) (lf 95668115988614) (lf 95668115988614)) (node (lf 117111478853765) (lf 85221546491912) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980484331) (lf 882782497342144524) (lf 16980484331) (lf 16980484331)) (lf 3539327)) (node (node (lf 8412526040113556504708) (lf 1144050656069271592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 1130537656418992142) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028053) (lf 114355115524118) (lf 139104933028053) (lf 139104933028053)) (lf 1135001675037114412)) (node (node (lf 1071961176664260774) (lf 7822320302841473335342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549291054346977352) (lf 1130534361507938372) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 210015244697662) (lf 9076843033735778336848) (lf 210015244697662) (lf 210015244697662)) (lf 1135023665269669972))) (node (node (node (lf 1543577607) (lf 1117009266290098204) (lf 1543577607) (lf 1543577607)) (node (lf 8389107765) (lf 1135043458425126976) (lf 8389107765) (lf 8389107765)) (node (lf 7986864231) (lf 114354578178056) (lf 7986864231) (lf 7986864231)) (lf 3342663)) (node (node (lf 10182981046450943836164) (lf 774711500119310376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 118210990497927) (lf 114359611817992) (lf 118210990497927) (lf 118210990497927)) (node (lf 9298226494919463764140) (lf 8707754992490189996044) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 136350381867036)) (node (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1504262754050629646) (lf 138002668584982) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 69826975162423) (lf 8781587017975575740452) (lf 69826975162423) (lf 69826975162423)) (lf 136351656992822)) (node (node (lf 16308936883) (lf 9371954891426951331886) (lf 16308936883) (lf 16308936883)) (node (lf 696397) (lf 138002668650576) (lf 696397) (lf 696397)) (lf 17249067201) (lf 9297870667660967264284))) (node (node (node (lf 13624254603) (lf 1116985077168144414) (lf 13624254603) (lf 13624254603)) (node (lf 4228243487) (lf 9371909869724328706120) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 1044943972181000200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178857)) (node (node (lf 157234323775502) (lf 7379508369780556333096) (lf 157234323775502) (lf 157234323775502)) (node (lf 57730333745223) (lf 137998104690700) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960209) (lf 8781388847497343172622) (lf 16040960209) (lf 16040960209)) (lf 1008893184392585246)) (node (node (lf 127554691580068) (lf 7896125292435443646508) (lf 127554691580068) (lf 127554691580068)) (node (lf 16309215443) (lf 137999715860516) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 1153055656166457382) (lf 140204310192311) (lf 140204310192311)) (lf 954873077803057219)) (node (node (lf 11437512784544503578662) (lf 7527136373262611120182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821471) (lf 138005084799064) (lf 17248821471) (lf 17248821471)) (lf 3449251) (lf 7084324429206577840156)))) (node (node (node (node (lf 1138821) (lf 7527091322972686172188) (lf 1138821) (lf 1138821)) (node (lf 1581225) (lf 900825483825446976) (lf 1581225) (lf 1581225)) (node (lf 8929278100447367282850) (lf 76967290437640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 918828892453707908) (lf 9371765731446508404766) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1630403) (lf 1117010369559838804) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 6051171644292049518604) (lf 16040960235) (lf 16040960235)) (lf 3277175)) (node (node (lf 29140078370853) (lf 7822338313941447966760) (lf 29140078370853) (lf 29140078370853)) (node (lf 127556839325892) (lf 1130494775464869902) (lf 127556839325892) (lf 127556839325892)) (node (lf 16309182643) (lf 936838887815544852) (lf 16309182643) (lf 16309182643)) (lf 783720904101576748)) (node (node (lf 1062952877763625100) (lf 9297969756748374245422) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116164807) (lf 1130537658029604902) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 1153035867104346182) (lf 2056435) (lf 2056435)) (lf 1144026463994478659))) (node (node (node (lf 1409392645) (lf 9298059818845317169180) (lf 1409392645) (lf 1409392645)) (node (lf 1466539) (lf 7896161332227578953792) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 936826793187459080) (lf 16443613413) (lf 16443613413)) (lf 3522881)) (node (node (lf 122889) (lf 1117009266424315934) (lf 122889) (lf 122889)) (node (lf 8412670172896167502018) (lf 10402037768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127639725) (lf 7674584201973245181964) (lf 139104127639725) (lf 139104127639725)) (lf 774708756574732316)) (node (node (lf 88859811084653856798556166) (lf 7379481350381815316524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 137999849668628) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664461493) (lf 1108015258624950294) (lf 139104664461493) (lf 139104664461493)) (lf 900815593925050414)) (node (node (lf 8781505959233624260750) (lf 918829986730311726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056415) (lf 936857584546742342) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 1108015258624950360) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 136354475016259))) (node (node (node (lf 4764852231) (lf 1117010365801742364) (lf 4764852231) (lf 4764852231)) (node (lf 16980091061) (lf 8265060189303468556360) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 140748494503944) (lf 7986798631) (lf 7986798631)) (lf 3178841)) (node (node (lf 10256777031044682629126) (lf 9297933724652820332584) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 963880284776317062) (lf 127553751547912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13503584176538450182190) (lf 8707800028486463782924) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 1144000075715338268)) (node (node (lf 57727112241189) (lf 7822284272944942678060) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223439) (lf 138004547862550) (lf 6510223439) (lf 6510223439)) (node (lf 136905775538391) (lf 1044925280483475492) (lf 136905775538391) (lf 136905775538391)) (lf 954868679756505152)) (node (node (lf 1482805) (lf 7527136372163099492404) (lf 1482805) (lf 1482805)) (node (lf 630813) (lf 1130533262801600592) (lf 630813) (lf 630813)) (lf 141304224751809) (lf 7084306414808068325404))) (node (node (node (lf 1155085) (lf 7084324430306089467934) (lf 1155085) (lf 1155085)) (node (lf 12953575599) (lf 1144050658216755272) (lf 12953575599) (lf 12953575599)) (node (lf 13282128667113555558440) (lf 114355115524104) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309929)) (node (node (lf 1302685) (lf 7379562412976084877352) (lf 1302685) (lf 1302685)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248919785) (lf 7674728318260832927758) (lf 17248919785) (lf 17248919785)) (lf 1134993975838007326)) (node (node (lf 11611234443) (lf 954857684640317484) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 1130534359360454692) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372063017957968232630) (lf 9002902928456405270596) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1008916280780783688)) (node (node (lf 135802505322663) (lf 9298023804341949300790) (lf 135802505322663) (lf 135802505322663)) (node (lf 876645) (lf 1130534363923857512) (lf 876645) (lf 876645)) (lf 3211529) (lf 1116987276057215004)))) (node (node (node (node (lf 1204359) (lf 7379562406379015110684) (lf 1204359) (lf 1204359)) (node (lf 1116998272919437480) (lf 9298059838636526469184) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 7047258181) (lf 936825693675814920) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 5301985295) (lf 8265006123018195828766) (lf 5301985295) (lf 5301985295)) (node (lf 46734412161093) (lf 1117015867252277334) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943787) (lf 639588118806249484) (lf 16040943787) (lf 16040943787)) (lf 3416479)) (node (node (lf 99517413531813) (lf 9371864816135868874792) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 936833944174329870) (lf 13758980235) (lf 13758980235)) (node (lf 13724936101522781798484) (lf 127550328864788) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 900814494413422636)) (node (node (lf 7449468943) (lf 7527136368864564609070) (lf 7449468943) (lf 7449468943)) (node (lf 135254830145746) (lf 1130512371275055172) (lf 135254830145746) (lf 135254830145746)) (node (lf 141304224719085) (lf 9076861042636729712710) (lf 141304224719085) (lf 141304224719085)) (lf 16644595790))) (node (node (node (lf 4630683653) (lf 7896125283639350624284) (lf 4630683653) (lf 4630683653)) (node (lf 2056347) (lf 9371900858127027437632) (lf 2056347) (lf 2056347)) (node (lf 16443547813) (lf 1071934784021839880) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 663565) (lf 9298167906335885885470) (lf 663565) (lf 663565)) (node (lf 8412670172895966150788) (lf 90170355646472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 8707610877302113878028) (lf 15906676909) (lf 15906676909)) (lf 864776894858919964)) (node (node (lf 127005338443943) (lf 1116988376642601004) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062963875027697804) (lf 16845045780) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298276040563618513076) (lf 1153012775078117412) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 954858789453594670)) (node (node (lf 532527) (lf 1117009267498057774) (lf 532527) (lf 532527)) (node (lf 1728667) (lf 1062958374113345606) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 9076870070726705397868) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 138555109433468))) (node (node (node (lf 11208351879) (lf 1144050655263965212) (lf 11208351879) (lf 11208351879)) (node (lf 9298023808193998979228) (lf 954873077803106376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638257863) (lf 891820483057057800) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 1286299) (lf 7527055300772736909352) (lf 1286299) (lf 1286299)) (node (lf 1646665) (lf 130852286480392) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 140746884317196) (lf 17114718439) (lf 17114718439)) (lf 900806791725080606)) (node (node (lf 2751766537) (lf 9371810775139363586092) (lf 2751766537) (lf 2751766537)) (node (lf 123709085556937) (lf 747687708499165220) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204444672183) (lf 9076861023945032040484) (lf 140204444672183) (lf 140204444672183)) (lf 1135012670153392192)) (node (node (lf 16443154611) (lf 9371846808334429126708) (lf 16443154611) (lf 16443154611)) (node (lf 15101321375) (lf 1130538760359821392) (lf 15101321375) (lf 15101321375)) (lf 17249018081) (lf 7822176177757792567324))) (node (node (node (lf 5167620109) (lf 8264916051025648255006) (lf 5167620109) (lf 5167620109)) (node (lf 12819292319) (lf 9298113888429124780108) (lf 12819292319) (lf 12819292319)) (node (lf 16712016103) (lf 1107999865461932040) (lf 16712016103) (lf 16712016103)) (lf 3244397)) (node (node (lf 15101075615) (lf 8265006128515753967656) (lf 15101075615) (lf 15101075615)) (node (lf 57729259970569) (lf 85221547114508) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753462198504) (lf 7674737325460087685134) (lf 140753462198504) (lf 140753462198504)) (lf 783718698635870248)) (node (node (lf 15771984011) (lf 8265096202707324796972) (lf 15771984011) (lf 15771984011)) (node (lf 134704470319301) (lf 140754334023716) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956300021) (lf 9002947964452679057476) (lf 141303956300021) (lf 141303956300021)) (lf 1135017070347386952)) (node (node (lf 16711606453) (lf 8265042165009354391606) (lf 16711606453) (lf 16711606453)) (node (lf 1892581) (lf 1130534364192292972) (lf 1892581) (lf 1892581)) (lf 3457297) (lf 7084333436405832597532)))) (node (node (node (node (lf 1335435) (lf 7896071240443822080028) (lf 1335435) (lf 1335435)) (node (lf 1548467) (lf 8265060184905422045248) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 1107962482066030600) (lf 7315693605) (lf 7315693605)) (lf 3391797)) (node (node (lf 783713206178758790) (lf 1117002669354450974) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 117111747322053) (lf 1135043460572610656) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792233005) (lf 882782497342128140) (lf 68726792233005) (lf 68726792233005)) (lf 3408255)) (node (node (lf 125906229436549) (lf 9298122875837170237480) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162629) (lf 1130531059349127182) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664576213) (lf 936838887815544854) (lf 139104664576213) (lf 139104664576213)) (lf 954857684640227372)) (node (node (lf 131403384971407) (lf 8265006131814288850990) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348821) (lf 138001863344196) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975676) (lf 1071971067906162768) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1008922871206674499))) (node (node (node (lf 13221798021) (lf 954848888547295260) (lf 13221798021) (lf 13221798021)) (node (lf 4362575901) (lf 9371909865326282195008) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 107756703088648) (lf 7449944167) (lf 7449944167)) (lf 3211591)) (node (node (lf 1543675923) (lf 6420241649148895789096) (lf 1543675923) (lf 1543675923)) (node (lf 98530627489893313900199942) (lf 107762541953032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590605) (lf 8560172032700990390284) (lf 139104127590605) (lf 139104127590605)) (lf 85767142006812)) (node (node (lf 127005338427527) (lf 9297969755648862617644) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535523106831) (lf 138005084798996) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298276040562678857908) (lf 9076689887159191650340) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1144009973803499566)) (node (node (lf 532521) (lf 1117010367009701934) (lf 532521) (lf 532521)) (node (lf 794709) (lf 1130537660177088582) (lf 794709) (lf 794709)) (lf 17249067257) (lf 1144052854756982908))) (node (node (node (lf 2751537159) (lf 7084306415907579953182) (lf 2751537159) (lf 2751537159)) (node (lf 4362592287) (lf 7896161336625625464904) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 1098986069003108360) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 103364630364300) (lf 8264925063722461151272) (lf 103364630364300) (lf 103364630364300)) (node (lf 40136939708425) (lf 17181138952) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 1153055654421626892) (lf 140203773452463) (lf 140203773452463)) (lf 86866653634590)) (node (node (lf 11342766245) (lf 1117002670293975084) (lf 11342766245) (lf 11342766245)) (node (lf 123159329734856) (lf 891802896575283236) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204310421687) (lf 1153035864956862502) (lf 140204310421687) (lf 140204310421687)) (lf 918844280247222339)) (node (node (lf 16443154597) (lf 1117015864970575924) (lf 16443154597) (lf 16443154597)) (node (lf 1843297) (lf 138004279394392) (lf 1843297) (lf 1843297)) (lf 3195139) (lf 9297915703657241051164))) (node (node (node (lf 95118293049477) (lf 7527055295275178770462) (lf 95118293049477) (lf 95118293049477)) (node (lf 17114325151) (lf 1135043459230433356) (lf 17114325151) (lf 17114325151)) (node (lf 16712016101) (lf 130849266401288) (lf 16712016101) (lf 16712016101)) (lf 3244399)) (node (node (lf 123158188507292) (lf 900812289685913640) (lf 123158188507292) (lf 123158188507292)) (node (lf 57730333745161) (lf 1130533258238197772) (lf 57730333745161) (lf 57730333745161)) (node (lf 140753327947984) (lf 936826793724870670) (lf 140753327947984) (lf 140753327947984)) (lf 900812295390167080)) (node (node (lf 7315234853) (lf 1117010366875484204) (lf 7315234853) (lf 7315234853)) (node (lf 134154714497220) (lf 936839992360697894) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712130793) (lf 140750642413636) (lf 16712130793) (lf 16712130793)) (lf 112163272900684)) (node (node (lf 16711606441) (lf 8265060179407863906358) (lf 16711606441) (lf 16711606441)) (node (lf 1925351) (lf 140754334613612) (lf 1925351) (lf 1925351)) (lf 3359007) (lf 1116988375568859164))))))
set_option maxRecDepth 524288 in
private def p22031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ec7598b6388ae0a3c5b14ecd815e3392759c063000634ec2f786950c6a3aae22b828f1a823acc7554009820617cc32b861b00113a7614581e51d063a94267ce9d0c89000e0018d4b00963adc31e86930bda133c02580629d6f0a2c7418d1e9d6318d434a8e458bde018a6a6c28f084e00f41818d4786620aca5b2c04700c5000e6a6800287eb0ca41de400387ea34ec147845500062d8e0168eaa8d0b0e3c1de400387ea34ec6a080031a66012475b806287eb000c1fa8d328ccb133c03143f5815e02cc6728caf07ea133e0148d0e87eb1144024810307ea064472243f580ca028a004c12f0322028a001c0031a7635045b28b63015e02cc6728caf001234e40168eb30c6a1a542f78063019b011c68f400988560c0c7664003820e351422a828b00963ac40a1814503c6347c0048063000635041c380d30bfa1a0432182c3089202bc6a381a319c900260c8804b051611542f785f50bda1a5431386930cca191c34285fb015e02cc6728caf0346351c2468449099e0b0c2d283831ca215ac0708501019a00241fa4eb180960a2c5b28b63015e02cc6728caf1a82120c2448ecd1a7200b403185ef0d2a18d47584ecd80ca041c146803d05660ad4012832906ca0ef407580a09d9734e420e8d4d1a893b262a6840e83df012c75041ed83da07bc11c4ec78d2a19941fa4ec5820e0512345c6930d1538167028d389d87115c181842b09153b0632284d10cae1a0a75fc1511a653af60ca84d09d7707ac0a24eb9851200b414e4eb589c63ad26a6c4ef1a993ade2f786950c6a184c1818eb31a713ad60ca8d469d670a240168eb1853a0dc46874eaf8b0e3532756c17504713aae69c830305a1390672086349d5300b47474ea78206113c0f281309d4b040c22881309d47191474e812e9d430a2c226838505853a16742861c9d3f18f434985ed00c53a7632b861a9d370eb41994e99880a138274bce9308e13a5623882c11d2738bc3334e91832a04ba747c28908420dbc14e4e8d8ada1374207439b815e3944672439987320eac1cd469d80b61a72745c361072d3a262828435081d3a1e1b8829c8c2b0a3430a4e7983ca39e2742c6270ce211b2739c28b0586033c73986429d0711341c582c29d0339bc0258e7f8cde018c73ec6570be539ee2148585091539e60818e769c8b04bc72280629cef111402881309ceb14142bd8570859b0a3c16646198c3239ce34085fc9c1f0164168464d80b6193249fc3db072d08f6120823b047a24fa29fc5571c1d14e629f83fb0a7139c61ab833a9cdf110c2384e6d8872049a735c065010939a628285369ccf141421a85369ccb102c0124e638c4e19c2730c065011115ce2c6858b0bb515be2b784010ae51a861378df2831b028c0b780650319189610d86310c491a460f486a10c431a443104e5f88b616b42b64e5d830e063c0b780869cb70e542b54e5980ca021a72bc0dd01ae021a72ac3630a21394e31f86898d2a1a22728c0650141393e084816f0049393600c840e9c971144160c28b0581392614580550585391e083845f081d391605385ec9c87088c1de4e418d2a17ba71fc46f1c7b04bc71dc0a70ccd38e631e86930bd9382e00b8e0a9c6f0bf41718ac49c6b05b40d24e33881e163c28583bc9c6308fc141429b85120a6a717c6930c79044608081109c5b0a2420b82ef053538ae20b82f308e138a6298859e9c4f0f6c076408f87ba09fc2da408b8116003c0474e25853e0cd2711c58d07b2159c2d94e2184ce02640734e1f890a0d6427f45c98a5a147c20745a18b1a09cc1ea85c90b66116c12585a1091e177a2f3c3d50bcd38762c585270b45179e2c685c904e616d22f0c5e70c05177e2c5859f0b421414217840e8017002c2f085de9c37125418d4e198b1a15342d983ab0a21385e13e85b69c2b10ac1574e13887e11ca708c4190221383e13c85b086ef0ddc1de4e0d87be03fa04fc0690336027a705c01d0141194e0e582388bc7178c32983a49b7b36f441c80790fdd16de2c685b69c130a34082803f0049381e1b083bc9c0b0c0c3094e039c0211c2064c007000203222fcc6950bf119f6349867c964b2c9459183bc9c0318343344de5887200fc15946398cae18e2064c0c91bca0e92306c6950c1937fe182861388ae37da2f2c5e50c2501b606e806c9bfb1a043294dfb80d60282167c28f059d37de14782d08d3b0a3c6fb45ff8d3a17fa6fcc3450d4717a430246498d4619220a3c58d028e117c23185b69bef11941684df5820e051a34ec69d0cb137ce0b681aa85ab0a3c16a4df1820e11940a346778d1a19da6f7c5050a6937966f285f89bdb162c2d04deb8d2a18d2326c465028917a62f486488bcf179c32646118c72195c3084de9849237426f3c3a50c6a379634a86508b6316342d84de388e2378631a86950cd1377e06c80dd014137760b681a69bb70fdc2b64dd988b615b26ebc2ad070137560f8822f035d374e084810b047137460b6818a9b9f162c12984c50b45187e34b861e9b9b0a4414983bc9b97020408d818c8cc7070c317c16d049a08e230ac4350569029e3498614814b029400a80a68bd717ac31745dd8bba198c1fa46a38d0e1a8a6e4c36106f9371e3148dc58d3a17fa6e1c6a50c0f197c303469b8d3a1a6a6e0c24d030d36fe34d869d0c5136f603a807712d536ee24c82330779) (ReplayFast.packedGroup 6 0x3b9c1828d971d76012c7698063191602e46d480b319b60c1c6c1802d1dce0c146cb8ebb009601947698db717fa2fec2f785ed1bd618340538ce51aca015c0b08d57084a0222183c42b060e1a4e01e86929dd70a741e3829a9dd33afc6d74627884600c20b0c1610c4d3b662158ed899cb112c6724ee7991602bc6854ee5884a0a6a182c45706093b8e71786651a5d3b8618a84988c230dc43084ebb99163aec16f803d1b053b7e02c86129dbb115c1818e7a9db702cc6454305860a383a76cc30305653b5e23281429d77322c16b82e505be3aea769cc8b02ba3b5c6d98ed31b513b5e05c8c8a9dab0b8c2374de39bc60a6a769c4f51b7100c6018817d02213b4621b81249d9f0fdc6fb4ecd849a3742765c42d02453afe1b8829c9d7736a46c1842b0d253ade1c382e10585184621281110c220a72313c459085a3b140a181250c4e048a75ac43902493abe114818a9d5710e409145e38bc6190a044c111053605ec0444ea5888a05540974e6f809205546994e2988a201540ca833d1c51389e25e84f89beb068c22f8df49a47068c7134d219a420e1c6914e4b9cde392a332c0530cc9188e2818e8f0a96188c31b4ea382ea103a74ecde107d93a5e06080249a3b065c268447588ea3472748cde108d538b618f8e2c9d1b104c2354e8988ba0b5231ac6350c61022618e80889c9700cc725442188420a72743c21d03e13a0e21582b29aa311542bf848a9a7f05241f64d2387163542690cd21070a348a23ac387071234fa1f6c47507da11ca740c66708d539de1ee80ec80db0c5c0364e7396be2d841de4dd584ea3752737cde11ca939b672a8417006e19a46f5829c9cc7110c1604e5b809a064c222812e9cab105c23744cf899e386a725c3211c5938a67148df09c7f10c41594ce7867e0cf46734e3d87560df2714c6470c3a04ba713c45f02850b4e23282d29c23115c1694dbb88b63a326a1c4631cb534ee1758e809a3f111468f4d39888a34ea0ccc4490331051e08381468d2f16446dd4693851a350a347c2e71a711a1e1468e888d03015474e465f85163a0a32ec1011c21179e2c58e288b4316842f3411582020452089c10102250a66144829885870a2c161412f820604ba096c10302590afe14582be8c630bcc34946098c62182232bc65f0cb9195632b86548c8b195c32245f78d0e17da10dc6970435188e340868e8437188c10d4e2388ba0b322f9c04f0be5386e02a8ea483df0ba40f74e0f851e383a70ac1051cd938162c78e549be301547254de581b2389a6a6c2911c35352e1468e14813f015c04f40c181b60302288c58f0a2105e608481788b5f16342d745b38b1a16ca2dac58d0b69050e08381428283041c0a0431b85220c6a06fc0d701bd049e0828126824b04140924121820a0482091c10502450ac614682b0856f0a3415b44998b2212622cfc58b0b3d16762c5859c8b37162c2cd42d3851e0b4a0e6c10b03990dae149836a81db036407645a38b16168a159c28d05650abe14682ae9a9309e4711408f8b1a023a6a3c05b1be135161468de49a870cb415942bd88860a2c74b82bc9a1f0d841c9418f85e6343a098c4450206312c0984189831208840c7461980a2040c75586191ced35062308df68d2700dc3494d1f82a6347a331c45d1bed033621880cc8c4f09d4331461d8c4e187269dc1530206384c0ca8e3c9a3f040c0ca8e3e9a1f00dc7158de10d25312e71d84708d2b041c34a46938512105c7434671805a018a332c28b1a1d17d623181eb1ce90a76144829c8333040c2f981991d45000e6258d411a3e000c17f815d008e1994001815d05fe17d431386710d260fb423a4d39882a39ba699c02900c5343e1c382c299cb040c748464d820e07ac3264caf80b20b525b1c417087e11ba34ac4631d751a4e23980028d1b110423746859cc617d2001c003189517c61c8868485a30a3c16840038be2000c02c8ecc85a30b5c16840038be2000c16b86131a8519fe24684d08ceb1a5433a45f19a76000c2f88d408bfb1a3433f45fb8302107419180c48be30ba462543f18bfa1a042f8400380060fc402c85fb19c918f61b983a487e3000c1f88d330086347c6258d3b08a20a2c6a08387058618f434985ed1a1e00a40a880628bf702bc62545f388920d0c16043f19896015c76640038006312a1cdc1070c990ad614682b4828b08bc0d240d3806e0dc405f829d01a618cc004c6930bf5000e6a18009000605142c28d49083610846a28d391a9a3ada0a2c00900060e6c0a4814487372d8c1f883ed073634cc02480630be6195c30d812f1d6a351420e8e048737058c0a2cec31d9500267578008819b0a3401e8d46801334ec00481490096054405780b31a663394657810708b2051468f81eb019a352a004cd3b0096000c20883ed015e02cc6728caf00ca35040048d33020e11640b1839b091500260598caf015e3394032804b07da0024332439b8616347c146803d070e0e6c01280e1017a39ca001ceaf000518d631a83710d2a19441d4400380063ade0598cae818b1234250405f80e20312001c00300be3afa759c3830add3aae05f80d280bf11640838003029205140f1805f015e33940f58d1f1a96033469d8d411d560e2431986930bf6034c05f8d0e819b11640838149028a078c75b838b0c861a042fe80d501c23942001c0cd0006)) (q (ReplayFast.packedGroup 6 0xcbc02d82330456377c1dd432f851e2ba401d805b0cf217941978611815e2c5a197c19315a6035c197808b02f602bc5848611163517960578b06877706ac55381fd1a8d0a6e1dd83b1076e377c59240a9888a11ba022c04316b60114013802d01722da4569404583262b4c06b80dd008a02e40438ae5010a02a40bd81830c76179400140a9863a0a6c5ab404595a6064c00680a916be0c740228deb053602e45ab40a9807600340c9817b008a183432e80af1e69011672280dd01b2012c024804516f602a458a4b5f81ae022a2f2c5e50cb92d6e0218ad307760ec41db80af01722d7c5ad8b2517a22b945bac00d1bbd2d6e221819315a6035c5ba8b571cae022c013803d007605ec5ad84191c052dd60c9802d16c619a46f58e9496bf064c56980d717762ebc1978ae5173a022c013803b172a05ec5af8b631c0219725b4ce5716af0cbc1988b98969b0c7414dc41705352c862738ad295bf0c0455bc32b1a89064e569814915be2adc5a68aed1e36064c02b8b20969b05740ab8b68956f2b7c0a48043159e2bb40ac8ab696432b7c0ae80af16392b7e56f814900862bb601d8aec95bf2b7c0ab84ef16e92bb6219818302452b961978e5695a72b4c5d18ae5179a2e740214ad396ae2bb402b8b21015e2b4a576cad3005a2bb45c48ad3176e2d345f04aed95a62d5c02c8aec969b05440398b4c973b00f41968e56970b08cc11180d701ba021c045803b030d2d5e5698ddf15db02bc5904ae981b60374083805b00492b9605c8ad295c7104c0aa846e9567371c1414aaf85ee2e72553c05b1dad0d0606b80d901fd064e0a8815d1709031e0c988be80e3139c0d54043808602b40578aa680873c6c0218aa715c6016402b8af315da2ba40a8807115ee01ce1c3834080e300a4572404381662aac0598acb01663c6c02c8ac300ae2aec228810305162acc05b8ac700860034119822301ae0ec41db8387072a2abc05f802f16ae3cdc30b861b0bf2002c322807100e60b0c06387ed05ae0b6c1b6818b1d762afa79bc0d9025e06440524b5795763c6c0068233044605245ab8153159e3b2c278818a9e6b377c5844f21846608ac7904f3388860b8c7254bd989de2f62798c51b0a212b7e2778ade9e43069c7904f2f8c1a19a42364f2d880a131a018c15900613cae56b84e515bd3ca602582c29e4f063c5574e65872e0b52204c0db01ba10247324f258fd201dc4ac4f1b9e362a9c6ef80ad15553c6e0598f1a8cf3037406c80a9834602a231cc6790c720a6a791c45902852e7617f8b9c9e43037406c80a89e3f097c1414b5796ae052c0ab8aba96af2d5c0a88ab686070c0c0b34f1d82b2380e701865c9e37037406c80af01422b8a2f3c24f0bcd178e1c285e31d4104860ef81209e3312a425a840e9e2f0a4c14783949e2b172c776462b8b9609547828ded0a363c3a310c6210c5512562c8849507793c4e084810703490a8e1ac82a306253c461b0837a9e1f12cc253840e9e1b1484297840e9e1710041fb853a9e130c4c185845705a917fe04a834f01ce17fc1f14f0787660eb41cb4f0584aa167a033c06707790e7602c839c9e0710dc0934f0184fa06b62aa83d90b6506a60d6822903513bfe25c83329dfb171477dc4db04fa16d277cc36901813bde1258dec9deb09ac2d44ef38866048a778c5d51bd93bbe21b84330b453bb612a8dec9dd716fc26d853e9dd31734294859e9dcf12dc255840e9dc709842d34db784a636da76dc16d04fa06aa769c3ad066d3aee21882b49cff0ecc19b46038c42180a71cc435056537d622f81409b730d940604db78ba236a26d9c361072936be02b80249b5312ec6f646a38d460d1a6cbc26b0b4e370c0734d8388c20b326b2c4cd0b5103a606582bb1bf203a2324c5a90c920d1a6a6c229030d34ce2a485a69a3311640a04d0b86360ef2645c42d024119f62fb860486830124174845100c638e416140898cfa0222168c451025d02266458ee30682365c6d9808908ba3b9c02c82d1191634640148d4d1cfa19bc6854341991634cc1a04d5780ae37d21a0cc8b1b660bac6a68e7d0cde36cc64582eb08860d026a6ced300c6322a697c41908dd348e02c866288430dd42104d1d80ae348a05ec439017919f633e80889a17322c0ae83ec99b700f41584031883200c25fec439007e0ada033c0671a9919f62748db8892f125c0bc45ed880a0fe429d4473883210fc701803086833b4c239408981123b6c66d40bd807e0ad2044c0891b66322c05e82ff1b5d02f66458ee3011236cc05e8d5708323aec6db843f1da639fc64540bd9d763b4c64580bd1a16011403180bd1a162ff46cb8db7011236cc21f8ed30bda39f433e866f1caa11bc6c183ef0822347475883411b5102f601d81051d762ff46cb828f011236cc7698c8b00ca016401280bd1ca2038477480630bda029c0048d650706033c6974ee999163b8e0238d2e9acb016464580a305aa06442328d649d772ff46cb8089191600ac0168d571b0610e427c8eb186021a4a73fce7f08dd35967528d649d2b105c7754d33805234625fecc8b009636dc0448db3087e3b4c6d78d191a663b8c2f64bfb887e0cf474a4089991602e46d480b319b60c1c6c1802d1dce0c146cb8ebb1da6022401d8d571a3210947748c8b005a3aec0258eb08113322c05c8da90166336c1838d83005a) (q (ReplayFast.packedGroup 6 0x3dfe010801301093df612785310b45039e13580e69ef70ab41bd4f7987660dfa7bbc2c506213dd6264809103513dce20283ff0ae13dc614f837a9edf1a9c2d44f6d8212041c0d343bb83560eec0d34f1381423c4a2d5c5490b553ab62c88eac9ed70d8414f83789eb33d640d44f6984c63822737c58f1cdd3d9e0d581a508be3b1224bc069092d3b562828ddb0a693aae7558ed49ecb12e42d14f63807a39aa7b0c1b312a13d7e230856c9eb3118c2b6417982f208e27a8c4d31ea13d361da837a8cef12ec5db460f88a63d6208ac60f022919ae33b866a83b308bc0ec81869cef162c58b808f07ba116c7a64e439c8639da7a3c2051e8e083452043b7876e0ec41ca4f5384d63d4a7aecc5502a63222046c08d03093d6e23d840e9eb311542db44a5894a31527abc4550ad93d061358b7501963d027a9c16d034a377404884c91ea6039a7aac2d708e13d4e6e18ef49d03155c58b4bbb896e2eea2a3c27b09b6137c75b45438a86151c2ee8e80894b313c0a78c88828f0f7413f81468947172c78243ef894a0fbc2514f5189523b827a7c5cb09762c52569c08f09a62b4a45bc0ef116d3d366e685de89bf09f426f81a708c638027a5c1bd13053d2625c8dec9e8f082410681bf124133ae12f8e088d4f33ac3534f458d3a0e627a1c2c707313d066e180e49e7f02f479ec3b3067126160de89849e77121c27b4f39838a36e279bc16d04fa136c5838eb708c6377279ac4db011d14fe2df853e8c5f0d7c27d40db81b60714317409b813a026a764cec912a13cae049826701cd3c9e08d8e5880cf020c0334f21837a2602778cb5f0701371e6e380e6828f051c02b8ac29dcb08bc11082331d45026e04d80249daf071c2884ed592a206cc4cf4ec9837623da75fc06b00ca0cd26a3c5651a8d3ade0d38ea903553a8e6e98ea304713aae0db8935837a24d234ac0570d293aa602b8ec49d4b06fc0de88ca9d2b045c0b34e77933e06d447b4e6f838e08e272dc09301cd038e06580e29caf0fec1fb85708c1f19dc3074e4d8472374c0b8840e9c9706dc4e1434786960d1a722c03d056d390e0df81b711bd142e285840e9c2b0a7c199417980d205e2704c09501cd380e0ea82389c030f7413f85b69b5f137c2074d478abe103a699c1711dc133ae2f5828298970944041818a97f7094404180de97c309440418dd097b3136c27b4bd1819603925e6cbaf09ed156e14f83808aa315442ad840e9777093408e8bb782da061a5d7c4d509b2103a074c26301d12a9e17f8aa695c711145714ba385c62fea5cec4431da92e661778e4a8c6b0bcc31a4b95882a1a3231dc4230c752e2617f8e6e88e705642394b7f80a63ada5bdc0371d7d2dd61328d32962b093c58a4b6980723b92168c05505a1048621b81208cff0bd47544421806e108232fc1531cb50d0e029865e832f0d0c22481970cfd2d7e01f8eaa96b7092c77842d380b60b4a5abc03f1c292cc62c5832b064a390c6f645a78d36169c2a08396964b09f426f81371bb92c8e6a280cd030904e609c81668b4f09ac2d3427987aa09e42d94b2186b60faa58ecb1b081e163c0e3862e963704dc26c8ddc95f3136c2df808e95ef2be457b83bc962f0f7413f85b2962b14a42ce4b11834e06ac0328dae961b12f40c54b09898a37b2583c27d09b616c2574c1b513292b962d985af04b2132435180e695af154c7644ad384fe0f7404785b309ae3b22561c27f1ced2afe19383bc957700b420b8d3a955f01247524aa7882e3a4475448e191c205740a88cea91c330a40a98c328e6b30a40a58c268cf323840db88f88537036c06e829a8c7707440894611801a37da0ccc29f0625064e625812e80e31b6404a8764809b149c2cf4045808a0134563861101622aaa026cad30c2208cc115807115a613c402681070cf201143088aab1596010c0c98ad3159e2c8456b8197087e0664561863b1e4e2afa0ccc0db01ba0ae417383430e6a2694012803d061d0136022861115562b2c0c98ad3157601345538ac3155e2b3c173819909ce2b5a557c4f115a52a9e55d80430c76139c55f8ad7154e13c45674aa7882e0bcc68f467980862b4c0068ae48c23010c5698ddf001a2b940228ddf00b22b0c56580571576064c5698ac705c238a479545e580721094088408d897a021a022c04515a6010c572808c8777015c728432f817218420a1c01b1c9901160068045046608ac197845907762dd40d5816302850eee02284e315a50cbe1978ad3008a138c0068f21015e2c32197c32f15a601140c983bb09e2138c094800d1e4202bc58a8b171c522c8a1ddc00d1e3600f427883bb05be0bc45d743bb972a0b945cc432f808a00346ff808d808a2b4c05c8bd8808b2b4c021804505ae0334557808c8537041401d8024808b0114046c04301b2023400680af1ca22c72046cad301722b945e4404580862b4c06b80dd008a02e414d8027005a00ac0148b571662023431d818300050a6e05c8043053617941978043008a02e414d85e5051e0eec574803d0cf10eee021804501720a6c2f28ad301b6037433c8e090c76000c5e88b7f08320eea33ccddf015e2c4231dc4311d6117965698b57001a395a14dc0b9008a010c569829b001a01645728610853702e414d832f9642377c308429b865e105c6ef80af161a0a6c1ddc0491a3d0cbe05c80450086) (ReplayFast.packedGroup 6 0x2e7c5f2845d1965414e17b8670a0a317bc827cbdf1bd619fa826c41308d9412e5ef82eb159941265e18d57975a0b7c5704cdd99ba2e7c1778bc699bb0bcc17c8b9a99930d6c2b984f6998b16442c68cc4998f2e0402a8bb0998b11742704cb788b61382659c5910b1e04141468439081d32c620d836f063e0a62656cbf716c62e924a5c443088a2df23f4c417082a2ea22eac0bd06ae2ff20fcc24b0ba903de07b835b011613b461040f783f20d6c04584eb09ce13b41ae80f7129632cc045815d00962aec3f481b3198a32dc658817f1a8a32b2662c19308263372659c35b09da13ac0458cd892970bac82540f786b6022c275835d01ee252c22e8663059a00346598cd505ea326465f4cb385ee0bfc65e8c998562323e15984351b91252e66282ff198503de0fc835b011613ac27384ed06ba02bc07b8cc71a46326207bc0af01ee348c64d40f7815e32cc6628c9302a601242098193032206cc0db80a501ee252a0fcc35b011613b41ae869d19920d741ad84ed09ce13ac045904919b2337405782eb0fd206f40fc815f01fa23ba3f4c959079e1fa20fcc1bd02fe06cc6478d57034634740fc8994a0970ba466a504982ba3362823c45308be059a822c5791cd1064e2228192a08712f427d4ee9849e3ba281fc02d083a0a727c4c1df1f113926724903f18d9410682090431b260b946d2504385d20bec6c75041990a31e41708c6ca07f35c417a8d929a1302bc6844e499c92321416f8d7e9c930b6c1748c60874b0e1c1d2445188a2392231cc323006618e42fd4ee382fe1792353c6a71dc540f61e98db2a0770eac1f550399d360faa782c5cd1e0917562ea859ea06f12e481750358496174c7a44fc78b9e3f1a819c27d0b6140c622b82cca05f172c7d34fcb88fa0c22256c4ad1dc11a8e04c86a29acb094c7e540e384c6038a31dc2691ac900d601a863a96233db458840d38512034a6adc1590296356a801c28f020e400a816d0051fd640ae62d82ef18f538c612f8e30a05302bc05680b1182d409e05c80b71815409600a800d01094076232840e992f407461880b3192d39161988e44a0470f041df890ea04305dc24c48d391a6408405c8c30a043234c67f501fa00a401e62d900718f5407605680af1831406e1d9837ca03306f446750178296055c628500b820a402a793c24d030e3c9c0c55015861a0a34150840ea0270f0c1e08914a0230f0c1e2882e88e70bf4239500f85ee35ca7bec4bb1ef9403601e82b4a00b40146bd82df1b21402e0848186a013401462d900785ba3192802c2eb05ee35aa50dc3c110bf0efc50d485b90be06fc42d47ab87860efc3d543f18866131a060c3690181033e1f880ce926306dc498500388ca3c62800c17f0005333e0bf817d199d3ffe21582b49ffb0f0c1df8a349ff7152451d4ff9904e01dc5124ff7878a0f041df883483b309340ec478387820efc3c14ff58dea06f437e4f0d849e3c342d14f2d87f63cb27f9c4b309720ada69acd3518a6052c6264d3582ae054469a41c587fa101c26340c1838a03027f8c3c3078a0f0441d4ae99fe206fc5744ff191aa06dc4774e4d849a39327f7c3670aba0e5a7f6c3c3078a0efc4244feb9b0e366c1758c6e9fd310c41574e45886239127f3c227043a07826e3c25f1b8d380e0ed8e029a9f353c7f3814f02b6314a7f3cc4d02aa34d26a7cd4f18f605346b04fe5886a14d2437c86d10dd3f8e117822103c13f86126811d0852061c11781e09fb33f6451d4fdf885a354242dc1bd10b53f761e183c111513f5e1e183c114fd23067eb88c0925b0f0c1e08a2291a702bc0588c6e90df21bc0d9887c9183234c0da81b31181234e49681bb11a53f6e20083f70a6921b60de81b710d9217e42f81bb10dd0e8e51983a3142929de1e183c1077e29da7ecc39f14653f5e0de81b7037e22fa7c6c51d1f193f56130825f1171169e1b085a69fa707047e14fd19c1607327e7c4370a6d027e04f81ec9f4b003c7d24fcd801e0034050450b9b9a142c1de4fcb89823f26292859c839b14340e641e98382098c0f4469181961a422d5c25100fe037a132c2650b55396e1348e5a9f8f092c0264697892a1a5a7e2c367077938ce2308e329f8705ac121821a989712f46254b0988023a62310c2531611079e0e0825b1f2218840f34f13803e00647894fc184a608e27adc4831eb53efe6e784c50b5a158c69985c89f7b007400b80a28cf7187433d4fbb8aaa3a2a7dcce6706f93dbe28485369ea704cc13a8f5283a707040e946738266035613a8ddc81a309847b740099a0a02bc63c40078ce6002406a800701a13ede2938dce8cd719ac2504fb58972166a7d9c3db1d153ec655f83789f5f14142b64fad897e3eae292859a9f53115c207419989120662086c51302193e9e293859a9f4b00340514fa384ee37927d0c5051e1615b2740c983037a290a24bc5bf1d01067e0cf84968d2309942a4869116e93e7e2e38f349f3b05b46e881871f3700ec092c42d02493e661dd8dd0821b04340e94f97885a06227cacf71076638927c9c4591d513e4612d828297a3098c5e84603807e3ad20f4c0cb03d2180c0724f8f885214da7c6c52b081d3e2e0c581871f1300ec7684f87803e00440434daf8b763cd2503ca071542152454b44dd89ba36ba7c2c5cb14813e0e728805906193e060758dcd0135)))) (q (q (ReplayFast.packedGroup 6 0x4b41d783b517be0e4c5668b4907160574481433995be10b40628cc9090a2ecc19c8b9f17ce2cdc21086331c5e0d0c5a443399992416c062838503de18fc3218deb1bfa0ce433f863d8c7a2cca19cd05b19922b7c2a08485085a2ecc0f7863f1bd603145d4833906e22cfa19cd03f09e20ce2664cadf090a10b42c8858f075e16340828cc908aa15ac78b840e999313d46044339876a0de41d782b907262fe45d28be3067202225d9c58f0b163d3429a4adfa0b62ecc096842d09d603142c882350b1e08b408284f515be1c042078459034e2a3c5c94adf89ea2b7c22c8bbf82a22e4a56fc42d025a122c56f820d1f352ece27584f518092b7e216812d0b2208d42c78225020a103c27880130316048a547c19511a90ce61b78385151d031616b8adf067235140628b0d09ea355a586cb0d05ca0b7c5cd4b0d95920b6456040c585ae0ce46a280c515be2b1482f8b9686732b7c06282d7067202f45868335825a0ee419a8aed06650ce656f812d076a0ce47cd81df06f92e265c48ac905c22b325c4c2e505d22f1a586c4f520910ce609683b9161a2d7c19a84f106712c3611a822516192b7e56f80c515a22ed4174904a95bf0314105867585d62e22105c20b158919ae71b8ac905d62ec230dc61b0cd62ecc16c8bc68cd70bb416d8bb08c372e5c5cd82e1173d031630d8cc9171e03145d08b8f20c5031666482d705fa0bfc5df815d057204b40828b9f16be10e46598d4502f6119c21e845d063a19ac5f28cb3087a11b40248d45063a04b45af817b0cd2199c33a80a7018a0ae48288adf17c519ae82b8b8d091a19ac8264bbf99920ae42098bbf17362e942798bac977f04b430181df177d186e6648ac105ae2e3c568861b159204b45af8439046a089456f86930315332666482f705e62b32664cb8f20d62b4265bc2ed17bd2e3e082842d1f512e2617f8bb2965f13b45e14b0f808e414a55bc0651d2d26ae72384f888cf16442c7828f2039112e2768ae0800b12740028ec6852b117c2c8858d067e13840d18aac84170b9c566418389da2fd2096c15f025a112c55e818316f205241018abb16f9080e5c1828f05ee16441dc8237075e04141018b911c6610dc5c78e9d0cfd080e220818f165d060e0968abd02ca08d411284391966060c5be845d01722e0456f83011d6235140c58b570416080c6644183825a2af40c180b91701060e0968abd030600a45974183825a05242258abd007e02cc0578aef161e0cb473081831716104c69d412d842a05242258445052a119c33380a7025a078c71786690ce22b6c20a8acd17122b144d582d705e632dc56049ab95b6078c6628add0a060a3c5668deb020616442c7858b076a04144d58cb3081e2b041bc843305120dbc56a8ec71526127414c49ab83c6331456e8235045a11740d38ad9156e065416289aa998b163c2c68f5e9713163402a82e71d4211447598adc956f08d4116858d034e2b640ca89cb0a9226fa096c12d1c3606440ca8ac5198a2b62338c58f0b1619c2233c44b02920fb414a84671582112c222814905ae11b42098ad5156e2b2430dc2f91599119e22584450292105c23642958896119c0538667052a0bac69f844a852b119c05386670c3639f430b8deb089611140a4858f0b1641bc832829520e2077c7e7858317122f1c82a82fd1c252e265c48b40a0e311b45df82fd07d941be8379065a0e21fa483250718b1e162c0ef84370a7a3f3c1b68583175a3ae620b82f71d7141be832841307da0b5c17f8ab717c54196222846c996f0ed41be80bc88cf0124225814908ce0bfc17b82eb196d414632f8ce517a62ec46918b18977f104c20a8bf917aa2b7c5df4cb799ca4152233c44b0292163c2c58467196e077c7e78583175a00b45a84cb782920124225846720a219bc73e905300920524225846719ca2abc0c88cb71cf22d0a65bcba70b22163465b8baaa0a31fa40a480a896a3105c2c7858b03be10dc29e836d053a37840544ae380b2028a233c049029233942338ae301722f4a571c44b0292119c659845b15c639e405c8b4695c702e45eb467183be3f3a233c149009233942258cb3088a119c33380b30ce2117422d8ae3178239e45a24ae3996605242258445009233942338667016619c422d8e2f15c62fa473c8b4895c7111433281ef16a519c6717843916023ac45f28bbd0cca2d42233c149009233946598439051a112c0b285910772163c11b83af0b160414571846708b638cc5fb8bbd06562f94263868f1d2a30042bd8fce88cf2b8c0248ce51966119c22e867088cf32cc2338adf17ed19c6659846709da139c5718bfe889705940a48b8720ca112c3388cb308ba116c5da8bf30d022d2a338c1651742419410a8ad1029208240168b870092163c2c58fcf17e24144031444ba0de41940b28ad1170e01240a48bef19ca186c73e844b0ce22e82225cb8700922fbc672861b01662bf4322844b08723ac45ef8bb50cca2d2a837c16520c34184568506d88ba2ed2832c16515a241945d0906b85ea2f7a834c591046a08b42c6845d1a460694270506582ca2b4483290631769419e1048b56a0cb059456882e917bd418e21c80b315fa3ac4830c0b91795417e1788bb120bb13d45e144cf899e114282dc4f515c13ea62c8858f051e3ea282cc28f1c65415e5c08b7916fa2b7c5c550559766) (q (ReplayFast.packedGroup 6 0xed4082815d16c619a46f5812100763e240578237164e016455b4237818a2a9c2108b36824303140968235044a062c0908b0308422b9a091c04f018a2e5c0918b630cde39f45628b0f1689048e027815d1589009e0278027177213cc5e14027825a2e3c0138bed15da2bf40598ad0804f0a3c2c8858f020a009c22e840f086613b45ff40538d3a41a2019ce8f1bc238aa013c105004e00b423384330bc500b60a982c0804f08dc019812d004e2fdc5768b0101662b62013c0c516c619a46f5802700a600b456a4053804e03140968053024610dc5fc8e8f17c5014e01d8ad501662bfa013c0c5025a3bcc0298027169908de0628105174a2e9c219846716f234e40248ac080670a3c062812d0b220ee411b83af020a0a646568b6315da10cc58084671c6600cc5c68c0316a22e5460042998cd237ac14c8be50c622cf214cc43f051e16441dc858f046e0ebc082829908c238cc773843717f22b545538be28533199c0538299075e0ed4232805b1cc90a6614c84f3171606545578ad485332e4c0ca8aaf15c1065e0278bb1171e2f2c0648bd51736105c062812d032e2e041cd81e303d62d1c5eb8503088211ac333868b0a960e245e34197809e2ec40648bd517362e3c5e58445082e031428b8b348193163c2c5867080a716442c583f0809f014c14c80c9009e2f2c0ae8ac8809f0a640298abb085a014c06482990b22163c082804f081e11645c081511591013e09680131d96014c14c804f046a08941da818b17b6161c7c48b3506fe2f541ba87a480a703240968053032e13a40588b2b1a3a2efc570419780a60324096819701622c7c68e8b8702a22b420cbc0530192065c058815d1559065e064812d1a3a065c160c15d1579065e0a980c880a7014c05c8ad880a70a6419a804f00a6065c027812d15da0afc06482c10642057455442c1867a0a6419a82b9018a0c2452642bf816e2bf20cbc299066a013c27c8053867a03142c8858f020a10b4029840f0eca12143cb4053867a116421680c50b2208d42c7822d020a11e40cb831f0642014c5c581a7032a2692029c12d0fd1013e1688ba1009e2e942778bac809f0a645cd804f174e0cf40278ba70892031415f86830c8a0b040298b42809f013c0968d1d16f203240a88ac0857f0b445d0842d05320cd4062812d0b22163c0828197057e10f42298459174e2de42468ebc857f16442c7858b081e050c3cd849d175a13a45d3844909a206440ca8f2316f1065e526877f0e05013e1688ba1085a0a645cd80c516260cfc02781970c81013e02785910b1e16346f882c1057e17cc5bc843d089a0e0c5d38e4717561d94242856a832f17f40cb8ba709d22eb2168cab10191063e027833f1cc5032614c80c9173604b40c78ba515da02dc578418f8532032419a80c5025a16442c7858b0b1a041424d818f1742110c209846f0cce0e94380890911fa127c46184f906860b447238bab06722de21a1c0c5025a162c1da8437023a0dfc1a18ba8874b063c32143399c5e029c14581031c3611442a285490bba24a424e8916831f032414c80c5025a0414216818f173616442c78701081e114c5d3833d11fd063e5cd85910b1e11e45d6840f09d22e9c19e870481930a6419a80c5025a16442c78105031e0ce4216847d067210b41d28299018a04b408286371e9a163c2c585350a7a15e40e78bc717ae0dc406446378b22163c1da837f17aa2c141ba87070e050ce60c7841d074a00dc14c80c50672110c2378e6d0cd20dc46f58e2d178d0ce60c78299066a0ae4062812d17960c7c18688fc831f0e9414c80c5031e2f3c55d8bcb088639b41b88bc6831f0e9414c82b9018a04b42c8858f020a3d3431b843715be063c33f837112021c1c19c467f8b22163c5ef8477090a1c04207418f825a0ee41d783b50886063c7998be315da2bda31bc3a51e9a0a6415c80c5025a18dc234830912020dc41ba8be68c6f0e947a68299066a0ae4062812d0c6e2ccc1ba89010e0e0c2433f812d0b22163c0828aed08661c0c57e4637825a0c84487837517f218dc2718bf0966704b45fc8aed160511f618f847d11f91c0e23c840e88fb1c0c23e4b0592020dbc5e34abb89de2f6a3f4caed09de2c1233fc42d018a04b42c8858f020a2fe433f840f08b2114c5c58e2917ed19fe383836f17c5190e14c82b9061118de600833d121911f6207847d12250e9614c8335057203140968b35074a0c2c47e43a5825a0c7c1908b3b15da2b9a19ccfcb081d0a662c7858b0ce2190c22183a5053203143f4833908e2199c717866516850ce614c83b506f2190c1d28339057203140968abb0c6e0dbc56d464386722e841d28299057203140968f4d16720dc431bc30f12010e962c7858b0ce20ce43218ba115a20a640628bf106de19fc31b8dfd074a2d2a56fc4371765190e3218ab182ba2b02321c58f0b16190c338c43703be3d3429e46438886105c062815d15b6145c55845e382ba2b52064c3850192178a168ce2f014e16442c7858d0e02242c207846308b62de45d38df1099a0b4231fc58f0b1a118c0f5856c85330a6419c8bdf17d2110c3218be7173e2f7c062863f166d190e2bd86708c7f105c28bce9108410d0e48489010a2a239a14cc33905720c3c1a14005882e140c23586691bd61a2475c829d0532145c0028ad48687150419c82b9018a) (ReplayFast.packedGroup 6 0x2d02098c06317862fac1738443000a2ddc2c783af0b1a0ed40988b9308be050c6a181eb0af615d45708c070706056c7948e930d1d050e009858f0b22018c5e18beb02622e4c723845f020e0b9c23483af076a30241c9838514ca16247c6843514be2eb41b88b4082630b9c0028b770832053c02a813118121a347498ea0826301540028b77029e0b9c2218419015204c433381e31c5e0a4a069c00516ee19143378d2e80c700145bb806301a62fd40a7829a81a7018c5a08149000a2ddc1128231076a115c73d8c0703c207440698bad06fe0dd43a08fa908fe2772069c013168200145bb8c0703a208c411281e10b22163c1da842b081e2fac1be83730e81018e5f5806318120ebc1168231076a034c5d68b55072e0e241698b9303e207944fa82f515c1034e03180d308ca115c6048bf517262d541c481e50c322d02069c063181200145bb83af076a034c5fa841902861a3433380a716aa0e5c73c82d31725050e0698bf505fe2b82069c5910b1e10ac0a18df680c7163c2c6846116aa018c5fa857f0c7e0a642b58b930706014416180d303fa3b0a069c1e317d600145bb8bad084a034c5a042c380c62fd45f584611a8216442c7814315c210ac17a8bac80c72b845f58b55000a2ddc01582ff02b6011c0318e7d0cde1064054829b8d3a2e4a14cc58f0b1a3d5a149c45b0b1e16346ec857507060b0c173857f17e900fe01f8b5f1d9a3ad2146c01305363c6a010c63b1b863882009c29900260a3414987830f560d6401042998532004c1468293077e1da22a5c5cb1e9115161ea85ae8a7b055c56c44a5894a05340ad8d628a6b121427e451798f205346af44d184d2133404b864886df00145b38b5d06de2dc224fc005200111ae11a846a893b405c001447d9aaa054c69b446f882e00e40ac8de288d700140c34467800a08d4112818685a309f4168444d84fe06b2225c4b91dd910e625d8f14886712e478a430984a612ec2ce428f84a636a2146c7b1051e0a3414c83090edd10362e984bb1ded0b4626d81aa853b174c2f3429184aa037a038c48509fd008e03b8c948027004c1ae82d080430a441468efe80370f542de83ea80270a64219801300360a742c5877707a203ec35d401b81b201c2009c2990866004c1f48b2900260fa4595829c80271034011801b0026008421c86bb0146377c0508f810b160f443bb44398036008407880a088670a6407d86bb07a21ddc6db85d107d60f5c36c87190d761d9400d802101423dfc04a8075193510861e9839487e309bc71a434387a60faa14cc28d051e0d0c1d2829909ea39221d2d00505d20bfc17a8d6c86870a641f884f506860e921f8c28d051e39221a1c28f051a0d0c19ac2db05ce317214cc29906690e96147828d200d0d0e62b833f85e6319a19ac28f051a0cd462d8c6505b231ba19ac28f051a0cd4147828d1ae60b7c6c3429985320a3c146833918ae0b8462c433985da0b6c631433585e20b946b5429985ea0a62190c09501cd0c26242830e85a30a34147830a85830f6c1ca4293851a0a4c1bd429d87ca373214cc28f051a0bec1748d68830731ec0ac8c4c825b15dc21785971cd103161bd8e3906f9013e01c829c804f11843434005809e009c5e3812d000a180c0e78cb316be03141da81df17aa0df459a8bfd06e60a645e584151c4e117422f845b1762331c0c18bd6853304b4002860303be0ed41be80bd08f232ca101c38716a9009e0968027000a077c3014027825a00145af83b506fa2ff4196832b004d065e162839283272ef4601838517c9060e2818ea11ca61462027c0b9009e04b456a8aed016e2aa2027c349000a32cc24d80b90326013c5628005018a32cc05c819315a210f415c8197157a060c0a9845b15ba1a0455a41978326001424d834908720a342c8858f1355064e00280b9196610f40628b8f08a611640c1cac515b22af4246833d032a3b046f840c9872a15ba027c45d09f1009e11a82250315001601380b90009009e02780c9009e009c5624123887e11aa013c005025a0414013812315aa2b04576843303262aa4233843f03062af20c9c28f000a04b42c8858f020a2bb42198467081e10f422e8b01171a060e0a98b988247009c002812d17da2bb415f4121996237ac3348e8c804f009c1478005018a04b42c8858f020a2b4456c8ac108ba103c21b8adb02423a343348deb19622b32090cad1088a110455e864d15b9009e24d84c9000a0d2427c4005809e00140138ad101932e3c5624027800a065c0278027176a013c82e4027800a048c5c7802717de2e84064812117e22e1c0248ce5209e185a091cb8f02a204845c34027800a2e3c0c18196800b065c0028027174e13b45d64027800a065c013844b15b1009e0028197004e013c5978bbc804f00140cb8027082604b406481231802080c5c684450325080e1cd81eb180611040c9caa717c9048e2c8858d08ba13840c8812102ba03141018049032500160cb8123087e009c20980c5020a0014560815d08de199c33680a71bfa08dc5bc846500b6119c16a843707062ea431e8b9e846f06545574121825a0ebc1da84650736016c0f58e64800b065c091843f004e104c24d80c5025a18e40908aa91f122b6c7488289087e03140968acd06de3a3c002800115ba347c3268abc824303142098639051e10fc24d812d0462))) (q (ReplayFast.packedGroup 6 0x8d41168167034a031c55e4131800a0bf40ae88c302431a740b34113800a044c0988b6c822705fc0be8afe822301248284039806e00142c8858f0b1610c406684c709ca400c0b3906100722b240598af4807308d411681a70222054c01c4111800a2af45ac8b8d08e62bba01cc0050072044455c80b315d504460be808981722aa201cc8c3117e0bf40ca8ad8806f001411a8225030a0334235403380c6418401b8035000a16442c5808900062e6c01c815909ca2f4c21f811119ba11bc18e84c7085e2f540198bc6822300140018159173600e40bd865d0c1a19a466e8b6281a72f5c2be8140811300d401b811105de02e404484e515b102260028ab902b200e42c8858b087e2d8c2378669063a18342f2817b098e10bc56d8033159900de0318035000a08d41128187006e2d745d2817f011210ec2c1895f19ba2e82044cba119ba004c5d0800516ba05645d2817f046a08940c385910b1e1c5c46184f9208e103a01bc3b90666018c01a80050112107401b843b0226050c0698003093e00e40ac8f2f0cb9034e0a1800505de034c5b8812116cd050e0098005046a08940c385910b1e2dac5e5817f063e256438d82d909f241b4207411380260ee41998005046a08940c385910b1e10f4207811316d62f2c0bf831f0e35044e083844519ba2e0418f875c806f00d4031808907720ccc0028235044a061c2c18113006e11042228cdd02820c7c4ac817f16e618fc5ac414197ae18fc5c04113800a08d4112818700c62dac5e5817f063e32dc4ac403787720ccc0028235044a061c66e841d000a034c001831f12b206ec0028de3006e2cb2069c41d007205fc78e4089800a162c5e78b6d17da00e4212815905de034c2c180891caa19a46f5860d009e044c1b681cf0a7102262208445011218fc5c540d380262fb400285910b1e10ec5fc80d3087a111420781071715034e0028b6d007200cc5f14063802600d40028591046a0ee42c782250b0e018c083845902c618fc20784ef1cf610ac27484f5030e0ccc0698ea903c605040a1814f17ee2db45fc8089169e111c5f183890291053e002814f00060c7c528414f82fe230c4ac8157063e2b220a1c00516ba2e940bf895e82830504586869d172d0506009858f0b22041c20784110c7e05045e78bd517ae140c5e9800500060404144848d088e17743058ee302ae2b220a0c2f105da2b32098c18115d5034e009806308b2058c01a8587046a13a411681ab0282078c27a869d075e03b4277858f0b22041c207842b1cf618fc11a822d0356163430d814311a6034c0988157158a2b6c56e8449070a2b040a4c0390c4504c630d83b506f200141dc83af1ce6000c1b78ce714ad034e430890b11aa008447f4063806a018c27484f508ae161c0a484ef1cf63b0c11a822d034e001411281870262050c069814f178e0bc4566414f85ea0bb456440d3829e064c0bf80d3151e2e2a0c9c3b506f200145ac836f032a269a0a7c3b506f2230c4ae80d306dd050e0028235044a061c5b7853d15b22f945e9814305f6230a0a4c005046a089411684ef034e061c0a78ad917ca2f4c0a182fb0e2e05220a7c193000a000c5c0814f179d064e00280b9157a2ae456a814f832a05fc387814989063ea2098cb9b022302e456040d38296055c55e4063806a13a401a806301a6044411a822d034e004c1da83af072616442c7858d09ea11ec2418b89081e1dac3bc87610e5e13340c94111876a0ebc1c98005046a089411684e909de13d40d3818702222e045c18b91171a0b8419e838514b1044608881310286065446a88d9057623720a1c00516de05fc5fb4131800a052c0d88b6700062dcc1c282e113510446002811102962d9c5b78b73070a06544994111918e230c15d88c881a7001411a8225045a2d845be80d309d213bc0d38bbd030e2ee40ca817f029622fa069c00516c20524562802b009213bc5dc841f02fe044430580a719ca13a45de40638b0e0ebc1da8130806b018c5e1803517ea034c5f58b41000a2ddc0a18bad084a0b6c5bd86331c5e2b840028b77029a07bc5c98c090afe18fa0a1c01300c62f0c01a8bf501a605242158d51181200145bb85910b1e0ebc1da8beb07260e140a1876b081e11640a58b9282630e5409840d381a6050e0318bc315c20ba45f541318b1e1634094c4550ad5034e01a8bf500c62f0c069814302522e4c0b189068253004c0318bc3006a2fd406981430b22163c0948c0508a604c42418771081d050e2bf8c09070a2faa098c013006a2fd40948c0508a6034c1c18063178600145bb85910b1e162c2c686ff1212242c73d840f180e10442158bad0262185c70d81e30a9215d46044129828613240948235045a069c547414380261324094803517ea164411a858f045a069c0ca872f1eb5034e03180d3075e0ed41ca4131807237ac306804f0a2a044a069c03517ea018c5e1890302c62e4c570805508a2191c30e8ce5180a02e42758bda806b018c5e1828b000a2ddc08083af0b1a0ed420c8beb05ce04c4602803518120e4c1c28a6714ca034c48182bd03fe132c2a189f481a700140ac8b76806b00145bb803502b62b8201ac06317862fac173858d006a18fc5c980d30ade078c10184ce81a7018c5e18beb05ce110c1c180d308a100d61738443000a2ddc20c857b08e2301c334860d006a) (q (ReplayFast.packedGroup 6 0x1a6c0d842118bae2c82103c6c7037e085435641c58b8a2c82089c0d9022506c60738f751de905ae26d81a68217085408541138b1a09fc6e9410b8e4a06f43a980118216081c008410b82160046008816b04de1cec38581b10e49042e089842502160f0c390410b82261094008826f02160f0c39c410b836207140b5810b0df107160b5801104de09b4389872b03621bea0b5c01104de084439d821103661c92085c1c50226091c0088259038205ac312869907860f3413782730b2a126c228842502161e1a089c01104e2044c07e80f90dca0f143544113802209bc13981130e5206cc39f4113802209b412c840702260a141dc8e5b038218047e187248227101c008826d01f20a1408983b983661c4a142c1b30e21044e0e08113002209b412c82851f863f1c1dc4407802209bc39e84071f8e03e439b83cb0d65101e137873a850b1d243938fd30e890716008826f04da09cc1388259080e0a1439387bf0e8a1bb43a481c50e790a161e18407050a10943d9845187a203e436144078a260a142e78011043a167a1dcc71d07961aba142c725002209cc136826f04e209643a187bb0dd21d1c39d81c583823f0c089c6011cb5042e20384030bb20d6c27084fa803f0d6470a401180220a1407c83d10d8d00460858205050a11a400080f907fa102c2c585370772004400f80850d96044c03a81c516060d64712845088d31c94142c10b050e10941088285020e04145c9814b16ed0a162c5870d07861c22085c1090032042c142823901ae3c6c008801f010911463db87430a2a1e82046c24900220424082801f011a402a227c3d30b4d112610a82130df9111e1e98448884b111c21280fb042a06fc1e886ac88930d846e4857b072d10962238425042a06fc3864447884a111c07e8756888f03f407d844387a21ad221fc35d0a69109607d8215087e1734008801f0886021c2128109020a094c0c244438c421092220cb2106b612e47694425837e109221fc0fd0b9a1ad410a86fd079e1d2c310843d83761c5221dcd2108ea34f2212c1bd0de9108e376827b0e79107e1ec8fba883b154c2a68137205d106625384190b6a0eb46f682210931106610e8dec882b136c2db440f8a6237221dac457195d0dfe8149027185e02cc64a4375867a3d9a19cc3a5205a0ce41b7c33518ad0db60d58f6d01350cf600a800d010d039655980e4863f05d425642ef87420d541f142d3885237ba161c06f01750afe2b1855d018d0af62628be085370f642d742998a4e37220aac3d50b660a642da40a98d463882024c41700920554829868501510a6622d8ded091e032213cc55704f1013e21280391c82013a14ac059059d0a4e247845d018d08de19d8b57000508c6026902f043e087470c85b109ae04da105c03d1c8a0adc21a85a28027004c726420380263c320f7c0131f1907960098fbe83a3004c26e409b8026026a0d1c0131d45064e0098ee4831f004c56941818026351a0bfc013162105f60098b1c82cb004c56b416380263b9a0a7c013175d05260098bcc8287004c2a84141802618aa09bc0131e1d04c60098f188223004c6dd41018026393a069c0130b91033e00985a08193004c2ef40c78026103a012c013004902d60b28fde811337dc1ff831a808f011c05f80cf0071018e1ec85550b5d012e47781bd118500e60158b64806b249c4338f4111d900ce1d7858d076a331406440318aee14e4733837a805b16047c74001805a018c01a800115a200c40448bf30d3a2ed45ef804b000a2dac0ab802b03de0ba474f4031970e00e42c1857d17e22fcc5ef8503089e13b40028b6b08462e1c024816702ae040411a822d034e2fbc0ca8ce511aa1bdc30b82f50c1a3b1c5d08627091a2bf40668bec805b000401a8039018e00c401680350b0615f401980b505fe19d45f48b8300a611045f28e85046d02d601a80c7000a018c0b3802d01a60002018c0c70002018c01a803100a608d411681a7005a00141128abd02ce2b640ca84f3030e04c445f40318416031c0008063006a00e44a5802d0b0615f401980310cce38bc05a8be9178219945a940b5876a0ebc1c9800502ce02d45628acd070a240a063c0c7000200d410a8038818f00d400080b50d3a031c33a80d38b1624241f483c31209031e05a8005046a089456284f3159a061c09882e7118502d6002815902ba2ae2044c57d0c7d00e614383e90ae500ce0028419082a2dc2018c0a908e211045c84001806600dc0318035000a00e404480310002000c5b58b6d15722d8417e841302ba2e7446184f90cce059c717818f018e2c2a000c00520c219ac0ac84191186059c05a86690cce1834717865d000200ac5648ac51746398c14a8ad8816b05641f64031811200dc2c8858b0862033426384e500620afc5e54031802602d4002858f0b1a19ac0ac871712c6230c4ad8f1902ce10f409b8d2f125e19a4266860d00622c0205ac0050169022600280d3019a022405ac003157202d4575408982fa022457a40d381a602e409840c78b22163422f81a309c100e60198063006a00e406381110263001455c817f15a9044601a8063006600e406380b901a7127c5e740c78572001483080c700062b240ac841900561974305860d014e19a4088846d0882034a063c039018e348c27c40c7a0c2001401b81311572056434e8aad000a) (ReplayFast.packedGroup 6 0x15ee07883d301ea15ec1e885810bae084436e83eb0efa0d242ee45818f121ee42e88b208af70f4c2c082110af516863ca834d06a10d5e806833286a31bac2ee879485130b3416783f7001a0aca078c0f501f603c41ea85c51df600641448357079e0d4435585b70d7d0d5e1e786b881e316bc2d085b301e216f43de40f18b66177c07883568b7b17442de45c98a4e0df22d9c5af0bde16842e883430b92006414585b306a236946c785e71b061b8c2f9cdab071234b22e4c5c90b4117be07a83490b4216bc6db85e50bcf09841e785b70d7e09842db83fd0f2917960de86d08bbf0d242ef45a181f60f342d045b38ef61b5c3b18261012a0d2c2d945e38dde16dc3cc45df8de61e742eec25f0b6d173e2308e0e8b5f03d42d78261078e1b8400c876706a21e442dbc0950b6516be07d8357879e1b3a144c25d04be1b4a00cc35d003216bc144801906ae16bc2db85c987ae170e2e883ea8b6f1bbc07886cc8b5f0d5c00c80f50dde0f3c36e85d107d60eac7b883cb0dc1169e1538f108b07159c7d9435787a203d400c828981f61aaa00cc35d0512160c00c801b0b5d006614485a700360d241ab85b7012a024c3be8733079e09f435f8255003116de12f85b30b6e1df22d9c28b0b65169e2c1879d04be170c2c18289012a382430285e90b4e1e3c2e88b211e9212e41d682551c2a1b3c1e587ac8b87160c14583490f3a02542d9cdf91c11160e14485d10b660a2c2e1834906ae1df404a85828b8716cc2e185c901f60f2c35e45c98512170c07d8621079615f40de86b08b870a242e1862107d60eac07e8f710e3e06f43a745c3851216cc3c087890b7b149c23545b38b6602542dbc3cf0b3916ce07386050bd20f3c2ce85a785160d2c1a24583868a192c30480e6876b090478f42898b4e03ec07082890516160c1e883cd07921af436086bf06ae0a7c04a83eb1ae233d41d68e251f060d0c1da45af81fa1d6a2d3c5a701f61b341e7878b079611b43d445a781f61b341e7878b06ae0fac2eb87b88b430f3c36645838bae160a2cec0fb0d7d16561ea85c107d5160e3dc83d10b0303ec364457d81f603f435b457b81f61af22bbc3db1b6515ae04d80ec8ab705b410f81c9030e374401d8024826704cc0d8455782da053c79d8f8a8aa30a7c1bd801f06c604c423c83128a9712141ac83128a8b0164708454393be2a4428a8a9e8073013c01c85ef1bd60f1c5b4432b86563fa229ec4bd1bd114d62e085448a17339433d85fa884b10bc24880c6802300442124231802208c2201c01108050a4e0088292857f004415f401980220062013c011004d080e008820289e7004480a44dd8022142a0f7c01103dd133e008905883cb00440f241d18022074204dc0110135063e008818e830300440c0417d802205f20b2c01102c9058e0088162829f00440a74149802205220a1c011028505060088140826f004409b4131802204c2088c01102211336008868681a7004406940cf8022033a064c0110191031e00880c6804b004401244cb80a23a9a1d9c21f0b32144200fc01f07663dc2262c15718a912b60a88c4e894b1cd40a8815719c5127e1e982d4876308ac1d885b488fb129423e448f87a6084223ac35d07d511ce08c8bb688e313f424784fe88df17342cd446d87563dc2235ce3d07d5109629385cb205e12cc253859f0b12087c23b8e05018d107612a85a2846316e420e85270461079e11d81e68227044c212443f8bae10fa220c5d108810cd6174833488d30bb46584161800a058220cc5bb0831105613e8414889310a482241938452064a13cc5c104f1110e2588d3282fb2eec0be406781ae019a0f2c1e50c41109606c8e768847109c7f0440b800a380a0c9c2350325063e2df818e88070f6415f85b282ab055420144078b720132201c3c120460f143e9810712260ff629384a282ab041c1e283bf02aa1f5c12a854b123509ce12a82078b763d220aac155020e40d41038bfb11f209c60de88cc840f0f143ee415581c2041c1ef8fc701fe042629382551c3a156c1c080cd0521041e1e19013078a1f7c07c88fb17f64062082c2730b8606b2046c16d189500662de815480230044046801900220414805825304a204243968753036a1122082c0190022041c082416b8b163f02083c4bb097a041c0db87308213081c0db83d10e79041e0db83cd0e79041608380108033004400c8105084a1d5c083900b04a2110a083c4250eae12f41e6874a820b0044046c0f90119006600c801081d709f411c4019837e108c0838109020a10f40b5820708d612f480581891b82087478981a508d2101c138828108060ff420581fd042a15b42ed8537080600640758e8b0ab60e0416a832d20821dc2235c105087a081c08381091f0e06240c2821d034e138c0b3846987a21c32211c1bf020a108c120823b087a1c341048744884704240828251030a020c21e816b0846041c0d8878d079a1efa211c16b084603bc37844238322041c0848261050618a434d85a90992069c13d8423079a1b6a0d8c1b11e3d11460e0869082d7041c084816a887b094c33b44258022094c25d900a821716ec25d8eec8023042c0088ff5037e10f21b5c36b1a1505ae13e816a880f081c1e883cb0f4d0ee61e98e8a850b17040d64271884a081c1e887b6838b0f540e2426d87aa3bf20d8c6291b8a))))) (q (q (q (ReplayFast.packedGroup 6 0xafc201864789ca380224cc4d3093119166478f1089870944060807e8963130c25880c680db01b401245298a52373a0e1c1c30ad2004a2b5c27b0ad5034e2c583db06c23ecc2bb851f077a11842b680d31f460c64571464381120ef2055cc791a0a02ac6694495892a110a320c36103de15ec155837880db0404036462786aa0d3c1a98a4c8a230d9c28845ef8bde0f0c1e0862717f62a0c14c8a808c4f0efc1e185f3152a28dc0db82bd137517be077862707822fec45385ef14e60254190861d9b2e18142a085e90c3918fe1e083bf14e918f60db89b48c7308ec7c846278c4e03bc31c8bfb05320f0c1e088a9037e08540aa463987860efc31c808d08722a1c2ad89b88c7310e453b46278c4e2fec31bc3c1144101fe06f807b00fd18ce260853a8c5712ec6e846278c4e2fec14c892c8c4f0f0c1df8439146918961e088928be70efc2f9462387860f04541461d868a0ae41cc460b897610722fec16d030917ee1df83c1114517ce1e08a788bdf0d3c1a98a728bc3145444344c582da0f6413e84db082a15742b185e08613131469b424b8ba60db4103824b09760c242fd85ef1ba23e2421e45ef8bf617bc2f945fb841e081a2f7c213040d179e07982068ba70db42e982068aaf03e4103455383022c1a103c36d040e154c2ab8db70bf517760a784fa8aaf174425c835b1f5a40dc2209039007a387c15a455386da081c6db85530aae06f44b383cf0fd9155e50e83cf103d154e07d82068a9b04ec6ea4207840e28e41b681b7137a3d1c54b8419037a25f220cc5cb04a612ec1848d650a36155a0b2c4db08322c1c2a9854d02ca04dc7d5416182c206a2103c5dd040e17bc0de83c50fd9177610385fd0bde0db421985dc840f0db42fe860b040e16a630680fe840f18842e585a904a6081c2f3460d9b9e10f421b82530972374401d816d01b2020413d8ed102d62c6c284814f0886031a305c6210b96094c103808d0b52179a2fec5ef0c1617f41b68439078229ea305c1bd0782259a0b2c165206516a62d489be8bdf17bc1b6860b086628ea305c3c1143901fe03f80248bfb0f141e0883686db17f407e836d0bfa2a6407c83c510a1027e7cf809e8bfb0db451e81bf123e085454d45b1964a136c13e84870b7e2f642d8854d02c517ee51d85dd837a25fa2bac4630ae90db62ee80fd0bba17ec306860b0bfa09b4459836d0c37371430cc629076918362ee860b037e03ec1e882150fb1182e2ee80fb07a2207a2fdc5fb147606dc4df45fd81ea17722fdc2150bf623d40db88dc8bf706fc0da899c8bcf28fc0db89c08bbb179c2ee45f3937e06d448e45e781f217cc2f38241078622c412f8a8915663822141c629050517ce07785dc8bdf0f1440f45dd878617722f3c3c31471179619e8e508bc3058c7cc45dd87a2213204fc5c7013d16a62ad8a8a8ae3163c32940198b52132421f400b8032002a286c2a707010db654583211539036e1ae8070810309ec06c84bd049a05b45dd8ecd1cde119c040814f01b60db2073c0e709bf19f405d41f387d235fa0f6c16d04f603642c683dd15f2105426d84df0472377428681ed0ae105f674a81f3028d045e126817d022e12ac5db455b869e13421d8c1630ab5027e26d83b104fa377476d8b070b1a0924107809f1e6d15f62dd828e86a311842be401980320f141a8459d890213fa2c0c0d30b3515f616a8059158515ee2ac854f018d00661a880190f5e15ec3c283cb07a21e7c81b87b48af70f3c1a8444b847e032c07243c789a610621a8c35100321ebc00c835108961e7c1e383c90f690f1e1a880190d8a10cc1e3844b80320d44362857b06a200643c983510032112c3da857d06a2006436280f90ea216042a8876c82df05c40b78d0a889700641a883fd0d890d461a8859c871b17841c643e1853e152a1a8c44b06a20efc1f080f901de1d3c37085dd0f21178e1b383968b4310bc29d435187860d441fe80f90eb203bc2d086ee86a3112c07c80ef0eaa0f841a845df958615dc02c806b0136028a2a8c3590aa1159e2b384148b6f15542df8b168b67162c1b085271f623872031c4d700c516be13f8de48897112c00c86c50b3b0efc36083c10d7a0f0c36690370d91112e00c844b0b3a16bc1e383fd0f5d16be22583c101de1b7407c874d0b5e17743be45af869e1df22cec57d0f1600641e087b48afb00641e183cd0f090f1e00c857d0f3e0f1c3c2457d877e0f043c0444b889615f41e1859d01c203e42be87590b43097c3cc834f0bc516765fd80f901de179436a457d803203e45fd8751037a1c8a225c0f90032112c21987ae8af703bc373444b889610cc3aa444b8af6112c2e583bf0f4515ee08480ef0af6098437585ff0f2915ee12a80ef0af6097c2ff82730f3915ee10386f2841709541058290803300642bd83cb0af915ee2bd80190af915ee07e80190eaa1d3c00c857b00320f4481b87588af71d3400c83cf0af90eb618a80c686af4094167434d9ef60092145c51b029d03c601e8614803300642bd80f10ee603d42d040f18032175c078835b04220eb41eb828b097240dc7d6835708810a2e00c828b069a1dd407d83d10d710d3612f859d0bc60d343cc459d8b5e0d342ce45af8bba16761e8859c8517006414586d70dbe1b8c1a68d8f1b4a360c2f940f1803203c43af80f50efa1b742c0c34d0bb9) (ReplayFast.packedGroup 6 0x28aa036c00709a2020425e844d00260b041268171011e2c5c2d7827f0806135c2ae811d031a016403680d3069202ec24084f281a709fc0b8840301a604740478081097a3694275817d031236b4574832d201101b620283a28027001c02783df002604545dd8f7d089a176c1ec8415032e05b412684c500da0b4208ac013000e013c1ef84d1010203fa080c3db0ad501b63268f268027001c0098f7d07be01b410685da80db001c009804f07be040407f401387be113400985db0ae6001c02784d11b9e1484297811501fe0d6406c806d03860c047d74115858202ec22680130057078c5244013809e001c1ef8013005603fc0368405032d00ae16080bb089a0e8c009800703ea013c1ef80ff0b5e051c04885cf054a0e3c2d681970822047401540bb869e0d54507402b897a0c740e7817b07c6196c2fb802b09ea08243408d4f00de0cb447783a5017500ae6ce80031b3e31bc24684a100560452009c3df089a15cc1ef8007009e03fc009818a810f0584043889482c3025404b887c823705b41268ecd030e3c9c27b833d0236058213bc4fd09f611dc0b141c384ee070a036cf07097a0d647a18337068203041268de500da08a46e5417182e23d42202c3590542120418942a58c9a0a947838f4306b20cdc1a0c07d0145062e003804f07be030407f85af1c023e9472c84d70315004e326834101fe09342d7827f0aba158c7d28f271cba08bc08e80128603118422a83108317193413f83db049a3804269818a8583013c1ef82c1004e0c020cbc5ad032d009e1b0802701fd0c0602783df01fe001c1608361049a013c06c83db060205b45dd827b1cde053c0d581a71e4e0e4e0b1846308ca0e4a180c2c1089a02ae0038f7d06c2013c1ef893f0aee04042ed80ab03ea1184126856d1f5e10140e381e10702138408d8ed9060213f2055c93f08c20f7c1af86270b9e37dc19e80aa82030d8449f857708c2030412685af0c9a15747d28059031a04042ef811d0932031a013c0d907b612541b0893f06f60df4013857684b7098412d888e85830f1416042cb88ae0e62160c04f07be03fc26882c1000e013c0408671010214a42db82ca89a3013c7fb444d841a001a165c2cb0ab60d4e1e18800859706dc40142c18cfe0d4a0cbc443057d001e0278007032e0f1441183c3078220947db881883cb0f1440d4197878a013c1658007809e065c003834f078a2102003c04f07be03fc1e2800681a70d646d2400781b2065c027800703ca0ae412984bb0cee034c2d142b9878621520f2c00706c216cc226804f0b5e160c04884d1058224fc15c81e5068a192c2f586390782203a268c04f0b5e0244003858306c216cc22684d105820ae41a244d18c9617ac31c83c31025001e2268197009e3fb4003885709a219dc3ff4007809e065c1ed8fed01b2001c2d7827f1b5e16ec7de8fa5162e18cc6a481cd072a05ac16381008b67065c0278808889b065c1a9c04f1081065e0278197069e0d4c1e288330d0a0f0c42141e7836e26ba0cbc04f07be03fc1e28007009e19041e083bf032e094c0f384d10cd610643fe41e7889a0f6c06c884b0b6620f20cbc3db01b23fb47f883611ed612540f3819703dd19061e18843036e10643fd456787b2159a2f0c5e111750fbe1e183c510490b2e1df881c800f013c1ef800701fd021e0498998800f03641ed800706c2021c1a7862706aa125452d82c383ce3eca043c00706c20f6c06c8001009e0f7c1f782c30b9e24fc2bb85af1f4611842ed8df71f5e005400682cb010d0b0e027800706c20f6c06c85cf127e15dc2ac8df7002a0034161808787be0d7c043837e87df036425d82530cd60a3c2d185bb0cee034a165c379077a0fd419280aa858712540f3c5590c81001e33f8007069e0d5452d41e3945613444d04007809e199433f83a307c619a432d85f703ce094c25d80e10d0e3fdc6e78f0b0bda001c31084f50cea13347d08561059602442e78e0f0d020e941614007863a164c0bd83831a4e367434583ef03c6001a332c04f03ce19dc332468d878a0efc423467784a609ec306843d0c5619dc6f246759e1624fc1cc83671c1e14ec6f284371a991996027867f0cea1992345cdcf1f423c1c19980f1066d1a1e2d785bb0c66173a342c5cb0c411a0e05e81888bdf17bc4cd46819e7e062233fc1e70cfb172c147463384a60d9c2cf86331bd9173e1ed893f0b9e0e52226c5b9089919ee1e283c1107119de01d8e588ceb0f2c338c1b70ffd19b61e588548cd712ec81741e7809e3fb2095c12b03cd19a650883cb102d17be0da88f286d30a9c18742cb8b5e3e8c2b6410b843a3aba075c9d71062030c531406d80da01f4012407f8b1a05b4075404f8bde042c20f8369021617bc2aa83d904a20f7c1cc839700fe1a741b3800d05962fec06f862706be0ac410a820d0cd2161c7cd8da51a5a35e468a8c791abe000c1b882f5029a013a334c5bf02c613fa1b4c10b0bde15547a1807f8aaa0f64128839706d201fa152c3991c02348c561410b8bde042c15244c398de02cc66544af895e17b420e42a58bde0f6433485ab17f63c446e48645054a3a2c6d98e69058e130a334cbfb14ed19960db89b68bc31784457465d99ae02cc642439d9a1232120c5c18b0312047408d80c7020237941b3839c8ca7274c52385151465193613f84ab096e)) (q (ReplayFast.packedGroup 6 0x41c09fcfe30a8d041e079804701da0d441048b5f066a0c3c02581bf1429040631383e281db0f7420a404781de07d410680ed01e60f7c2ed80470202041c103856f1fda3ce41c0815707be0a9c1af86270749041e07980ed01160f7c2ed827b1bca030409f8041020e0d8415385ce827f02741ed827b01b2102c08f8175033e131c27d84f70a6a0d7a080c04704f603640eb81df03ba3ab40808ff71e7214cc29185530ad6031c1d583af06f608e41598173004a04fc164805c820303cc076808b07be176c0208435098e3fdc29182a7029e18ba023c20d0412011a060c0c10201011e02381071e72375c0abc37d075615aa023c0ed01e60f7c2ed80470692041c070815b031a077c0ab415b853e3e548128f08820f03b47f6404781da03cc1ef85db008e0384103856f020e077c1d2835902af0ec40df84b081c33ce42988100808f03b407983df0bb6011c18f81570ad9011e0768fdb1daa03cc1ef85db04f603841c18de51d52077c1cc8e0f05ae0d64023415783be0ec2076c1f5041a082433d849901da0efc1a784b681db03cc0b48499063e12e41278f65094215bc103827b0ada077c0ab8c6f1b46349c001819b02b60e2c0768d9b1b0e3b7474d415786b213d414a815703050c7e1038fd9073e06f44bc416982d2103c7fb419b849e162c13d80d903ae077c11c819b09390b2e0dd81bf12a505a6207827b1bca093c2c580f301b212847b28169097214840a7831f018e075c0ef823903360e8c27c845505950e8e1ac84f50ada353c0df83a28adb23341e281bd0f9d0e966968dab071236921b7cb5f1fc5064e13e85ad0aba064a0b4c3f707f205a219fc3791ef20ccc1b18130866b407c1b783a5066a0cfa2a9cf39013514fe1728d908877320c624838b18c9064e0c98eb6849309247ae415782ae10ea1d8c3b1190912fe1ac8301026212fc2ee453d9a4e0e2c6c3411d89b2047228bc0ad015e3052023c0031a2a34b428b804718f114d60f18dff02fb05f41ca453186c23dea297c4c904c90586102820d091a06dc0b0452d944e008451b4161891a092c0b0448d8a3e123429783c50fea10e41e1898e891b147c24683c50fe9123628f852d0a3e1232297c51f131914b607c898a8a3f083428f4529875a21ba28fc3c313920f041df89b1093226da279c3c5077e1ff2268c3c3077e26e2250c24f1e910eb625083ad09a203cc4c544d181e608344d044a181e612841d689d309420eb410a81b511c9131603b8075127112fe1ac859c896f0f1441f44b194760e8450a44a1875a0f14079820d01de208a24cc24f0a623d921d6c1b7075a126224dc3c50ffd12661e280ef0ffd12561e183c5101512360de892a875b06dc1068215037e234219bc5650abe04c419b40d381a605440ae8cb4866f0cec19b82ab075911fe013847e843f087c7434027891a009c20c448d85da0be417d8c5c890331c47f582e718c511fe8158c6e88e73ee41bd445388a6122a233c4c10a5a1072231c56f1f5e11842bb410d821a1a7a22fc51f04dd116e2cd84fb0a5a147c0a74405880a37da0e4c1c91b71086e2dd83c7162e023c22d85808407129c25981370af60c720d8c23b036107c619d8337055a0c5c0124169897e080a0a2c14503e1049e12a8eef024d043630f821b02d20432226c5a700490436129810c84cb09945e8444b88fe12dc27f4295852a0b32213c39507320d9c72f8f5883b307647c544199aea366c17a8c708823094c2608472852b0a54202436fa03e0e941b7440588ba1a740d444038b823c021fdc5550a69099630386a504c90fc61e385bb0aa612cc6f6410d830e04342d143b78b7e136c2d8853f1e6d0ec60ab8d5287273fec4f643419342292431d8a2a863b0d9c798430189b20c0208ec13f03510016002811c8633090411f87c6860311e427e426384c6112a027c5bb009d096e12f825a85a7094c31542d19e9e10620b2c5b902c9092e003824a80c716fc03142c18af20b4a072c25f01c909be12984bb0b4505860d98952828f0a9c020413b86324082093c12700760a42024c2f7009104760b6813a810735145918186800f001c0b0808305a20b0429e814701e6394402c811c849305740a88d62823b09240fd820504de05b41cc80331c1604720a3c26f02da092435083f108be054c10281fb1ece0e6c1cc8017023b07341db82388107051c05282c1023a1884055800901060cb47888fec85a3083c00342c1800e05842068fd6854b2a041e788568537399c788417d82fa0e62015c02b136a0254440428d8906031a0e5cdd908b63a62004c009017202c461e413b8276072c1468238808b0114021849b1709072e0e5813d0761025e04b8864850f109c7cb41e3858a11541cc41c386ce2afa0cbc3fb1bb506361a7835511fd062e63880af1a0105f61b3856c82e30f0c1e28854806300c41be41618426001a0a9c58f0962119a0a3c0f3000d04761438006822b0b141cc40d39836054c60840ab815630f40598c9a815702bc0568c20813331440a98c7080db0f0c1e089b2809f0f1c15f80c709ae0a6a015c097012622b2013c2ff05e63162009c09915c9001e015804f07be009c02783df01fe00ac1b08013000e093402780d907b601b40b68bbb04f639bc0a7811b07263772036c44d015600ae02783df01fe134422682c1000e0204036802b069e) (q (ReplayFast.packedGroup 6 0x4e6335801e826726b40108a5c81d3289c4f480e9145d04b62aa8396808f011c1a64127845e076208ac3830725044e2a7831c80730b7c01c40e784261fba00fc3c50226007c07c80e70fdd044e1e2801f041e039c00f80f903761f72087c3c51011039e109801e80d721241cf8850803f0f0403580e7003e2882084c42f0a6d007e1e0801e8203156408a401f81ce01ac49680e700d6007c025c20113cd007e00f80e700d6224c0258101040e0a6403580e7143504067a08a250176217a076c243021e074a073c3c101ce06f4035896a81cf06f4073806b07820f0c4b640e78782042410382990212081c035810104760104025812701ce03b2084c1bd00d603b4080823b013a08044a24101837a01ac02083c1127103b60de806b003e0f0443940e784160f7c2e5814108ee156410a8f1f0c5a0e6432b82c50d3a0d7c080802708fa23f206ec1b7136502ee12a840680d702ec035804b008209cc073804b017609cc06e806b040e03b42a882ef0226283a06ec0bb00d6012c020827301ba039e7fe83d904e6163406b8dc91e22381c20f8e671e0d037610386591b8a037403580bb009609cc0738201027d03b61398ffc81cf2f441e189ee81bb012c05d827300d6007c07640bb803e01ac05d80ed021203741e180e71459042600f806b0176042410382ef025a15441e18a16825b081c035801f0176042408983bf144d044e1a783c307c63ff41d08551142d042632c8dc501ba03b419083c3145903b61e1889a81bb0f0c52540bb809601ac21980dd01762922073c26b012a0d3c30e8e08817709ac21980ed0aa20a4450a8a2b017601bc04a8e090bfe039c30282e90bd20d12076c3bf146503760258433003e2264035c04b037a037403582730786261a06ec01f037a01ac43c80ed047604b40db81bf01da18e44c48937129204cc466406b809601ac0de8041021208f406e825f07860a0c02581bd00d6042406e8dc519d625d206ec01f078621ea035c1bd00d6007c06e8113025b18a46e28ceb12e5044e0768639037e23340fe894881db010449e406b837a01ac0aa40dd877e21d2051c3c91509023e6e286290c7101ae219804b803e3832023c0dd028d007e077801f1fe201ac1ee858d030603641e385bb0436023c58b81130b3212cc26b901b09b9007e079818300d603bc00f819f0b5d007e035827f07ba060c020819b008e0d241aa834f01da296c14f801f096a012c1898e690c1e0cfa025c647162d011e020819b04ae01ac13f858d0306036402580ed008e2b0c7de8fa51cd605e42b2855f0262072403581831f4a39ac19b804116ae0aac0c08f5109a605dc04780a309ea04e4460404781da2c5c70084ed09ca13a45618fbd1f4a39ac0f8833b046e015c5ab8d5b02ce011a076c18f0a560aac1c0404b8082066c03583dd030603b41a881691e6a2b0c0d184490a0a399c7348fcf025a395c0fe81c91cd617d402541c99e7a0dea0bccf73039a05e20d1c37d07020d94156856a833701ac0c184b90435051e1de8317069901ae07980ef03363fc40c18147040e0a64035419f833e0d841ed83950b9e0164051829f06b23afa0cfc36104f6067c6f2406b87b63a2c1b0839501b2162c2f881a31f4607242e7805900d611320d1c3db1d160d84231837c833703cc0c18147040e0d840cd8fa3033f3dc42e7419b8306051c10383db1d160d841ca819b01b2118c0198f6b06f217c42e783f5064a0dfa0cdc5e701b20f6c1b082c309520c5434b414781de051a0b8c15b1401051e1e281470fe603cc02087e30fce056c3f781710fc9051e1e280f3028e06f41e08818828f0f140a381830fde40dc1e187f0828f03cc0a383c5037a208a0c9c82302b620420a3c3c3030640dc1e28146831b34ac6d183871b19060e07783c5077e060c079881c83070efc0de87ea82eb0d3c422417183fe03020b0c82716ea20320adcb751b7e18e20abc54910210106106815b02ae010428f83c3036606dc4aa415b82ae03e40b841578082147c0d981570082147c0db895282af0a740e78041075a056c0ab886d1131056e0ad815782c20a040ab8fec82c305d40b081cf008214a20bac1cf00820eb40b083c502e905860c1815b839e01040b083830a3e056c0db8fd882b7010428f81b3077e010428f826702b5060e07c90351fed05d607c87c482d316fc77d415b8bfe25ba0abc0f91ff905561e183bf12f501061068040828f06f441240418412010209fc3c3148d047e2ff8842818306fc0de87ca80830814020885b02aa0304083c1bf02a903867a08a48818306ec4a9409d8196039204dc39b1d8a116418840478006333c466404180822be4023404181de011c6d7804715860824079804701da07d413d869500823ce404d809d018203841b0808b028e173a060c3dd1cae0d44025860f1aa239d4286404b840e0da40258d4f074212c40de895e80970da41ef818d00960e8419a8feb055a0d7a04ec1df1de10106104804701da07d42c68107018215742b1811f00820b0409f4041808e163408380c101e603b42ae8563023e027410481f5008237dc165804b066a158c79a8547032610d47f1404181da158c79a82a3011601041548192823f09ec06c81db03aa047c0d14107808e3cd404e820901da07d472b8def020e354427a8f0906de151a083c04701da07d472b8def0412) (ReplayFast.packedGroup 6 0x141e688a481c7001c071808d01ba06f4087c0051301038e002804b079a29f206ec0050096001c01080dd13d60f3450f80ef112e032c08785130a2a28c41f0837d14260eac0b48a450a9228a404a82bb071a038a087c00501ba27ac010810f12a203bc44b8a29012a038c076c6010c3e03b410a88f6821f0014010800701de225c1db8a4501ba11444f540dd84020082025c00501ba047c025810f1412114445b410f800a06fc0fe89228097047c06e804b023204cc077821510b60014228810e827302740874133800e0b44025411f81de001408c89eb112e3d0406e41198402012a06ec0050096001c06e8119154622dc002823b1dd602745044119800e00140b282d1130903760028a4302ca2912025c0ef01ba041c002804b00db3c84010404b800a16941c1804b00da046411d8fd50d4d046600289eb08a2225a083c005153d012e12880d7000e09d40b6857102d6182c25d843d0096049c08c814e81bb03bc002810701ba261452240dd800a037454f8005000e008408f812b837a21da08fc0050b762c1c2a081e9021f06f44a340dd800a03747404107800a2a84002857d153d037612a83f1000d02ee0028f468073053401c400781f6001a04fc2151c85001e00280070176027c0df821511bd02ee0db8006813f03ec0028e4b000f03ec003408183662532003c0f9000d01b60028a06800f001c002899f1ec200145fd8041879a287a010c0051481001e07d80050042001c4e289c3087224d2010c1b7000f03e4003401f8a922232003c00501f6290c4cf8007051e3d82003cf85000b00840028007008209340b6801f01b209ec7378bbb0102053c0d58f2709763fc200fc007040a0372003c3c5000e001424a8005000e007c01082d1101101ae0df8908800f0f1404f8179074202ec0368107000e0f0c00283e1105d001e00f8007000a0f0c035410780da00147f840bb830601b60bb806d000a00841ef801f0b5219ea04fc0bb020e0f1404f811f078603cc087411f813e05e400283c3104a056c409409f800a027c1e18858821f00143e3826b023d041e1e280bb0402001415c40bb82ee02ec08383c5003e05e4002802105a2064a05dc3c50176001404f817902561964330810f1b8a1a6c2f588150c722f440b080f30f9104ae002809f02ea0f8a087c10f003e0014010809f037e1f84208867308be053a087c01f000a027c2068826817700147f680bb003e0014342868c81bb001470640bb9fee0016010801f000a02ec04680ef1fba007c07780dd078217ec7be888481bb03740bc8021003e03bc0ad810f05a22232087c1cf020f007c010843d04de0b4c01d81fd1da103760d180ef01f2189205dc00501de027c1e081a311550016010801f011a05e400f83c1077e0f0c05d8f41000a27f450180f913ce0ff47be81711399001600280bb003e00847a98106800b008400f80f904a2035c0c08a1b01be119c03d800481770f0400f825102f2008404f86230be603e406f8467144a01ec05d8a0517a237145408629041a18e44ed40bb803e094406b800582da09d42b8814f02da09d42b88ddd027a00140b1818680db0084168801e809712ec137816d0ce63e2a010c179004203cc06e80bb009600841d6810f02b601b41e2812a80db01b409c819a825701b41a9410f809601b41e287f681bb012c036819e8177012c279806d8176012c03681b70ab60792036c1b7009601b205dc0f3004101b601080f3013e0f14413404b81de0086010804b00da0f0c441406d803e008402588810d0a0f0443f404b8042012c2ad806d042622b2036c55b036e2252025c021013e012c0db82131139012e010809f11790086025810f00420f0c1e288008043007c125804b021e02ec79583c11b8a1964177806d00420f0c06e8a8d07c204ca06ec3c5107501b61e1809f078a2162025c10f0096068c036404b82f2007c07c8bfb01ba0f040958f41036e012a095c3c1013e06dc512410f8176043c09581390935067e04f83c5100504ae00f80bb081a19ac79586070d4a06dc04f8340821f02ec1fe810f003e03e4125812b1e8226840cdc993037e07f433c412b813e272a087c0bb07fa068c07c80dd836e18da05dc0bb1fda02ec268809f01f20efc0db852c81770f7c05d903501fe068c05dcff7003e10e431f409f813e02ec020824d000e03740f683ac8177027c05d83ad1b5e03bc24a40bb813e007c05d83b7021e02ec00f82510336037a05dc09f091a007c2be81b703a5027e06e81c90b7e125c57c8b17042a027c1e185410176007c0e4867d078a204c3ef812b1001027e0e4801f0176027c33e83ee81bb067c05dc3c3003e07240ea80bb035a2fec1db83c101b9075600f8bfb039219f453b41ad835a072405d81d3813e060400f41ad835a027c7fe41cd879628ca0e4c01f0afa060a0d6c57d003d068e5fd801e833f027c70641838786060a0cdc16d04fa136c1dd418f837e1f720c1c01f078a21541e08bfb14fd06064968bfb07dd05e6125801e813f03e404f8177881a007a04fc0f302ee027c00f41778b8e007c7f8800706da02941ce800907420d6480841579ed233ac4f84155812a137c7b4413f827e213a089cd0319c20e2c67b40639ac2356417b8c52804b3be4012404f80c606b4113821d0226080c7e4804e828f0eac1d94115822a292209fc15710ad)))) (q (q (ReplayFast.packedGroup 6 0x31141798c3e81e3345c62182f71a2103ae1678015002e0daa04fc0731216239c22888608037164c0808127094e12e4259811f01ee172c04f8db7099204d42de8e23003603c407e82151181006e0d583eb07ae006c04f8ee91e0a07e42c4808b021a081c0a1821500e604e40758265020d04e660680b9194104d609384b3023e03dc2e5809f06220c4c7448293001a146c2358ff2824f047c07b85cb09fd047e6db848709c611bc5ad80f11181041e4308891037221c207bc4e71e2a164c100802906b636dc1ae80f7021a172c7d381070a4a0abc5ad80f1162a13ac19a869d0cc600347818167118104360e88f24820f139c2c9846f0203080401440f18a4a0a2a077ca5101de0f3c06e40ef81f6019a076c0fb01b9033e06e81c5079e06dc4d1404f879e294a025c0dd019e012c1368995037a36dc497404b81ea006c1a480cf04f2013c11881b711220f2c02540dd81ba205c07e812681bb06fc3e88215105901ce03989e501fa0582039c0ed1112037403989fa81db03d40b040e98a4a11ba06ec161036e09b44c8407393e605841308e091b8a18a40de89431b6e0ed44fc406d8c2a10d42668377062a0aca012c02503f60f440144025817600941098118807717441a1400581ba00ec002851500da19b2002c00500e603743298a93150a186c67540dd81fa0012039c0f50bc100ee4f083c913b900a6083802900e603742068107005201cc05d80dd0976094c01d816d1f1609ba06ec07b01ba04e407c80df879e039a06ec1bb026a03c40bd80f9079e040204ec0f9008101ce083903502f2041c0148073206a03fa039d03500f640d4306803a8053041c0148141023e01cc306810f037a40d408f802080e703bc81a811f097201cc2be80dd017602740af80ed0256037c074813d03820914086863a80e740d4039411f823e40d434280728283041c01490350359047e25c85cb090e3eb47da851b029100a605d811f01f200a208fc11f041e03fa08fc21501e6047c0e7806d02320f3c0b5411f81e602ec0a0806d079e047a0adc3590331041e0ad8215020d056e0998107042606fc0ad407f8896053c13b407b80fe01ea0d6c0bb008203fa0d5c1ab036206b40d98c6483a7074c492414b8492322c184814b0959074e48d851511d5051613a814482f705ec0de807a83a305ec03c80751051072623d828c81bb0374074826901bd0376130825d01b901e603b807901cd05d61b88174813f0f4c04f41b383620b8c63d41b1835606b417c82e118cd06b617e82fb0a7d06ae2408feb05fe0ba46c441a397fa07820cfc3d1020105be119816e833709843534193807a3a0a08ac393022a28fa0c1cfe90d05039e3f780e70fce06fc10a87ca830315bc76b405780ae02820bcc0bb008105de215843109fd05d61798de70c610016002854282e3001431a416b800a29f20b4c005074d059600283a882c300144fb415f800a27aa0adc005148505360028a12828300144ec413d800a274209cc00512d104d600288ca82670014491412b800a2082093c0051055047e0028806823300144294101800a1f6a078c005122103b60028a2881d300144cf40e3800a29aa06fc0051489037600289c681af0014527409f8b9a0faa047c58f0b22031a046c4b91f6a3a6c0788ed28083001407780fb00da00940038557011a25444e888970082372420f8513148a0804514832101da27aa020c0fb011a01040028a31000a0f24521408d800a03bc07d806d004a08040958005037a24ec4b88947011e33aa020c029086601b2014c0fb00da0094003855700520a640028041011a00141e681bd12d102360028f4a805300a407d8025000a010400281bd13060f244bb40298416023407d806d004a128c2c2821506be01fc014408d800e155c0368101028101b607d806c80ff0014752402788fe009c03f841905e235ea03fc2fd201d01b6012800500d901ee0028ec880e700147554067800a29a2012c0f9004901760028920807700147214029800a284c02e88f6804b009407d80290076023410a800500ce06fc49183cd1221019e00280418082290a02ec06108fd00ee002802501f6027a014c439004b03ec00280070aae0374077803b00ba176c0468021004a37242a181bf1b62346c6988c8d015e02cc0148d0d19be394402c80571b3201cc6b3402584a214e42d580df1e22191403d8e67086a3d0c7b7802480bb03740778251000e155c06b807f07b2159c26d84151fa23b6a01dc00501ba0af4003855701de05b4128802100ce182c25d843d05a63e2c01d843700f6038c22f8f110c8a053c24483bb09f2089c758815f004a0e6402e8541012222d46cb8aa081c70014077853b0a12009409a89df116a06c4550406781ba001c2ab83d900ce12bc071841d09820afc70b85e303a1038e06b825100fe0a3c2cb80e280cf001c2ab83d904fa162c077816d04a20d8406f80670775038e284853b0822049a06ec021013b00147254007800a001c07d8f4680972844513809501d1001e07d8005000e03e44e88005000e012c0df821511d1012e00289df000f03e4002811f01c603740258007013a03bc046812b000a001c02580dd01c6047c04e808d0265027604e813901de046209cc0050267091c09c409d800a03bc1db809d1172056c445409d800a091c04e83cd13fd047e10080e28233) (q (ReplayFast.packedGroup 6 0x3ec73580172086008404180fb1cd600a4728805900e6005c02780a509c640e403f8fff0a3a11aa027c4bd009e13ec2158452802f020c01480211ca2005c02c80a5023203ec735816d00e613a40bf827d0122161c10b8db7177635441cc8207022a017408d87c107a221a208dcd970fc20f444944115840e06fc0308115087631dc0968c6a81c709b41e9848f084e2c8203acc85191204d4636404980ea01244cb81bf11ad020e0b980b1015e008408c80fb0052021c041800d067a4094079811d06b612f40a98ac711a6038c166839b07a606a40d28b21043a13a40c38027017a0ca40b840e386b62b1c631811718b2046c0714083810e02c4057840501062b1c4698ac900e6318c08b8c59007a038c21582b302370ca40b88093840e0e1c623408386b60114045816d01063d9c10e811b18b6319409183e9012631ea08dc35b0236045c09a8c5d07d2024a08dc35b18ae0fa40a18c67012713ac278811b1f39021e04981bf010d05ce01080fb02e602e40ba835b067a05ec0c1801b026e041c676861319e5060e6788147024e341c3098cf882f70c1c34983f71bee05e4683813919f105e609b810719f505d667f801b026e041c6778cf71a0200f476c8ec3091e40c20b9c02101f600a40b98c30810705b41968083067a08747b34173955a2aac0b98c2f025a03a40808c2d185630cc01e8ed906523ffc0b8903082e701bc1a483e906b60cf40ba8c2b022e050c616861302e505d618380cd186613dc09a86631859046607e802182ea0084107811882eb084c08c4007800e155a0b9cc33183631c41ad85e4825731a40868c74821f043c09588f91b6e09c2095c10f037e06ec6db8952823300a40d6410f83a606fc32940f382e605b404240758bde06dc0df88da805303d4014405d91da1524493402980ba01d40fe80bb013a00a41e8811880eb008402ec0bb013a03cc10a8201005201740df83d1025501760088074804301740df81bb00420094087417187a6381a0b7d03b084105ae1ae803a82d3235c1a588d882cb102c30141618a2637240e9415f835223020abc3d3009636ca0a6c2d702c9052616b83ec80370bd400d414785ee006a0a1c2f300350186030801a82830bc400d413d85f6006a09cc2eb003504de174801a826b0b9c00d413385ca006a096c2e10035049e16f801a82470b7400d411785b6006a086c2d90035041e17f801a820b0bf400d410185f2006a07cc32102ad03c611a816e81df336c0c140ed811e1372075c3d1079a1fe2025c3d307720d846e4846106f637dc006806c808301041428229043a100c1fd85c1041a04142aa804b09d6139c10a85891f162302074c2ed003501062db810501fe0834082804081c7006c66d803d065a0ad421581b0812f174c1038ef706d9024e049809710b9024e049809511b1016e232805b093d03760588c2481b3310405b8c0c81af06f449840d3819e23140de88f0819f06ec0df894c804f009c189801a81870aec00d409f896a04c40478fc4811b12240394079838604c201fc03f031101d60cf813280e70c440d5801a80cf0c3419c801a809b0cd400d4049852e006e00d804d0092019c50b406b86b612e422d406387a60d841a18b311e2101260248062809f12f41ad9038809b03f402480dd07a20f3c071903501ad012607d804d0037006c04f80750092033a025c5c107aa40ec096404980ea09b400dc07501da012c027801b00ea013c2478048809f0234035804f037a256c03c887080d7019c02781bd12c1013e02580670186034c450809f01ba01ac4ea8075050207dc0398f41040e0f4c108804e81a7019c06180d900d627540db81bf135a242413d8116818701d41e880ec80d701d407d80dd07a2019c035808d114101ae033807501f603740db89ad018601cc7a9806a8187019c03a828104c618e41e582070c52113c530409f81f601d2046c0f500eb0a0405d804100c6038c033c0110095018e1e880dc809b03e40a6404b809a28540318a6f00ce012c44f807512be36dc5368a5b00f3186c1904075809a06f450a406381de0714033404d81fa019a025c0f500cd01265378a67000e037400883d114e1006e1e78a548023164c2e582010052040410a801108ee15fc73d846f0b3e13c409b814707d5004610a808d0202164c10080291b6e3ba407d808b00220e0c14c80e9003603c419a869d009201d402580e700f206ec3e9404b81861312024c049009632fc17a8c1a809705d417f8c128093306466a8cbd0092018a00dc593040200a4080808d00220a64074801b070636dc07d808b0b96043466b81690caa19bc0258c9f194a328c20b8122809733640b486550cde05d41f6815d182500462c98201005202346db80fb01160854109810101ea081c0268073021a00440748107019632ac6538ca902e23272008c2010b2600a47748213040e03d408085cb01f601340258215013e02346db810d011600442e483630aea034a026c5cb0b2608040148213042a02346db80fb0116010c08080f501d6149c0268fa7070208741108e3f001a3f347b388c081d7162c0748027066a0f94166840107fe03aa074c2af1fd203a208fceb7118102360808593040200a42e5903706b6023459041018b260804014801b087d03de60f8389181d01d603c883500ea2592078c0f101ee0bfc17a8d1281ef) (ReplayFast.packedGroup 6 0x6403d88c112aa253c07d85d101ce008e1e7806b01a5006603d8019037603ec1e580e6803301ec07d83cb0f9d005e14d8dc88017063429e8389070a3492004c01900aa002c010835d0032008c014826d002e0024728805900e611e401a40098042002c1ae8008802f0084005835d00120084005835d06860c0400c802301f600a403285e51f9a32bc04280f3002d0066010800b06ba0024005802101f600a4011807f0bc9005e005830b053e391403980210052085c6e08f8900c1002600b837f00de002405880210052002c02585d7090a036c058818b06fe2bb40018159002e01cc013839b019a01740a48e3b0cbd002601f801706fe008400580fb11a6121423c801900ee002427481a900a900fe024801706fe30cc039839b00ba1114010800b01f6009c00c8051007e085c02f85c50ba2013c27c8c3508263d5433380a7099604bc61d81910395013e272804f186e06a40ca80eb11c5017e27e84ff207605dc72282930a460df201fc027007e01fc2eb80db087e136419e84711c8a0b540f78dc88093019c01080fb0092005c00c88d300160084617837f08f201dc2528f8900be30e203bc39b1a323b146169025067a0e1c6db80e306d9019e00b8c2f06fe019c02484850b0e234c27d80e9019a30aa024c04911c1019e00b8aab00ee2384619839b1bea0564033819d03420594613407789d2002202ecc290162314200cc0dd188d005e010837f015e02e40ba801702320174136802901f60cf403b809b04b206a467484c902a2020c00c88650c9221aa02ec11906fe02bc05c817500aa00fe2eb8485087e01cc013847108ba05dc06385951611005e004837f015e02e40ba807f038a2c6419785d907ce013c07d8055007e00f41fa8329054203cc00b80731a0213e40ae845d09aa053c07685070a1e1444681805d040d005e01f82a109d211e476181a91dc2026c0768f43002d00fe1858027073600fa027c331009d01fe2eb854b0662036a03bc08b02da0dd2030c05508f209b401a903b097e10840c0403587ce05f41038035037e27b4070889880bf02e408c80550352138c61a841b11a6002c10b8c23039e0dcc0a686510c9e37ac3448e2f08d2146461583f30a02140c761842b16fe044467e40558cf206fc0da89a08097012c0df8a2b13da055444c404b91da24640aa8866807f13a40d440238042046407d800b06ba008c02a8441009600fc02f87cf07a223ea02fc1bd01820f444674055837606fc011802900420464005835d038a012c01f885b12ae25044a9848f087e14bc103403f897a00fc738404b805202941bf40238052008408c80fb00160d740258023037e06d4029c997079e1fda011c087014a020c0db816911ae008c3e6404b8052008408c80fb00160d74136804b037e096c00c87c110ca218c1a5807710ce175c6694019837e06f400c87e10faa039c1908db71b8a18643ef4019837e0f3c486891701f2181c48986a50031012e0108029023203ec025885b0f8636dc1e8889a8097008408c80fb0016012c406881b10323da404a86050bd20d1c264843f1045012e0108119079e034c6db803787a2288a00bc113040d002e0058037002e0464010802906fe012c261805300aa017c631811718b210ac245845518ee0e1410383d31a1e3f347ff405f9dbe0dfa02ac0b3003604dc65d8ec31981014e00b80370042002c02584c306fe175c02980b3026e33041a1854480a7002c01085d7002e00dc02584c30232014c63183430125014e23b8e0f06fd012e1bf80b9016e306409680e9182a304c76185450bae0d0a005c037002e0084025837f00e6348c27e85d7001600bc05c8c190202306a017cccb182e041c666400b823202dc0598c51013231cc0818217188e03640e78051017e00bc67286170bf2017c005404b806e01261cd8072806f00a4010811901f6005c01b804b06b6018427584f109ea01fc04880ad0092014c0528f9301be319462d8c5318fe31f402a83230a16033c0858ddc81bf318408b8c6c80930e6c18281a9186e30ac61481950091024603f811d07360c140d48087181501fe05980af00fe006c0778305192101fe0598c97197a0c1406f4061806e0244059812300fe0182091c01b020e32fa048c03701220fa408dcc8902863182077c0b3003604dc65c40df824e330a048c3e90cb901fe05981471979018666a80b318f500de1ad807f00c20d6c0218037031203bc27384f11c7e12ac007800d1f9a0c6c64b83e506ee372410382cf0122021c0bc8c25070e30b2048c5fd043a37ca030c35b1a89012e03080170096014e02980af192e014c09b80b3192501a61ad802080a7325c08e80ad185a045c615404b80c2005c010811901f600a41cd804b1182021c1ad8db706f60d8481888e101bd012e1cd8043052a06a4029804a80c3008400b8043005201841cd8d2300b2029416780a11bf60f4c1b08069077a08b40d34061802e008408c80fb00520d6c052826d0122037c0df80610236047403b8ff91126279c510837b041a0d844e78451040d04766098c15022e306208dc0fb06b6209408ac3cd1031037e06f87d3079a1f7a06fc3cf07a22452048cdb700ff01fc04181bd01820f3c46240838f9e0f3c478407f8376037c0674017804203ec01480830bca020c0148fcd002d013e2778026802f00841ad80830042))) (q (ReplayFast.packedGroup 6 0x28e03583cb1081027612f83b50c52371470480a2812722ec1e887c480eb01d4021408f81ee3062044c3630a0a0df2043ce2309f901e6144806d1932003c0068df701120fdc15783771b9101460288da7020e31da028c101027a321a020c0411b4a32140998d928083010409e81371b1d0106636812d18f100d601a84ef009100d602c8041006a009a020c059002e40c201ac0350082184a01ac05d051200041b0806d00720ef402882b3001a00d202ecd4b055e0ac41fb861100e5013602e804d00ba01e462d810d18c901ee08c820680f3017409981411ad50186030845700f208242454079890610b4214806108ae000c7f18fe7004a13a4211811e80c30184033809280c307d4036839908aa05f202ac1c90011010e7888dc906c2021c0128067007601b474584611f5e07d47334035818a00e40078642806325cc0de8a2a802f0154018809d00da009c0398431058e023c00b82a30262102403c4017806202740138431011e01cc030803b00520464035806d002e08240fa839b00f6022c79684c716be010c1498491092600d46e48fe7056e3f340d788c080f701b40b1824d06ce02a40e383971f5e37240d14017804e10c40188061013a00ec014806b00da01ec0b18367072e005c72282b7013f3f341bf407b804e10c401d8f2d0212372415b8fcd01160dfa030c06d00560182018c029023201b40018055004e00c403d80751fd100c601c8073004e00ec036809f01020d846e48025006600c42308523084a0dda04fc027007201cc0368ebb017a3fa400684bd064e027c23281671f9a1014460405589de009200ac055002a32040a08d7c815301b47f740a7842a002204ec1e31eed026e04d8cd1016631d204dc0b9016e3072010c5c30041026681e8020812705bc010409182d60082043c4210041016e02d80208107055c010403b80760082040c3b9004101fe23a802080f708440104077838a008203ac447004101c6590802080df36dc010406d87a60082033c5c5004101961ea802080c71764010406187d6008202cc3e90041014e1f38020803700841f4801a809f2a942a48a0a809301240104041801a3a0a01bc03f00e100b63ee83cb123500ae2eb8020802b010402a4003804200541f48002802b00dc010804f01ea000c00a820103ea07f40298059003601242ea832b005a198c6fb847d0b363f342b481d31baa00ac68640599bfe0e64030842b1aa1014e0f58f44809f00340358003002a08040fa81fd005a014c092835b09e20cf40c4859b00c2013c34e814b02c1014e006802d0037014c00d81f3028e36b200dc10700363602029c11b1909013e0338db0805b17541958fff0b36012434e847d03a636c464681071b69000e001802586860082001c201004a0e642b48073006e000c02e842b005900de00a8dc880070804012839900e600540fa81fd03d6354405a842b000600dc69a804d827a04b40748c56806f074c2e88020804b00840128037004e03d41dc85c5009a0fdc15a8fcd007a0dfa026c3b90d3a383c6fb800d056a3aec1fc84f9028a138201bc06b004a07f40fd8f07040213a4309845709163b0c27780590a9a0ccc19e8287118100962b48391071e383c6fb80250072009c000806b06fe0fd419e4025871e013c2b48df71c1e1a7401b837f00d603fc0129024806f0804274801503520df401b800d1ffe03f424188c10846043c02a88d3008304f40748c5e806f0804016c1fd0915005600a800100420f4c1f48037077207d46d985610ad237dc00680410ba200b2020c02700da00e601c80411792041c5634041827a0404567403980722b2a01bc0150042174410081f50a710056010820107a600547458db30ad237dc006836107a63a2c0fa847300c6031200ac20103ea07f42f68f0b1cf600541cc84cd0099005629c8f0b0bda0f4c34e8015072e087c1b385a11bd900566fb80150b160f4c06482230be22c8418d40118022004e13680208023008407d8119007e0d24009820700820254061805300220d143258609079e38843fb401180a60464010835b10322884008803680a704640098207007e01040618095069237e46754041823200841ad805303ce00841ad811900a606dc1e787fa80270464010835b0082004c31e805394320f3c40d4013804201041ad801300a606dc4d84053802601041e786708027008408c835b00ea014c08c802106b6004c5118db700dd004e08c802107aa17141a480a9002613242b185b5043a01941e7882480eb008408c835b022a0084020811906b60f3c5104065878e032202fc0651afe017c642406f81ae0202035c0fb0176027202ac0551aed0186032806080cf323400d8d8480cb037c09b801b1ae1018664281f300bf049c6c9405d80ba35cc62c81371ad1017602e801b024e361a02ecc63022e31ba02acc7500363682028c3f700a200546fb4039978a04145ee400380aa000c6948c751b16357401c8d7680ab01546b7813318bd01560a0812a80a30fe4155831a809f173c7d1404b9b8e38c2024c07307d201d40248137027236b2024cc6d1b2a041c6c9403f86ba008201ac3771fc90066011801900f600d40dd80fb07a21f3a01ac023001208044a94023837a06fc00482011199006600c81bd037e233c00888cc8033006403d88c1006a06ec47988fb01f6174401187ce806b) (q (ReplayFast.packedGroup 5 0x278200bc19b07a204fa00ac04f141a07a44f14013863222f400f819a801f06fc00783d11249003e035818e801b000c03d400b89920342003c001007e0232000c0010006002c27880970002002c03480131d06003c014800d0142351427883070312000c8188007023200642438dbd002a030c01840158a2e324a009c0030002002c81884f500bd002e001800100d20124144801a800300040158003001640c4020400b800200ac001808700e50006001800b206200040434011a0ce2d7a000c0030002046400590310022014c10380150072009c0098431064e12a426780b70172023a00ac0030002046400590310022014c01c8027040e00bc00984c308620c9c25484cf00a20e240598c46802300d4009400b8082000c08c82070002019c0088073009a00a41bf80b71f9a002c7ff4011802200546608137182d005609e812d182900466658cc302663062000c0010006004402680cd012e009403b803d00e63ffc00b800b801602240944001800600440268025007a01cc7ff8029000e005403184e90002007403e84430066029402b80f307760354115805307ea0d8c02a4033802200ca00ec003002201cc012801509d20004031804d019a00f47ff842b000e40947b18085003a04ec01b80c706c6014c023403788b211ec0af403391a602e4058812d18590096026819300e5005e015801580820046001800706ae000c0038011067a0b3a008c4bd0006388c81884f8800701b401b800300960054008806900e2018c02180bd002e00f47ff80490242002200bc025002a00dc00880690096010c05e80170311009601b801100d200a400b804b002a01ac021802500ee39fc04f800300da0ad40cb8396804b00f48128fff056a3b3c024401180d60042009c4f91a460dfa008c037002a0044009805900b9004e01b8001002a011403c80988023012c01d80131b7a0042009c361002a00dc1be806d06c203c40128d45086a1a4c0c28223044a020a008c03b02320094014808b1b9200cc009801110dd00ce00a803706c2012c001806d010200cc062800f1f5e0ffc230845506360ddc57b8af3026a2bea01dc037002a0abc1fb82b1001a37dc01b80151a96012200ac0370076006c00a403b802a00dc27a805f002a01ac0348dff067a0c1427a80aa802b3c4402580370076009c08c80610a72001400a404b806e000c10980a6806f00fc00b8093006e00fc08c80750122012a049c119007e01d4048802b0097012c51983c9148d012e01f8075005200ec035809304be027402583b50c5237147048a848097212454380950095027601f806b007600a403a8093013a028c04a804b10a9) (ReplayFast.packedGroup 3 0xc000820102320022001c21500030004001806500ce01fa001c003023201ac411800507a2291a002c001023201ac411803f00420f3c510846d0399000e08c800300de008c000803f00060084003805b0912009c03780110605000e014800d00d606fc001886703fa004a001c1bf000a07f4001806b005900160068003023201ac0048209001e00640008489007e009c1048539000a026c722800b09f1003e08c800d001208240358015048203941e880cb1029000e0148001001a01ac001800f02b607f41048013054a005c00cc219047e08ec3488804802f005c0278a0b03d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22031 : (runProg 6 (evenMask 217) (s22031,get4 s22031 0) p22031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h60 h64 h76 h80 h92 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5113,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z5677 u60 60),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩,⟨⟨Z292,(R Z5232 u60 60),Z292,Z292⟩,⟨Z1606,(R Z5815 u60 60),Z1606,Z1606⟩,⟨(R u120 Z2666 120),(R (R Z6866 u68 68) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5375,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1845,Z6088,Z1845,Z1845⟩,⟨Z2893,Z7146,Z2893,Z2893⟩,Z4276⟩,⟨⟨(R u24 Z1111 24),(R Z5500 u60 60),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z6420,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3089,(R Z7758 u64 64),Z3089,Z3089⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5143,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1486 93),(R Z5722 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),(R (R Z6730 u64 64) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5275,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1750,(R Z5867 u60 60),Z1750,Z1750⟩,⟨(R Z2757 u56 56),(R Z6909 u74 74),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3883⟩,⟨⟨Z931,(R Z5409 u60 60),Z931,Z931⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨Z2979,(R (R Z7313 u75 75) u108 108),Z2979,Z2979⟩,Z4350⟩,⟨⟨Z1192,(R Z5539 u60 60),Z1192,Z1192⟩,⟨Z2247,Z6548,Z2247,Z2247⟩,⟨(R Z3208 u110 110),(R Z7800 u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩,(R Z4662 u60 60)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z5169 u60 60) u103 103),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u29 Z1504 29),(R Z5744 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),(R (R Z6756 u68 68) u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3645⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5316,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1788,(R Z5992 u68 68),Z1788,Z1788⟩,⟨Z2778,Z7001,Z2778,Z2778⟩,Z4163⟩,⟨⟨Z984,Z5443,Z984,Z984⟩,⟨Z1987,(R (R Z6232 u64 64) u74 74),Z1987,Z1987⟩,⟨Z2999,(R Z7539 u108 108),Z2999,Z2999⟩,Z4442⟩,⟨⟨(R u29 Z1255 29),Z5576,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6596,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3296,Z5057⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5198,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1557 29),Z5772,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2615 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3764⟩,⟨⟨Z724,(R Z5337 u60 60),Z724,Z724⟩,⟨Z1823,(R (R Z6028 u64 64) u68 68),Z1823,Z1823⟩,⟨(R Z2839 u103 103),(R Z7060 u75 75),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4227⟩,⟨⟨Z1019,Z5471,Z1019,Z1019⟩,⟨(R u109 Z2110 109),Z6368,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,(R Z7612 u108 108),Z3041,Z3041⟩,(R Z4558 u103 103)⟩,⟨⟨(R Z1358 u74 74),(R Z5650 u60 60),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u46 Z2446 46),(R Z6634 u108 108),(R u46 Z2446 46),(R u46 Z2446 46)⟩,Z3320,Z5087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5124 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5700,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u113 Z2518 113),(R Z6712 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3467⟩,⟨⟨(R Z296 u72 72),Z5248,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2673 120),(R (R Z6873 u64 64) u68 68),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5380,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1865 u108 108),Z6114,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4294⟩,⟨⟨(R Z1144 u88 88),(R Z5507 u60 60),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2199,Z6430,Z2199,Z2199⟩,⟨(R Z3099 u108 108),Z7770,(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R Z4611 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5148,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1490 93),(R Z5727 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2550 113),(R Z6735 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩,⟨⟨(R Z352 u103 103),Z5283,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1754,(R Z5956 u68 68),Z1754,Z1754⟩,⟨(R u120 Z2763 120),(R (R Z6925 u75 75) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4122⟩,⟨⟨Z936,Z5417,Z936,Z936⟩,⟨Z1957,(R Z6166 u64 64),Z1957,Z1957⟩,⟨Z2985,(R Z7374 u75 75),Z2985,Z2985⟩,Z4366⟩,⟨⟨(R Z1197 u88 88),Z5545,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6560,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7810,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,Z4667⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1528 93),(R Z5751 u60 60),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z6772 u68 68) u75 75) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3684⟩,⟨⟨(R Z483 u12 12),Z5321,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1801,(R Z6000 u68 68),Z1801,Z1801⟩,⟨Z2787,(R Z7008 u64 64),Z2787,Z2787⟩,(R Z4179 u60 60)⟩,⟨⟨Z989,(R Z5451 u60 60),Z989,Z989⟩,⟨Z2030,(R (R Z6268 u75 75) u108 108),Z2030,Z2030⟩,⟨Z3018,Z7543,Z3018,Z3018⟩,Z4506⟩,⟨⟨(R u93 Z1292 93),(R Z5584 u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6606,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,Z3300,Z5072⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1568 29),(R Z5780 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2628,(R Z6853 u68 68),Z2628,Z2628⟩,Z3794⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5347,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1827,(R Z6038 u75 75),Z1827,Z1827⟩,⟨(R u120 Z2871 120),Z7099,(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4242 u60 60)⟩,⟨⟨Z1042,Z5476,Z1042,Z1042⟩,⟨(R u109 Z2122 109),Z6378,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,Z7733,Z3045,Z3045⟩,Z4564⟩,⟨⟨(R Z1383 u28 28),Z5656,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u80 Z2481 80),(R Z6648 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3335,Z5092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5135 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1457 92),Z5710,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨Z2522,(R Z6718 u68 68),Z2522,Z2522⟩,Z3495⟩,⟨⟨Z300,Z5258,Z300,Z300⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5844 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),Z6891,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩,⟨⟨Z906,Z5385,Z906,Z906⟩,⟨(R (R Z1869 u68 68) u108 108),Z6130,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2942,(R (R Z7250 u74 74) u108 108),Z2942,Z2942⟩,Z4318⟩,⟨⟨Z1148,Z5522,Z1148,Z1148⟩,⟨Z2232,Z6444,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7776 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5156,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1495 93),Z5733,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2554 113),(R (R Z6741 u68 68) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5298,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1760,(R (R Z5964 u68 68) u74 74),Z1760,Z1760⟩,⟨Z2770,Z6961,Z2770,Z2770⟩,Z4131⟩,⟨⟨Z960,Z5422,Z960,Z960⟩,⟨Z1969,(R Z6194 u74 74),Z1969,Z1969⟩,⟨Z2991,(R (R Z7396 u64 64) u75 75),Z2991,Z2991⟩,Z4386⟩,⟨⟨(R u24 Z1202 24),(R Z5556 u60 60),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2321 109),Z6572,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,(R (R Z7831 u64 64) u108 108),Z3259,Z3259⟩,(R Z4700 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5181,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1534 93),(R Z5758 u60 60),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2591 49),(R Z6810 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3726⟩,⟨⟨(R Z535 u12 12),Z5327,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1814 u103 103),(R Z6008 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2810 u56 56),Z7013,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4195⟩,⟨⟨(R u24 Z995 24),Z5459,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u8 Z2043 8),(R Z6280 u75 75),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3029,(R Z7550 u108 108),Z3029,Z3029⟩,Z4535⟩,⟨⟨Z1327,Z5603,Z1327,Z1327⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6614,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,(R u120 Z3304 120),Z5078⟩⟩,⟨⟨⟨(R u8 Z249 8),Z5212,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1582 93),Z5788,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2652 u60 60),(R Z6857 u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3800⟩,⟨⟨(R u80 Z807 80),Z5364,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1831,Z6064,Z1831,Z1831⟩,⟨(R u120 Z2878 120),(R Z7130 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4250⟩,⟨⟨(R u93 Z1077 93),(R Z5483 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,Z6392,Z2151,Z2151⟩,⟨Z3049,(R Z7740 u64 64),Z3049,Z3049⟩,(R Z4578 u60 60)⟩,⟨⟨(R Z1412 u75 75),Z5662,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u49 Z2494 49),Z6664,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3355,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5139,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1469 29),(R Z5717 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2526 49),(R (R Z6724 u68 68) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3503⟩,⟨⟨Z320,(R Z5265 u60 60),Z320,Z320⟩,⟨Z1733,Z5855,Z1733,Z1733⟩,⟨Z2731,Z6896,Z2731,Z2731⟩,Z3879⟩,⟨⟨Z922,(R (R Z5394 u60 60) u103 103),Z922,Z922⟩,⟨(R u109 Z1917 109),Z6140,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2970 u60 60),(R Z7285 u74 74),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4332⟩,⟨⟨Z1167,(R Z5534 u103 103),Z1167,Z1167⟩,⟨(R (R Z2239 u75 75) u108 108),Z6538,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3202,(R Z7795 u64 64),Z3202,Z3202⟩,(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5162 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1499 93),Z5738,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2558 113),(R Z6745 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5306,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1765,(R Z5976 u68 68),Z1765,Z1765⟩,⟨(R u120 Z2774 120),Z6992,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z4151⟩,⟨⟨Z970,Z5434,Z970,Z970⟩,⟨(R Z1975 u110 110),(R Z6212 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2995,Z7523,Z2995,Z2995⟩,Z4402⟩,⟨⟨(R u24 Z1212 24),Z5570,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3291,(R Z7848 u64 64),Z3291,Z3291⟩,(R Z4723 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1553,(R Z5762 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2605 113),(R Z6840 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5332 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1819,(R Z6016 u68 68),Z1819,Z1819⟩,⟨(R u120 Z2820 120),(R Z7026 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4216⟩,⟨⟨(R u24 Z1002 24),Z5464,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u120 Z2068 120),Z6352,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3033,(R Z7590 u108 108),Z3033,Z3033⟩,Z4547⟩,⟨⟨Z1342,Z5620,Z1342,Z1342⟩,⟨(R u109 Z2420 109),(R Z6626 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u120 Z3310 120),Z5082⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z5219 u60 60),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1592 93),Z5801,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2660 120),(R (R Z6862 u64 64) u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3816⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5370 u60 60),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1835,(R Z6076 u108 108),Z1835,Z1835⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7138 u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z4262⟩,⟨⟨Z1091,(R Z5491 u60 60),Z1091,Z1091⟩,⟨(R (R Z2183 u108 108) u110 110),Z6412,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3080,(R Z7747 u64 64),Z3080,Z3080⟩,Z4586⟩,⟨⟨(R u92 Z1444 92),Z5670,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3413,Z5106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5114,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 Z1450 92),Z5678,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3463⟩,⟨⟨Z293,Z5233,Z293,Z293⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5816,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u120 Z2667 120),(R (R Z6867 u68 68) u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3824⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5376,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1847,Z6092,Z1847,Z1847⟩,⟨(R u49 Z2895 49),Z7150,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4280⟩,⟨⟨Z1140,Z5501,Z1140,Z1140⟩,⟨Z2189,(R Z6424 u108 108),Z2189,Z2189⟩,⟨(R u92 Z3091 92),Z7761,(R u92 Z3091 92),(R u92 Z3091 92)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5145 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1487 93),Z5723,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2531 49),(R (R Z6731 u68 68) u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5278,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1751,Z5868,Z1751,Z1751⟩,⟨(R Z2758 u56 56),(R Z6911 u74 74),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3884⟩,⟨⟨Z932,Z5410,Z932,Z932⟩,⟨Z1943,Z6154,Z1943,Z1943⟩,⟨Z2982,(R Z7318 u75 75),Z2982,Z2982⟩,Z4351⟩,⟨⟨Z1193,Z5542,Z1193,Z1193⟩,⟨Z2253,Z6550,Z2253,Z2253⟩,⟨(R Z3209 u110 110),(R Z7801 u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩,(R Z4663 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z5170 u103 103),Z88,Z88⟩,⟨(R u29 Z1505 29),Z5745,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z6757 u68 68) u74 74) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3647⟩,⟨⟨Z478,Z5317,Z478,Z478⟩,⟨Z1789,(R Z5994 u68 68),Z1789,Z1789⟩,⟨Z2779,(R Z7002 u108 108),Z2779,Z2779⟩,Z4170⟩,⟨⟨Z985,Z5444,Z985,Z985⟩,⟨Z1996,(R Z6256 u75 75),Z1996,Z1996⟩,⟨Z3012,Z7540,Z3012,Z3012⟩,(R Z4458 u60 60)⟩,⟨⟨(R u93 Z1281 93),(R Z5578 u60 60),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z6600 u64 64),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3297,Z5062⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5199,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1565 29),Z5773,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),(R Z6848 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3765⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5338,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1824,Z6030,Z1824,Z1824⟩,⟨(R u120 Z2867 120),Z7082,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4231⟩,⟨⟨(R u92 Z1024 92),Z5472,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z2115 109),Z6370,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3042,(R Z7622 u64 64),Z3042,Z3042⟩,(R Z4559 u103 103)⟩,⟨⟨Z1360,Z5652,Z1360,Z1360⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6636 u108 108),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3324,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5125,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1454 92),(R Z5705 u60 60),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u113 Z2519 113),(R Z6713 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3488⟩,⟨⟨(R Z297 u72 72),Z5253,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5825 u60 60) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R Z6876 u68 68),Z2678,Z2678⟩,Z3850⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5381,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6116,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2933 113),Z7165,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4302 u60 60)⟩,⟨⟨(R Z1145 u88 88),Z5510,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7773,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5152,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1491 93),(R (R Z5729 u60 60) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2551 113),(R Z6738 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩,⟨⟨(R u8 Z354 8),Z5284,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1755,(R Z5958 u68 68),Z1755,Z1755⟩,⟨(R u120 Z2764 120),(R Z6926 u75 75),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4123⟩,⟨⟨Z941,Z5418,Z941,Z941⟩,⟨Z1962,(R Z6168 u64 64),Z1962,Z1962⟩,⟨Z2986,(R Z7375 u75 75),Z2986,Z2986⟩,Z4374⟩,⟨⟨(R Z1198 u88 88),(R Z5548 u60 60),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2318 109),Z6564,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7817 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩,Z4668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5177,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1530 93),Z5752,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2588 49),(R Z6798 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3688⟩,⟨⟨Z531,Z5322,Z531,Z531⟩,⟨Z1811,(R (R Z6002 u68 68) u108 108),Z1811,Z1811⟩,⟨Z2801,(R Z7009 u108 108),Z2801,Z2801⟩,Z4182⟩,⟨⟨(R u24 Z990 24),Z5454,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u8 Z2034 8),(R Z6272 u75 75),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z3023 u60 60),Z7544,(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4518⟩,⟨⟨(R u93 Z1293 93),(R Z5585 u60 60),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6608,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,(R u120 Z3301 120),Z5073⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5207,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1569 29),Z5781,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6854 u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3795⟩,⟨⟨(R u80 Z759 80),(R Z5349 u60 60),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1828,Z6048,Z1828,Z1828⟩,⟨(R u120 Z2872 120),Z7101,(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z4243 u60 60)⟩,⟨⟨(R u29 Z1044 29),(R Z5478 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2133,Z6380,Z2133,Z2133⟩,⟨Z3046,(R Z7734 u108 108),Z3046,Z3046⟩,Z4566⟩,⟨⟨(R u92 Z1395 92),Z5658,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R Z6652 u64 64) u108 108),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3339,Z5095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5712,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u49 Z2523 49),(R Z6721 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩,⟨⟨(R u8 Z308 8),Z5259,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5850 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z6892,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨Z907,(R Z5387 u60 60),Z907,Z907⟩,⟨(R (R Z1870 u68 68) u108 108),Z6132,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2946,(R Z7251 u74 74),Z2946,Z2946⟩,Z4322⟩,⟨⟨(R u24 Z1154 24),(R Z5529 u60 60),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2236 u108 108),(R Z6448 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3158,(R (R Z7781 u64 64) u108 108),Z3158,Z3158⟩,(R Z4631 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5157 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1496 93),(R Z5735 u60 60),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2555 113),(R Z6742 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5300 u60 60),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1761,(R (R Z5966 u68 68) u75 75),Z1761,Z1761⟩,⟨(R u120 Z2771 120),Z6962,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4134⟩,⟨⟨Z967,Z5425,Z967,Z967⟩,⟨(R Z1971 u110 110),(R Z6196 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2992,Z7493,Z2992,Z2992⟩,(R Z4391 u103 103)⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z5557,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2322 109),(R Z6576 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7835,Z3260,Z3260⟩,Z4702⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5184 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1535 93),Z5759,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2602 113),(R (R Z6811 u68 68) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩,⟨⟨(R Z536 u12 12),Z5329,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1815,(R Z6010 u68 68),Z1815,Z1815⟩,⟨(R u120 Z2815 120),(R Z7015 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4199⟩,⟨⟨(R u24 Z996 24),(R Z5461 u60 60),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u8 Z2045 8),(R Z6288 u75 75),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z3030,(R (R Z7551 u64 64) u108 108),Z3030,Z3030⟩,(R Z4542 u60 60)⟩,⟨⟨(R Z1329 u28 28),(R Z5605 u60 60),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2409 109),Z6616,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u120 Z3305 120),Z5079⟩⟩,⟨⟨⟨(R u8 Z250 8),Z5213,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1583 93),(R (R Z5793 u60 60) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6859 u68 68),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3810⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5366,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1832,Z6066,Z1832,Z1832⟩,⟨(R u120 Z2880 120),Z7131,(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z4251⟩,⟨⟨(R u93 Z1082 93),(R (R Z5485 u60 60) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2152,Z6396,Z2152,Z2152⟩,⟨Z3050,(R Z7741 u108 108),Z3050,Z3050⟩,(R Z4579 u60 60)⟩,⟨⟨(R u92 Z1441 92),(R Z5664 u103 103),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2496 49),Z6668,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3357,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5140 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5718,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2527 49),(R Z6725 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩,⟨⟨Z340,Z5266,Z340,Z340⟩,⟨Z1735,(R Z5860 u60 60),Z1735,Z1735⟩,⟨Z2734,(R Z6900 u64 64),Z2734,Z2734⟩,Z3880⟩,⟨⟨Z926,(R Z5400 u60 60),Z926,Z926⟩,⟨(R Z1920 u103 103),(R Z6142 u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2973,(R (R Z7291 u64 64) u74 74),Z2973,Z2973⟩,Z4334⟩,⟨⟨Z1186,Z5535,Z1186,Z1186⟩,⟨(R (R Z2240 u75 75) u108 108),Z6540,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R Z3205 u110 110),(R Z7797 u108 108),(R Z3205 u110 110),(R Z3205 u110 110)⟩,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5163,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1501 29),(R Z5740 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2574,(R Z6746 u68 68),Z2574,Z2574⟩,Z3641⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5310 u60 60),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1770,(R Z5978 u68 68),Z1770,Z1770⟩,⟨(R u120 Z2775 120),Z6993,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z4152⟩,⟨⟨Z979,Z5438,Z979,Z979⟩,⟨(R Z1976 u110 110),(R Z6216 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2996,Z7531,Z2996,Z2996⟩,(R Z4410 u60 60)⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z5571,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u109 Z2326 109),Z6586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u120 Z3292 120),(R Z4726 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5193,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1554 29),(R (R Z5765 u60 60) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),(R (R Z6841 u68 68) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5333,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1820,(R Z6020 u68 68),Z1820,Z1820⟩,⟨(R u120 Z2822 120),Z7029,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4218⟩,⟨⟨Z1005,(R Z5465 u103 103),Z1005,Z1005⟩,⟨(R u120 Z2070 120),Z6362,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3034,Z7606,Z3034,Z3034⟩,Z4551⟩,⟨⟨(R u92 Z1344 92),Z5624,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2421 109),(R Z6628 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3313,Z5083⟩⟩,⟨⟨⟨Z281,Z5220,Z281,Z281⟩,⟨(R u93 Z1593 93),(R Z5804 u60 60),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2661 120),(R (R Z6863 u68 68) u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3817⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5371,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1836,Z6078,Z1836,Z1836⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7139,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z4266⟩,⟨⟨Z1095,Z5492,Z1095,Z1095⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),Z6414,(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨(R u92 Z3082 92),(R Z7748 u108 108),(R u92 Z3082 92),(R u92 Z3082 92)⟩,Z4587⟩,⟨⟨(R u92 (R u76 Z1445 76) 92),Z5671,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3422,(R Z5107 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5115,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5679,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u113 Z2515 113),(R Z6700 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464⟩,⟨⟨(R Z294 u72 72),Z5238,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R (R Z5820 u60 60) u103 103),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u120 Z2671 120),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5377,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z6100 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2921 113),(R Z7151 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4284 u103 103)⟩,⟨⟨(R Z1142 u88 88),Z5502,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2197,Z6426,Z2197,Z2197⟩,⟨(R u92 Z3093 92),(R Z7767 u64 64),(R u92 Z3093 92),(R u92 Z3093 92)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5146,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1488 93),Z5724,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),(R (R Z6732 u68 68) u75 75),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5280,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1752,(R Z5872 u60 60),Z1752,Z1752⟩,⟨(R Z2760 u56 56),(R Z6913 u74 74),(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3885⟩,⟨⟨Z933,(R Z5415 u60 60),Z933,Z933⟩,⟨Z1951,Z6156,Z1951,Z1951⟩,⟨Z2983,(R Z7362 u75 75),Z2983,Z2983⟩,(R Z4358 u60 60)⟩,⟨⟨(R Z1195 u88 88),(R Z5543 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6552,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3211,(R (R Z7802 u64 64) u108 108),Z3211,Z3211⟩,(R Z4664 u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5171 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1506 29),Z5746,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),(R (R Z6758 u68 68) u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3649⟩,⟨⟨(R Z480 u12 12),Z5318,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1799,(R Z5996 u68 68),Z1799,Z1799⟩,⟨Z2780,Z7003,Z2780,Z2780⟩,Z4171⟩,⟨⟨Z986,Z5445,Z986,Z986⟩,⟨(R (R Z1999 u37 37) u47 47),(R Z6260 u75 75),(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z3015,Z7541,Z3015,Z3015⟩,Z4462⟩,⟨⟨(R u93 Z1286 93),Z5579,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z6602 u108 108),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,(R u120 Z3298 120),(R Z5070 u60 60)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5200 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1566 29),(R Z5776 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2617 113),(R (R Z6849 u68 68) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3767⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5341,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1825,(R Z6034 u74 74),Z1825,Z1825⟩,⟨(R u120 Z2868 120),Z7087,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4234⟩,⟨⟨(R u92 Z1030 92),Z5474,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z2116 109),Z6372,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,Z7625,Z3043,Z3043⟩,(R Z4560 u103 103)⟩,⟨⟨Z1380,Z5653,Z1380,Z1380⟩,⟨(R u80 Z2470 80),(R Z6640 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3328,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5127,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5707,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u113 Z2520 113),(R (R Z6714 u68 68) u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3489⟩,⟨⟨Z298,(R Z5255 u60 60),Z298,Z298⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5835 u60 60) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z6882 u64 64) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩,⟨⟨Z883,(R Z5382 u103 103),Z883,Z883⟩,⟨(R Z1867 u68 68),Z6118,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2934 113),(R Z7171 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4306⟩,⟨⟨Z1146,(R Z5518 u60 60),Z1146,Z1146⟩,⟨(R (R Z2215 u41 41) u47 47),Z6436,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7774,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5154 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1492 93),(R Z5730 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),(R Z6739 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3618⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5289 u60 60) u103 103),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1756,(R Z5960 u68 68),Z1756,Z1756⟩,⟨Z2768,Z6946,Z2768,Z2768⟩,Z4126⟩,⟨⟨Z958,Z5420,Z958,Z958⟩,⟨Z1963,(R Z6180 u74 74),Z1963,Z1963⟩,⟨Z2989,(R (R Z7376 u64 64) u75 75),Z2989,Z2989⟩,Z4378⟩,⟨⟨(R Z1199 u88 88),Z5549,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2319 109),(R Z6568 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,(R (R Z7822 u64 64) u108 108),Z3242,Z3242⟩,Z4671⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5178,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1531 93),(R Z5753 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2589 49),(R (R Z6799 u68 68) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3719⟩,⟨⟨(R Z533 u12 12),(R Z5324 u60 60),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1812 u103 103),(R (R Z6004 u68 68) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2807,Z7010,Z2807,Z2807⟩,Z4183⟩,⟨⟨Z992,Z5455,Z992,Z992⟩,⟨(R u8 Z2037 8),(R Z6274 u75 75),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z3026,(R Z7545 u64 64),Z3026,Z3026⟩,Z4519⟩,⟨⟨Z1304,Z5589,Z1304,Z1304⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6610,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3302,Z5074⟩⟩,⟨⟨⟨Z244,Z5208,Z244,Z244⟩,⟨(R u93 Z1580 93),(R Z5786 u60 60),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6855 u64 64) u68 68),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3797⟩,⟨⟨(R Z776 u75 75),(R Z5360 u60 60),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1829,Z6050,Z1829,Z1829⟩,⟨(R u120 Z2874 120),Z7128,(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4246⟩,⟨⟨(R u93 Z1070 93),Z5479,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨Z3047,Z7735,Z3047,Z3047⟩,Z4571⟩,⟨⟨Z1401,(R Z5660 u60 60),Z1401,Z1401⟩,⟨(R u49 Z2490 49),Z6656,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351,Z5096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5137,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z5714 u60 60),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u49 Z2524 49),(R Z6722 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R u8 Z309 8),(R Z5260 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1712,Z5852,Z1712,Z1712⟩,⟨(R u113 Z2719 113),Z6893,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩,⟨⟨Z908,Z5388,Z908,Z908⟩,⟨(R u109 Z1905 109),Z6134,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2965,(R (R Z7271 u64 64) u74 74),Z2965,Z2965⟩,Z4326⟩,⟨⟨(R u24 Z1155 24),Z5532,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2237 u75 75) u108 108),Z6534,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7786 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩,(R (R Z4639 u60 60) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5158,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1497 93),Z5736,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2556 113),(R Z6743 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R u8 Z366 8),(R Z5304 u60 60),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1762,(R (R Z5968 u68 68) u75 75),Z1762,Z1762⟩,⟨(R u120 Z2772 120),Z6965,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4146⟩,⟨⟨Z968,Z5426,Z968,Z968⟩,⟨(R Z1972 u110 110),(R Z6204 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2993,(R Z7494 u108 108),Z2993,Z2993⟩,(R Z4392 u103 103)⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5563 u60 60) u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R Z7841 u64 64),Z3261,Z3261⟩,Z4703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5190 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1536 93),Z5760,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2603 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3730⟩,⟨⟨(R Z537 u12 12),Z5330,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1817 u103 103),(R Z6012 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2817 120),(R Z7016 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4211⟩,⟨⟨Z999,Z5462,Z999,Z999⟩,⟨(R u8 Z2048 8),(R (R Z6292 u64 64) u75 75),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3031,(R Z7556 u64 64),Z3031,Z3031⟩,(R Z4543 u60 60)⟩,⟨⟨(R u92 Z1335 92),Z5615,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2411 109),Z6620,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3306,(R Z5080 u103 103)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5215,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1590 93),(R Z5799 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6860 u68 68),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3811⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5367,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1833,Z6072,Z1833,Z1833⟩,⟨(R u120 Z2883 120),(R Z7136 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4254⟩,⟨⟨(R u93 Z1083 93),(R Z5486 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,(R Z6398 u64 64),Z2156,Z2156⟩,⟨Z3051,Z7742,Z3051,Z3051⟩,Z4583⟩,⟨⟨(R u92 (R u76 Z1442 76) 92),Z5666,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u49 Z2505 49),(R Z6672 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359,Z5102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5141,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1484 93),Z5719,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2528 49),(R Z6728 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩,⟨⟨Z343,Z5267,Z343,Z343⟩,⟨Z1736,(R Z5861 u60 60),Z1736,Z1736⟩,⟨Z2742,(R (R Z6901 u74 74) u75 75),Z2742,Z2742⟩,Z3881⟩,⟨⟨Z927,(R Z5405 u60 60),Z927,Z927⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨Z2975,(R Z7311 u75 75),Z2975,Z2975⟩,Z4342⟩,⟨⟨Z1187,Z5536,Z1187,Z1187⟩,⟨(R Z2241 u75 75),(R Z6542 u108 108),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3206,(R Z7798 u108 108),Z3206,Z3206⟩,(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5164,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1502 29),Z5741,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,(R (R Z6747 u64 64) u68 68),Z2575,Z2575⟩,Z3642⟩,⟨⟨Z406,(R Z5311 u60 60),Z406,Z406⟩,⟨Z1786,(R Z5980 u68 68),Z1786,Z1786⟩,⟨(R u120 Z2776 120),(R Z6994 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4155⟩,⟨⟨Z980,(R Z5440 u60 60),Z980,Z980⟩,⟨Z1983,(R Z6220 u74 74),Z1983,Z1983⟩,⟨Z2997,(R Z7532 u108 108),Z2997,Z2997⟩,Z4414⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),Z5572,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6588,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3293,(R Z4727 u60 60)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z5194,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 Z1555 29),(R Z5766 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),(R Z6842 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5334,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R Z6024 u68 68),Z1821,Z1821⟩,⟨Z2828,(R Z7030 u64 64),Z2828,Z2828⟩,Z4219⟩,⟨⟨(R u24 Z1008 24),Z5466,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u120 Z2073 120),Z6364,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3037,Z7609,Z3037,Z3037⟩,Z4554⟩,⟨⟨(R u92 Z1346 92),(R Z5635 u60 60),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2424 109),(R Z6630 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3318,(R Z5085 u60 60)⟩⟩,⟨⟨⟨Z283,Z5224,Z283,Z283⟩,⟨(R u93 Z1594 93),(R Z5808 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,(R (R Z6864 u68 68) u108 108),Z2662,Z2662⟩,Z3818⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5373,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1837,Z6080,Z1837,Z1837⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7143,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,Z4270⟩,⟨⟨(R u24 Z1107 24),Z5494,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z6416,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R u92 Z3085 92),(R Z7751 u108 108),(R u92 Z3085 92),(R u92 Z3085 92)⟩,(R Z4591 u103 103)⟩,⟨⟨(R u92 (R u76 Z1447 76) 92),Z5673,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u113 Z2510 113),Z6684,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3427,Z5108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5122,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 Z1452 92),(R Z5699 u60 60),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u113 Z2517 113),(R Z6708 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨(R Z295 u72 72),(R Z5244 u60 60),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z5821 u103 103),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u120 Z2672 120),(R Z6872 u68 68),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5379 u60 60),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,(R Z6102 u74 74),Z1856,Z1856⟩,⟨(R u113 Z2927 113),(R Z7152 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4288⟩,⟨⟨(R Z1143 u88 88),(R Z5506 u60 60),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R u92 Z3096 92),(R Z7769 u108 108),(R u92 Z3096 92),(R u92 Z3096 92)⟩,(R Z4610 u60 60)⟩⟩,⟨⟨⟨Z35,Z5147,Z35,Z35⟩,⟨(R u93 Z1489 93),(R Z5725 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2549 113),(R Z6734 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5282 u60 60),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1753,(R Z5954 u68 68),Z1753,Z1753⟩,⟨(R u120 Z2762 120),(R Z6922 u75 75),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3886⟩,⟨⟨Z934,(R Z5416 u60 60),Z934,Z934⟩,⟨Z1956,Z6160,Z1956,Z1956⟩,⟨Z2984,(R (R Z7370 u75 75) u108 108),Z2984,Z2984⟩,Z4362⟩,⟨⟨(R Z1196 u88 88),Z5544,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6556,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7806,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5175 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1507 29),(R Z5750 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2586 49),(R (R Z6771 u68 68) u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3651⟩,⟨⟨(R Z481 u12 12),(R Z5319 u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1800,(R Z5998 u68 68),Z1800,Z1800⟩,⟨Z2785,Z7004,Z2785,Z2785⟩,(R Z4178 u60 60)⟩,⟨⟨Z988,Z5449,Z988,Z988⟩,⟨(R (R Z2001 u37 37) u47 47),(R Z6264 u75 75),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z3017,Z7542,Z3017,Z3017⟩,(R Z4502 u60 60)⟩,⟨⟨(R u93 Z1287 93),Z5580,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z6604 u108 108),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,(R u120 Z3299 120),Z5071⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5205 u60 60),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1567 29),Z5778,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2626,(R Z6850 u68 68),Z2626,Z2626⟩,Z3793⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5342,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1826,(R Z6036 u74 74),Z1826,Z1826⟩,⟨(R u120 Z2869 120),Z7091,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4235⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5475,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u109 Z2121 109),(R Z6376 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R Z7631 u64 64),Z3044,Z3044⟩,Z4563⟩,⟨⟨(R Z1382 u28 28),Z5654,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u80 Z2471 80),(R Z6644 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3333,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5129,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z5709 u103 103),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u113 Z2521 113),(R (R Z6715 u68 68) u75 75),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3491⟩,⟨⟨(R Z299 u72 72),Z5257,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5840 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),Z6887,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3855⟩,⟨⟨Z894,Z5383,Z894,Z894⟩,⟨(R (R Z1868 u68 68) u108 108),Z6120,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2939 113),(R Z7207 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4314⟩,⟨⟨(R Z1147 u88 88),Z5519,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2229,Z6440,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7775 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5155,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1493 93),Z5732,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z6740 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3619⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5295 u60 60),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1759,(R (R Z5962 u68 68) u74 74),Z1759,Z1759⟩,⟨Z2769,Z6951,Z2769,Z2769⟩,Z4130⟩,⟨⟨Z959,Z5421,Z959,Z959⟩,⟨Z1966,(R Z6184 u74 74),Z1966,Z1966⟩,⟨Z2990,(R Z7390 u75 75),Z2990,Z2990⟩,Z4382⟩,⟨⟨Z1200,(R Z5551 u103 103),Z1200,Z1200⟩,⟨(R u109 Z2320 109),Z6570,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z7825 u108 108),Z3258,Z3258⟩,(R Z4699 u60 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5180 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1533 93),Z5756,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2590 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3725⟩,⟨⟨(R Z534 u12 12),Z5325,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1813 u103 103),(R Z6006 u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2809 u56 56),Z7011,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4187⟩,⟨⟨Z993,Z5457,Z993,Z993⟩,⟨(R u8 Z2039 8),(R Z6276 u75 75),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z3028,(R Z7546 u108 108),Z3028,Z3028⟩,Z4527⟩,⟨⟨Z1307,Z5599,Z1307,Z1307⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6612,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3303,Z5077⟩⟩,⟨⟨⟨Z247,Z5211,Z247,Z247⟩,⟨(R u93 Z1581 93),(R Z5787 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2651 u56 56),(R (R Z6856 u68 68) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3799⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5363,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R u120 Z2877 120),Z7129,(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4247⟩,⟨⟨(R u93 Z1076 93),(R Z5481 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,Z6388,Z2150,Z2150⟩,⟨Z3048,Z7738,Z3048,Z3048⟩,Z4572⟩,⟨⟨Z1404,Z5661,Z1404,Z1404⟩,⟨(R u49 Z2491 49),Z6660,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3352,(R Z5099 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1461 92),Z5715,(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u49 Z2525 49),(R Z6723 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩,⟨⟨(R u8 Z310 8),Z5263,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1723,(R Z5854 u60 60),Z1723,Z1723⟩,⟨(R u113 Z2720 113),(R Z6894 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3875⟩,⟨⟨Z920,Z5389,Z920,Z920⟩,⟨(R u109 Z1906 109),Z6138,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2967 u60 60),(R (R Z7272 u74 74) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4330⟩,⟨⟨(R u24 Z1158 24),Z5533,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6536,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3195,Z7789,Z3195,Z3195⟩,(R (R Z4640 u60 60) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5159,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1498 93),Z5737,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2557 113),(R Z6744 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5305,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1763,(R Z5974 u68 68),Z1763,Z1763⟩,⟨(R u120 Z2773 120),Z6966,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4147⟩,⟨⟨Z969,(R Z5428 u60 60),Z969,Z969⟩,⟨(R Z1974 u110 110),(R (R Z6208 u74 74) u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2994,(R Z7500 u64 64),Z2994,Z2994⟩,Z4394⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R Z5569 u60 60),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2324 109),Z6582,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,Z7844,Z3263,Z3263⟩,(R Z4722 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5191 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1552,(R Z5761 u103 103),Z1552,Z1552⟩,⟨(R u113 Z2604 113),(R Z6839 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5331,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1818,(R Z6014 u68 68),Z1818,Z1818⟩,⟨(R u120 Z2818 120),(R (R Z7021 u64 64) u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4215⟩,⟨⟨(R u24 Z1001 24),Z5463,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2067,Z6350,Z2067,Z2067⟩,⟨Z3032,Z7559,Z3032,Z3032⟩,Z4546⟩,⟨⟨(R u92 Z1337 92),Z5616,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2412 109),Z6624,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u120 Z3307 120),Z5081⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5217,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1591 93),Z5800,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2659 120),(R Z6861 u68 68),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3813⟩,⟨⟨(R u80 Z813 80),Z5368,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1834,(R Z6074 u108 108),Z1834,Z1834⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7137,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4259⟩,⟨⟨(R u93 Z1088 93),Z5489,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2170,(R Z6400 u64 64),Z2170,Z2170⟩,⟨Z3079,Z7745,Z3079,Z3079⟩,Z4584⟩,⟨⟨(R u92 Z1443 92),Z5667,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1485 93),Z5720,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R Z6729 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3564⟩,⟨⟨(R Z347 u72 72),(R Z5274 u60 60),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1749,(R Z5866 u60 60),Z1749,Z1749⟩,⟨Z2754,(R Z6907 u74 74),Z2754,Z2754⟩,Z3882⟩,⟨⟨Z929,Z5406,Z929,Z929⟩,⟨Z1936,Z6148,Z1936,Z1936⟩,⟨Z2978,(R Z7312 u75 75),Z2978,Z2978⟩,Z4343⟩,⟨⟨Z1190,Z5537,Z1190,Z1190⟩,⟨Z2243,(R Z6544 u108 108),Z2243,Z2243⟩,⟨(R Z3207 u110 110),(R Z7799 u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4655⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5165 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1503 29),Z5742,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),(R (R Z6754 u68 68) u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩,⟨⟨(R u1 Z408 1),Z5313,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1787,(R Z5990 u68 68),Z1787,Z1787⟩,⟨Z2777,Z6995,Z2777,Z2777⟩,(R Z4159 u103 103)⟩,⟨⟨Z981,Z5441,Z981,Z981⟩,⟨Z1984,(R Z6224 u74 74),Z1984,Z1984⟩,⟨Z2998,Z7537,Z2998,Z2998⟩,Z4418⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),(R Z5574 u60 60),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6592,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,(R u120 Z3295 120),Z4730⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5197,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u29 Z1556 29),Z5768,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),(R Z6845 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z5335,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨Z1822,(R (R Z6026 u64 64) u68 68),Z1822,Z1822⟩,⟨Z2831,(R Z7035 u64 64),Z2831,Z2831⟩,(R Z4223 u103 103)⟩,⟨⟨(R u92 Z1017 92),(R Z5470 u60 60),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6366,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3038,(R Z7611 u64 64),Z3038,Z3038⟩,Z4555⟩,⟨⟨(R u92 Z1348 92),(R Z5644 u60 60),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2435,(R Z6632 u108 108),Z2435,Z2435⟩,Z3319,Z5086⟩⟩,⟨⟨⟨Z290,Z5226,Z290,Z290⟩,⟨(R u93 Z1595 93),(R Z5814 u60 60),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2665 120),(R (R Z6865 u68 68) u108 108),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3821⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5374 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1838,Z6084,Z1838,Z1838⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7145 u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z4274⟩,⟨⟨(R u24 Z1108 24),(R Z5496 u60 60),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6418,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u92 Z3087 92),(R (R Z7753 u64 64) u108 108),(R u92 Z3087 92),(R u92 Z3087 92)⟩,(R Z4592 u103 103)⟩,⟨⟨(R u92 Z1448 92),Z5675,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u113 Z2511 113),(R Z6688 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460,(R Z5112 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22031 ok22031)
