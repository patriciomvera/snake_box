import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s18681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908816) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 1071931485487415304) (lf 7046897705) (lf 7046897705)) (lf 123709622493385) (lf 3408193)) (node (node (lf 9740205138888510980100) (lf 8264961087021922041886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633159703) (lf 7674584206371291693076) (lf 65424633159703) (lf 65424633159703)) (lf 876611) (lf 774708755769425936)) (node (node (lf 5435957263) (lf 8265096202707324796972) (lf 5435957263) (lf 5435957263)) (node (lf 112713432342661) (lf 1153022670817132582) (lf 112713432342661) (lf 112713432342661)) (lf 15906676909) (lf 783720904101576748)) (node (node (lf 1302559) (lf 9298167925027583557696) (lf 1302559) (lf 1302559)) (node (lf 16040681615) (lf 1044953874765250640) (lf 16040681615) (lf 16040681615)) (lf 14020088513050675347548) (lf 14228676692))) (node (node (node (lf 1335431) (lf 8264898035527627112476) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1153056753664835592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122060556353738) (lf 3424597)) (node (node (lf 1138699) (lf 6420241649148895789096) (lf 1138699) (lf 1138699)) (node (lf 3825639465) (lf 972868789043773462) (lf 3825639465) (lf 3825639465)) (lf 7315726437) (lf 1008895936393117712)) (node (node (lf 46732801187861) (lf 112161863598126) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259987013) (lf 8707746009480191049784) (lf 57729259987013) (lf 57729259987013)) (lf 16040927441) (lf 918841538044854318)) (node (node (lf 1843345) (lf 138553498501216) (lf 1843345) (lf 1843345)) (node (lf 14027432081) (lf 140753462034542) (lf 14027432081) (lf 14027432081)) (lf 3227913) (lf 6420169578360718196752))) (node (node (node (lf 4630814725) (lf 7527136358968959959068) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 828739301948194828) (lf 131403384938639) (lf 131403384938639)) (lf 16980353237) (lf 3162467)) (node (node (lf 112709673787525) (lf 98967321215016) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482925) (lf 972868789983297572) (lf 1482925) (lf 1482925)) (lf 15369543845) (lf 954870333855924252)) (node (node (lf 10671546515) (lf 9298023803242437673012) (lf 10671546515) (lf 10671546515)) (node (lf 1044953874766045380) (lf 1062957271447289924) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 8389566517) (lf 12080144436)) (node (node (lf 6641602578041397330052) (lf 675614715594063880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14430134419) (lf 3473693) (lf 7084306408210998558736))) (node (node (node (lf 4764803079) (lf 92369580261406) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 1062968268711362572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1585320401457348688) (lf 3424633)) (node (node (lf 96216999387275) (lf 95669054717996) (lf 96216999387275) (lf 96216999387275)) (node (lf 1597507) (lf 8707800041680603316260) (lf 1597507) (lf 1597507)) (lf 13282128667113555558440) (lf 1008895937332641822)) (node (node (lf 14563860617) (lf 8265096208204882935862) (lf 14563860617) (lf 14563860617)) (node (lf 59928551661581) (lf 1153049061109858372) (lf 59928551661581) (lf 59928551661581)) (lf 135805928259766) (lf 12885450816)) (node (node (lf 31338833174565) (lf 828737102924939272) (lf 31338833174565) (lf 31338833174565)) (lf 65426780905495) (lf 3260711) (lf 7822230214356251344912)))) (node (node (node (node (lf 155655) (lf 6198817663272125448220) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 972891877848776712) (lf 101716168335497) (lf 101716168335497)) (lf 1008925627905638600) (lf 3195205)) (node (node (lf 9740205152083120300036) (lf 7896071241543333707806) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 135801968320663) (lf 7674728321559367811092) (lf 135801968320663) (lf 135801968320663)) (lf 1990885) (lf 810737552788455440)) (node (node (lf 79724190736521) (lf 123156845821996) (lf 79724190736521) (lf 79724190736521)) (node (lf 117111747289221) (lf 1153029267886997542) (lf 117111747289221) (lf 117111747289221)) (lf 139104127393965) (lf 918828892922937388)) (node (node (lf 14966579343) (lf 116561655005256) (lf 14966579343) (lf 14966579343)) (node (lf 1071978771065159822) (lf 1108004269548552272) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3162371) (lf 14362632278))) (node (node (node (lf 1597579) (lf 7084324429206577840156) (lf 1597579) (lf 1597579)) (node (lf 7315234853) (lf 7674521151578461880332) (lf 7315234853) (lf 7315234853)) (lf 8389402717) (lf 3359067)) (node (node (lf 13624270987) (lf 7527046293573482151976) (lf 13624270987) (lf 13624270987)) (node (lf 12953526455) (lf 972885281718435862) (lf 12953526455) (lf 12953526455)) (lf 7315693637) (lf 9664225296)) (node (node (lf 14295474325) (lf 117659421818926) (lf 14295474325) (lf 14295474325)) (node (lf 57729259986953) (lf 1153035866164822072) (lf 57729259986953) (lf 57729259986953)) (lf 17248919761) (lf 13087653934)) (node (node (lf 319523) (lf 7231754255613330292744) (lf 319523) (lf 319523)) (node (lf 1843409) (lf 1153055660595642472) (lf 1843409) (lf 1843409)) (lf 3195149) (lf 9297861653864642740240))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (node (lf 3154485289) (lf 882782497476739084) (lf 3154485289) (lf 3154485289)) (lf 9298167940976408625308) (lf 3178861)) (node (node (lf 112711552835717) (lf 8265006128515753967656) (lf 112711552835717) (lf 112711552835717)) (node (lf 2072749) (lf 9002758795676143108132) (lf 2072749) (lf 2072749)) (lf 7449927751) (lf 10940022812)) (node (node (lf 14429708439) (lf 7822338320538517733428) (lf 14429708439) (lf 14429708439)) (node (lf 8560262142083443753096) (lf 8560226106682844512324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104664330421) (lf 1008906383028650038)) (node (node (lf 8412526040113556504708) (lf 7674584199774221926408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12544308438262509879364) (lf 3408159) (lf 92368640737296))) (node (node (node (lf 4764917767) (lf 7822194193255813709854) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 7674584203072756809742) (lf 31339638464533) (lf 31339638464533)) (lf 15101321425) (lf 3219847)) (node (node (lf 11745239183) (lf 8264952087519248678956) (lf 11745239183) (lf 11745239183)) (node (lf 680003) (lf 1153035864822644772) (lf 680003) (lf 680003)) (lf 15638241449) (lf 10603749406)) (node (node (lf 14563844233) (lf 138550679928886) (lf 14563844233) (lf 14563844233)) (node (lf 112713566560397) (lf 1044949469739221062) (lf 112713566560397) (lf 112713566560397)) (lf 7986913385) (lf 13423370312)) (node (node (lf 2751782921) (lf 882780298453483528) (lf 2751782921) (lf 2751782921)) (lf 1108007568621101266) (lf 3178801) (lf 7084369458605781860368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715326497336932417564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 1153035862943596552) (lf 128105521160357) (lf 128105521160357)) (lf 680011) (lf 3260743)) (node (node (lf 9731907717) (lf 7822338308443889827870) (lf 9731907717) (lf 9731907717)) (node (lf 1107986675685179542) (lf 9002947938064399990804) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1892547) (lf 864780748316999696)) (node (node (lf 9731940489) (lf 9297969756748374245422) (lf 9731940489) (lf 9731940489)) (node (lf 8412670170696942895236) (lf 1044953871946678310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1958123) (lf 1008900885470511148)) (node (node (lf 1302673) (lf 117661435084876) (lf 1302673) (lf 1302673)) (node (lf 53331750395977) (lf 1153056758496673872) (lf 53331750395977) (lf 53331750395977)) (lf 3350935) (lf 15033172035))) (node (node (node (lf 1089541) (lf 7084333436405832597532) (lf 1089541) (lf 1089541)) (node (lf 129753983254668) (lf 7674584201973245181964) (lf 129753983254668) (lf 129753983254668)) (lf 8389369933) (lf 3539291)) (node (node (lf 42333143965709) (lf 7084333443002902364200) (lf 42333143965709) (lf 42333143965709)) (node (lf 516147) (lf 1044953870872936470) (lf 516147) (lf 516147)) (lf 15906709733) (lf 774708756574732316)) (node (node (lf 7822230220957683957892) (lf 7527091336166825705524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 57729796874249) (lf 1108004267937939512) (lf 57729796874249) (lf 57729796874249)) (lf 140753462198480) (lf 918833285130903604)) (node (node (lf 1368227) (lf 8559919828922833928200) (lf 1368227) (lf 1368227)) (lf 14027432081) (lf 3178773) (lf 6641539514444890226704))) (node (node (node (lf 11074183301) (lf 112160655638556) (lf 11074183301) (lf 11074183301)) (node (lf 3154452497) (lf 1153029266142167052) (lf 3154452497) (lf 3154452497)) (lf 6376054815) (lf 3211631)) (node (node (lf 7527046286980976582794) (lf 9298113868637915480104) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362592303) (lf 8707691955289546227748) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 774708756708950046)) (node (node (lf 118209782145171) (lf 9298167918430513791028) (lf 118209782145171) (lf 118209782145171)) (node (lf 13758980235) (lf 9076734940747651481668) (lf 13758980235) (lf 13758980235)) (lf 1135041812513849524) (lf 918841539252813888)) (node (node (lf 100617059377319) (lf 1153011673687425032) (lf 100617059377319) (lf 100617059377319)) (lf 119311307415701) (lf 3195173) (lf 8264916043329066860560))) (node (node (node (lf 11208302727) (lf 7084333437505344225310) (lf 11208302727) (lf 11208302727)) (node (lf 11363716797751741530132) (lf 972885281181564942) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 15101305041) (lf 3441021)) (node (node (lf 11745222791) (lf 7822239236948668891180) (lf 11745222791) (lf 11745222791)) (node (lf 1613893) (lf 1108004266595762212) (lf 1613893) (lf 1613893)) (lf 130857723322570) (lf 810740302842593320)) (node (node (lf 14564139145) (lf 7822338327135587500096) (lf 14564139145) (lf 14564139145)) (node (lf 8707854109071898132676) (lf 127557845188678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 206716105818216) (lf 1008918479804039244)) (node (node (lf 57727112241161) (lf 8707745983091911983112) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568621101206) (lf 3424565) (lf 100065222246416)))) (node (node (node (node (lf 1335429) (lf 86871887822876) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 140751984984072) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1810635) (lf 3391821)) (node (node (lf 13490069641) (lf 9298122870339612098590) (lf 13490069641) (lf 13490069641)) (node (lf 3825655861) (lf 1153055654958497812) (lf 3825655861) (lf 3825655861)) (lf 1990851) (lf 954852740864573456)) (node (node (lf 1543675923) (lf 8265006131814288850990) (lf 1543675923) (lf 1543675923)) (node (lf 98531217821732469624815622) (lf 140751985229862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958063) (lf 11544059948)) (node (node (lf 1286289) (lf 123159530176596) (lf 1286289) (lf 1286289)) (node (lf 1513262256791027728) (lf 1108013066178445416) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3547567) (lf 16913031292))) (node (node (node (lf 1409392645) (lf 98966515908636) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1153011673955860492) (lf 7449468971) (lf 7449468971)) (lf 15101305037) (lf 3440993)) (node (node (lf 81000834017446539126980612) (lf 7084360464600666636328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1581237) (lf 140751985098774) (lf 1581237) (lf 1581237)) (lf 16443613413) (lf 864780749122306076)) (node (node (lf 10256632915856606773254) (lf 7379562419573154644020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 119310502109321) (lf 1153056756886061112) (lf 119310502109321) (lf 119310502109321)) (lf 16577880275) (lf 1008905283517022260)) (node (node (lf 88255274414891845003001860) (lf 639585918575034376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430150867) (lf 3277079) (lf 9297870661063897497616))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (node (lf 4362444817) (lf 9002947933666353479692) (lf 4362444817) (lf 4362444817)) (lf 14967038111) (lf 3342703)) (node (node (lf 25840603750411) (lf 123156577386536) (lf 25840603750411) (lf 25840603750411)) (node (lf 1581121) (lf 936838887815823396) (lf 1581121) (lf 1581121)) (lf 16040911015) (lf 864780749256523806)) (node (node (lf 1237141) (lf 7527136373262611120182) (lf 1237141) (lf 1237141)) (node (lf 1679437) (lf 1071975471724216388) (lf 1679437) (lf 1679437)) (lf 7986667575) (lf 1008913531800387648)) (node (node (lf 8486322021408760414342) (lf 972868788104249352) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9002984002601856041108) (lf 3326245) (lf 8264925050528321617936))) (node (node (node (lf 1122313) (lf 7822230222052832739358) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1044953870336065550) (lf 1499191) (lf 1499191)) (lf 17248821457) (lf 3383707)) (node (node (lf 9346855575561) (lf 9298023798844391161900) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115941660810297348) (lf 7674674288259443916838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980484331) (lf 1008913530189774888)) (node (node (lf 1286173) (lf 8265096213702441074752) (lf 1286173) (lf 1286173)) (node (lf 8707854107422429315212) (lf 135254426697798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1024123) (lf 1008922875703066708)) (node (node (lf 31338833158153) (lf 936823494653034504) (lf 31338833158153) (lf 31338833158153)) (lf 14564384981) (lf 3391803) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 117657408552976) (lf 155653) (lf 155653)) (node (lf 7046766601) (lf 1098953083654291464) (lf 7046766601) (lf 7046766601)) (lf 15101272277) (lf 3506497)) (node (node (lf 79791760605864921497911300) (lf 100066161770526) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730989123407855638) (lf 972868788909555732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 942147) (lf 878296495001272336)) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (node (lf 117111478853765) (lf 882796791127900198) (lf 117111478853765) (lf 117111478853765)) (lf 16980484301) (lf 810742501865848876)) (node (node (lf 10551816850382935736334) (lf 123158187999296) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 130856783577290) (lf 1062968273274765392) (lf 130856783577290) (lf 130856783577290)) (lf 1153060609204256988) (lf 1008923975214694486))) (node (node (node (lf 1597575) (lf 9297915703657241051164) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7674485122781442850828) (lf 1417261) (lf 1417261)) (lf 1810525) (lf 3539285)) (node (node (lf 1006739467) (lf 6641602578033813061672) (lf 1006739467) (lf 1006739467)) (node (lf 4362543145) (lf 7674674279463350894614) (lf 4362543145) (lf 4362543145)) (lf 7047258181) (lf 1008913528579162128)) (node (node (lf 10182981059645083369476) (lf 8265096203806836424750) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 40136939708425) (lf 118759604404280) (lf 40136939708425) (lf 40136939708425)) (lf 17248936145) (lf 1008901984982138926)) (node (node (lf 1843393) (lf 118758262661156) (lf 1843393) (lf 1843393)) (node (lf 15101206729) (lf 1108019663248212084) (lf 15101206729) (lf 15101206729)) (lf 3260681) (lf 6715317483540607893520))) (node (node (node (lf 9463472261) (lf 7822284264148849655836) (lf 9463472261) (lf 9463472261)) (node (lf 11745411214) (lf 7674674273965792755724) (lf 11745411214) (lf 11745411214)) (lf 14832803997) (lf 3178857)) (node (node (lf 95118293082253) (lf 7527091329569755938856) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482909) (lf 8560036937906308562980) (lf 1482909) (lf 1482909)) (lf 7047274567) (lf 963859940924637212)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 972891882211803272) (lf 1071964470836248644) (lf 972891882211803272) (lf 972891882211803272)) (lf 7852433461) (lf 13087703092)) (node (node (lf 8412526040113757855906) (lf 6125057697579801018376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16309182611) (lf 3490077) (lf 7527028265980833103888))) (node (node (node (lf 1543626759) (lf 6420241643651337650206) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 1098997065730392076) (lf 1482805) (lf 1482805)) (lf 193520556818512) (lf 3449251)) (node (node (lf 9731956875) (lf 7084360466799689891884) (lf 9731956875) (lf 9731956875)) (node (lf 565315) (lf 8781587017975575740452) (lf 565315) (lf 565315)) (lf 15638257865) (lf 1008913529518686238)) (node (node (lf 1220745) (lf 9298113876334496874550) (lf 1220745) (lf 1220745)) (node (lf 100344237589254090412032012) (lf 1153052359644790852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 135805928128694) (lf 13087801408)) (node (node (lf 22542605918217) (lf 7674674271766769500168) (lf 22542605918217) (lf 22542605918217)) (lf 12618104422856248672326) (lf 3309863) (lf 8264952072126085890064)))) (node (node (node (node (lf 548871) (lf 6346391615862070296604) (lf 548871) (lf 548871)) (node (lf 128105521160359) (lf 8560226073697495678984) (lf 128105521160359) (lf 128105521160359)) (lf 778333) (lf 3260741)) (node (node (lf 9731907719) (lf 9298023791147809767454) (lf 9731907719) (lf 9731907719)) (node (lf 101167352037526) (lf 972885281584218132) (lf 101167352037526) (lf 101167352037526)) (lf 1876163) (lf 810727102260609040)) (node (node (lf 9731956877) (lf 138550008840236) (lf 9731956877) (lf 9731956877)) (node (lf 8412670172896167502018) (lf 118758396444710) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298226494919463764140) (lf 918841537910636588)) (node (node (lf 122056462221454) (lf 123158724870216) (lf 122056462221454) (lf 122056462221454)) (node (lf 130856783577230) (lf 140751985573968) (lf 130856783577230) (lf 130856783577230)) (lf 3187075) (lf 14362001475))) (node (node (node (lf 1335443) (lf 7822194192156302082076) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 972859992279531532) (lf 7315234829) (lf 7315234829)) (lf 6510321693) (lf 3391835)) (node (node (lf 111060205011083) (lf 8264916056523206393896) (lf 111060205011083) (lf 111060205011083)) (node (lf 12416639145) (lf 118757322702870) (lf 12416639145) (lf 12416639145)) (lf 7315693605) (lf 13087408144)) (node (node (lf 12147925125) (lf 123156980039726) (lf 12147925125) (lf 12147925125)) (node (lf 57729796874309) (lf 1044953873154637880) (lf 57729796874309) (lf 57729796874309)) (lf 17248886993) (lf 819754099167117364)) (node (node (lf 352291) (lf 630578719320277000) (lf 352291) (lf 352291)) (node (lf 1712273) (lf 1153056760107286632) (lf 1712273) (lf 1712273)) (lf 3244301) (lf 85771570872336))) (node (node (node (lf 10000375941) (lf 9298059818845317169180) (lf 10000375941) (lf 10000375941)) (node (lf 4362461229) (lf 7674728317161321299980) (lf 4362461229) (lf 4362461229)) (lf 1826911) (lf 3195245)) (node (node (lf 6346382602072256233604) (lf 9298023796645367906344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2072733) (lf 1153012775078117412) (lf 2072733) (lf 2072733)) (lf 7449927719) (lf 10469531676)) (node (node (lf 14429642887) (lf 8265096207105371308084) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 8707800059272789360708) (lf 1663051) (lf 1663051)) (lf 134705544077493) (lf 12215148598)) (node (node (lf 1368103) (lf 972867688592605192) (lf 1368103) (lf 1368103)) (lf 12544308438262509879316) (lf 3440927) (lf 6420241635954756255760))) (node (node (node (lf 4765048839) (lf 7895981169550786134046) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 7674674275065304383502) (lf 64325255864357) (lf 64325255864357)) (lf 17248821471) (lf 3375485)) (node (node (lf 10671480971) (lf 9297969755648862617644) (lf 10671480971) (lf 10671480971)) (node (lf 1614019) (lf 1044953871812460580) (lf 1614019) (lf 1614019)) (lf 15638012073) (lf 13087522846)) (node (node (lf 1515657) (lf 7822320312737077985344) (lf 1515657) (lf 1515657)) (node (lf 130306155323533) (lf 1098992666072973382) (lf 130306155323533) (lf 130306155323533)) (lf 7986913337) (lf 954875284275494988)) (node (node (lf 7046766631) (lf 7674728314962298044424) (lf 7046766631) (lf 7046766631)) (lf 999917878962176150) (lf 3211569) (lf 7379517363785671557136)))) (node (node (node (node (lf 1106053) (lf 7084261378811794538524) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 1044953869933412360) (lf 128104447385737) (lf 128104447385737)) (lf 104576584825608356753915930) (lf 3293511)) (node (node (lf 11342520453) (lf 112160789856286) (lf 11342520453) (lf 11342520453)) (node (lf 1515577) (lf 1153035863748902932) (lf 1515577) (lf 1515577)) (lf 1892515) (lf 918823943845543952)) (node (node (lf 14026940557) (lf 98967723868206) (lf 14026940557) (lf 14026940557)) (node (lf 8412670172895966150788) (lf 1062968270456193062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943791) (lf 1008913530458210348)) (node (node (lf 1581215) (lf 123158993305676) (lf 1581215) (lf 1581215)) (node (lf 44535388905489) (lf 1062977069904658536) (lf 44535388905489) (lf 44535388905489)) (lf 3416479) (lf 15033983072))) (node (node (node (lf 872488965) (lf 8264925057125391384604) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 972867688861040652) (lf 1433647) (lf 1433647)) (lf 6241755165) (lf 3318163)) (node (node (lf 42334217707533) (lf 8264925063722461151272) (lf 42334217707533) (lf 42334217707533)) (node (lf 516123) (lf 1062968269382451222) (lf 516123) (lf 516123)) (lf 16443580645) (lf 810737553593761820)) (node (node (lf 1237015) (lf 7822239241346715402292) (lf 1237015) (lf 1237015)) (node (lf 12101424440460528091144) (lf 140751985377336) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 140753462165712) (lf 918841538447507508)) (node (node (lf 29140078370853) (lf 9002641686692668473352) (lf 29140078370853) (lf 29140078370853)) (lf 15101206729) (lf 3195157) (lf 7084261372214724771856))) (node (node (node (lf 13221666949) (lf 9298113862040845713436) (lf 13221666949) (lf 13221666949)) (node (lf 4362461201) (lf 118756651614220) (lf 4362461201) (lf 4362461201)) (lf 15101321431) (lf 3244399)) (node (node (lf 7527046286980976582788) (lf 116559507521576) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362592287) (lf 1153022670682914852) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 783715955963707422)) (node (node (lf 118208171532423) (lf 123157382692916) (lf 118208171532423) (lf 118208171532423)) (node (lf 1925323) (lf 1153035866970128452) (lf 1925323) (lf 1925323)) (lf 1103514964915290292) (lf 954868685058244672)) (node (node (lf 100616656707719) (lf 6789149491433807593480) (lf 100616656707719) (lf 100616656707719)) (lf 9003002018649834406084) (lf 3227941) (lf 9297933711458680799248))) (node (node (node (lf 10134610055) (lf 8264925058224903012382) (lf 10134610055) (lf 10134610055)) (node (lf 16443154597) (lf 118756785831950) (lf 16443154597) (lf 16443154597)) (lf 17248821469) (lf 3473789)) (node (node (lf 11745353871) (lf 100067101294636) (lf 11745353871) (lf 11745353871)) (node (lf 46734412161093) (lf 140751985213476) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 819747502097350696)) (node (node (lf 972878684649324680) (lf 8265060184905422045248) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8117504253868195217548) (lf 129756868476998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 206716105818168) (lf 1135019267223158860)) (node (node (lf 3825541157) (lf 9002893888271801679880) (lf 3825541157) (lf 3825541157)) (lf 1108007568553951382) (lf 3424567) (lf 7822284257551779889168)))) (node (node (node (node (lf 1597573) (lf 6346436651858344083484) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 9003056017858387312648) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1827027) (lf 3457357)) (node (node (lf 110512261177481) (lf 117658348077086) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543159) (lf 7674584207470803320854) (lf 4362543159) (lf 4362543159)) (lf 1990819) (lf 954870333050617872)) (node (node (lf 14161191059) (lf 9298023799943902789678) (lf 14161191059) (lf 14161191059)) (node (lf 12027736550504384708614) (lf 1153049059096592422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040960233) (lf 11543273516)) (node (node (lf 1581213) (lf 138552693194836) (lf 1581213) (lf 1581213)) (node (lf 14027432137) (lf 140753059381352) (lf 14027432137) (lf 14027432137)) (lf 3383707) (lf 5829873768000938803216))) (node (node (node (lf 2483134469) (lf 8264961085922410414108) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 7674593209172499939340) (lf 3154436111) (lf 3154436111)) (lf 16980386013) (lf 3490145)) (node (node (lf 112709673787531) (lf 7822230227550390878248) (lf 112709673787531) (lf 112709673787531)) (node (lf 1581229) (lf 1153055655092715542) (lf 1581229) (lf 1581229)) (lf 15906676933) (lf 900809546141335580)) (node (node (lf 10256777044239291965458) (lf 7527136372163099492404) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 128106595131529) (lf 936856480001867844) (lf 128106595131529) (lf 128106595131529)) (lf 2007157) (lf 1008913530995081268)) (node (node (lf 99517413531813) (lf 7674485120582419595272) (lf 99517413531813) (lf 99517413531813)) (lf 16309199059) (lf 3375389) (lf 86871082516496))) (node (node (node (lf 1006706695) (lf 123155772080156) (lf 1006706695) (lf 1006706695)) (node (lf 4362412049) (lf 9076734909961325903884) (lf 4362412049) (lf 4362412049)) (lf 1826975) (lf 3482023)) (node (node (lf 25840603750407) (lf 138549740404776) (lf 25840603750407) (lf 25840603750407)) (node (lf 175926223028280) (lf 118758262226980) (lf 175926223028280) (lf 175926223028280)) (lf 16577781927) (lf 918841536971112478)) (node (node (lf 1237129) (lf 8265006136212335362102) (lf 1237129) (lf 1237129)) (node (lf 59928820162629) (lf 1098997069488488516) (lf 59928820162629) (lf 59928820162629)) (lf 135805995245751) (lf 1135012667535654947)) (node (node (lf 8486322024707295297670) (lf 8707610875103090622472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9003002017000365523092) (lf 3162407) (lf 9297942718657935556624))) (node (node (node (lf 22541129293831) (lf 9297969747952281223198) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339772698647) (lf 1108004265119367182) (lf 31339772698647) (lf 31339772698647)) (lf 9445746397716005191888) (lf 734172510832263184)) (node (node (lf 1140973581) (lf 105564659515436) (lf 1140973581) (lf 1140973581)) (node (lf 97926681115943859833552900) (lf 972878685722312742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726093) (lf 1134999476013858856)) (node (node (lf 1279072873654468628) (lf 9298113881832055013440) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8707854109071898083468) (lf 17181638726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2072701) (lf 1008922877850550356)) (node (node (lf 57728185999397) (lf 118756383178760) (lf 57728185999397) (lf 57728185999397)) (lf 123709622509769) (lf 3522875) (lf 109960827043856))))) (node (node (node (node (node (lf 548869) (lf 123154966773776) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 1107960283043250184) (lf 92919941079177) (lf 92919941079177)) (lf 14564368585) (lf 3522881)) (node (node (lf 9740205152082650513412) (lf 7527136360068471586846) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107859607) (lf 7674674278363839266836) (lf 101717107859607) (lf 101717107859607)) (lf 106994141370981130044981282) (lf 783715955024183312)) (node (node (lf 5435957261) (lf 8265105209906579554348) (lf 5435957261) (lf 5435957261)) (node (lf 125907571875973) (lf 7674728331454972461094) (lf 125907571875973) (lf 125907571875973)) (lf 16980484269) (lf 819749701120606252)) (node (node (lf 10551960982613777399830) (lf 138551351017536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 122059750981774) (lf 1071975472529522768) (lf 122059750981774) (lf 122059750981774)) (lf 17249050849) (lf 1008923977362178134))) (node (node (node (lf 1204363) (lf 92369446043676) (lf 1204363) (lf 1204363)) (node (lf 3020251149) (lf 7674512144379207122956) (lf 3020251149) (lf 3020251149)) (lf 6510321749) (lf 3359063)) (node (node (lf 9597722763) (lf 6715389554328785485864) (lf 9597722763) (lf 9597722763)) (node (lf 11511056563710617616424) (lf 972878684648570902) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 7047258149) (lf 1134996725959720976)) (node (node (lf 12147925139) (lf 116559910174766) (lf 12147925139) (lf 12147925139)) (node (lf 57729796874311) (lf 972891881070002232) (lf 57729796874311) (lf 57729796874311)) (lf 17248919785) (lf 1135002774548742190)) (node (node (lf 1008911880251736208) (lf 5239505895649074839560) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1712329) (lf 140753864687732) (lf 1712329) (lf 1712329)) (lf 3293449) (lf 7084252365015470014480))) (node (node (node (lf 10000343173) (lf 8265006121918684200988) (lf 10000343173) (lf 10000343173)) (node (lf 15973343398) (lf 972878683977482252) (lf 15973343398) (lf 15973343398)) (lf 16980353229) (lf 3211625)) (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (node (lf 2072757) (lf 8707610890496253411364) (lf 2072757) (lf 2072757)) (lf 7047274535) (lf 1008895937198424092)) (node (node (lf 10671546503) (lf 7822320306140008218676) (lf 10671546503) (lf 10671546503)) (node (lf 1044949476249731208) (lf 140750642266180) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68727329169461) (lf 864791194952532022)) (node (node (lf 8412490009117514285188) (lf 6789140484234552836104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1744981) (lf 3522845) (lf 8264898028930557345808))) (node (node (node (lf 2617368583) (lf 6641602572536254922782) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 1108004264985149452) (lf 31339638579221) (lf 31339638579221)) (lf 193520556802128) (lf 3539321)) (node (node (lf 9731956871) (lf 7527082324569524437036) (lf 9731956871) (lf 9731956871)) (node (lf 581699) (lf 9002947946860493013028) (lf 581699) (lf 581699)) (lf 15638257833) (lf 1134996726899245086)) (node (node (lf 1515669) (lf 117659958689846) (lf 1515669) (lf 1515669)) (node (lf 100344827939109294114947084) (lf 1153055658179723332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1112522164304265398) (lf 1135017068199903304)) (node (node (lf 57727112241189) (lf 8707691939896383438856) (lf 57727112241189) (lf 57727112241189)) (lf 135804250415315) (lf 3326247) (lf 9297969740255699828752)))) (node (node (node (node (lf 548875) (lf 6420178592157042720796) (lf 548875) (lf 548875)) (node (lf 128104447402121) (lf 9002947931467330224136) (lf 128104447402121) (lf 128104447402121)) (lf 778323) (lf 3342661)) (node (node (lf 11342520455) (lf 105563719991326) (lf 11342520455) (lf 11342520455)) (node (lf 135252279746726) (lf 118757188485140) (lf 135252279746726) (lf 135252279746726)) (lf 1876131) (lf 878300893047848976)) (node (node (lf 9731956873) (lf 7822230230848925761582) (lf 9731956873) (lf 9731956873)) (node (lf 7822338331541218279556) (lf 972891879862042662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 201218077835366) (lf 954857689941966892)) (node (node (lf 1302685) (lf 138551887888456) (lf 1302685) (lf 1302685)) (node (lf 130856783528078) (lf 1153049061915164752) (lf 130856783528078) (lf 130856783528078)) (lf 3195139) (lf 14362894422))) (node (node (node (lf 1597587) (lf 9297933718055750565916) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 8707538819708075819020) (lf 59926403915789) (lf 59926403915789)) (lf 8389369941) (lf 3473755)) (node (node (lf 1155085) (lf 9297933724652820332584) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 972891878788300822) (lf 12416622761) (lf 12416622761)) (lf 7852564549) (lf 734173611149213724)) (node (node (lf 14295408773) (lf 138550143057966) (lf 14295408773) (lf 14295408773)) (node (lf 44535120437257) (lf 1062968271664152632) (lf 44535120437257) (lf 44535120437257)) (lf 140753462198504) (lf 864790095440904244)) (node (node (lf 417827) (lf 7674476113383164837896) (lf 417827) (lf 417827)) (node (lf 14027432137) (lf 1153056760912593012) (lf 14027432137) (lf 14027432137)) (lf 3293453) (lf 6346391609265000529936))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (node (lf 3154485265) (lf 972885281047347212) (lf 3154485265) (lf 3154485265)) (lf 6510338135) (lf 3244397)) (node (node (lf 7526974222789667537028) (lf 105564391079976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1135012671294636188) (lf 7674674287159932289060) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 7986798663) (lf 13087506460)) (node (node (lf 14429905047) (lf 116560312827956) (lf 14429905047) (lf 14429905047)) (node (lf 1679563) (lf 8781587035567761784900) (lf 1679563) (lf 1679563)) (lf 1135041812513980628) (lf 13087719478)) (node (node (lf 88859811084653856798556166) (lf 8707601867903835865096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119311307530437) (lf 3522847) (lf 7084324422609508073488))) (node (node (node (lf 9597689991) (lf 9297933719155262193694) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 972878684111699982) (lf 64325255864341) (lf 64325255864341)) (lf 123709890961617) (lf 3391869)) (node (node (lf 11745222795) (lf 98967589650476) (lf 11745222795) (lf 11745222795)) (node (lf 1663171) (lf 1062968270321975332) (lf 1663171) (lf 1663171)) (lf 1049465172316979368) (lf 774711505823563816)) (node (node (lf 1777801) (lf 9298059838636526469184) (lf 1777801) (lf 1777801)) (node (lf 121509793800333) (lf 1107999865461932102) (lf 121509793800333) (lf 121509793800333)) (lf 7986815033) (lf 963882476215304259)) (node (node (lf 31338833174537) (lf 972885280778911752) (lf 31338833174537) (lf 31338833174537)) (lf 9076798002144061571222) (lf 3309873) (lf 7822239221555506102288)))) (node (node (node (node (lf 1138821) (lf 7822131141761518780444) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1098997065461956616) (lf 128105521160329) (lf 128105521160329)) (lf 1827037) (lf 3342663)) (node (node (lf 13490004101) (lf 9298113863140357341214) (lf 13490004101) (lf 13490004101)) (node (lf 35737953558581) (lf 1044953870738718740) (lf 35737953558581) (lf 35737953558581)) (lf 1990891) (lf 918841536031588368)) (node (node (lf 14026940553) (lf 7379517380278345973806) (lf 14026940553) (lf 14026940553)) (node (lf 12027664485213765386246) (lf 1098997067475222566) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1958119) (lf 1135001672419213347)) (node (node (lf 1843359) (lf 138552156323916) (lf 1843359) (lf 1843359)) (node (lf 53331750395921) (lf 1071984269159415912) (lf 53331750395921) (lf 53331750395921)) (lf 3449251) (lf 16912769148))) (node (node (node (lf 1409359877) (lf 95667980976156) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 8707601870102859120652) (lf 3154468903) (lf 3154468903)) (lf 8389369885) (lf 3375457)) (node (node (lf 42334217805837) (lf 95668786282536) (lf 42334217805837) (lf 42334217805837)) (node (lf 1007679) (lf 1098997066401480726) (lf 1007679) (lf 1007679)) (lf 15638241477) (lf 810733699330375708)) (node (node (lf 47830836371475) (lf 8264961099116549947444) (lf 47830836371475) (lf 47830836371475)) (node (lf 114912455598217) (lf 1153049060304551992) (lf 114912455598217) (lf 114912455598217)) (lf 140753327947984) (lf 954862087988478004)) (node (node (lf 88253503491431971867082756) (lf 9076428662987640897544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14027399313) (lf 3277077) (lf 7379409277394614468624))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (node (lf 4362444841) (lf 972891878117212172) (lf 4362444841) (lf 4362444841)) (lf 1843423) (lf 3285391)) (node (node (lf 1171471) (lf 117659019165736) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 7674728330355460833316) (lf 4228309023) (lf 4228309023)) (lf 15638257831) (lf 810737553727979550)) (node (node (lf 118209782210711) (lf 138550545711156) (lf 118209782210711) (lf 118209782210711)) (node (lf 1663115) (lf 1044953873959944260) (lf 1663115) (lf 1663115)) (lf 1135041811574325428) (lf 963875884313002048)) (node (node (lf 6715398561535624495238) (lf 747672309632122888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8117540287063797563540) (lf 3260709) (lf 94567664025616))) (node (node (node (lf 11208351879) (lf 95668115193886) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 972891878251429902) (lf 134702322458773) (lf 134702322458773)) (lf 15101272273) (lf 3506557)) (node (node (lf 6420178585566483398790) (lf 7822284272944942678060) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 42336097181701) (lf 1153049058962374692) (lf 42336097181701) (lf 42336097181701)) (lf 68726792233005) (lf 918841537642201128)) (node (node (lf 237595) (lf 9298077853035035983936) (lf 237595) (lf 237595)) (node (lf 8707800064226900869260) (lf 130856380121158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 206716105719864) (lf 13690830915)) (node (node (lf 2751766537) (lf 9076680864566774104072) (lf 2751766537) (lf 2751766537)) (lf 123709622509781) (lf 3211577) (lf 8265006115321614434320)))) (node (node (node (node (lf 1138823) (lf 7084306414808068325404) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 1153049057083326472) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1827019) (lf 3244369)) (node (node (lf 13490266249) (lf 123155906297886) (lf 13490266249) (lf 13490266249)) (node (lf 3825655849) (lf 972867689532129302) (lf 3825655849) (lf 3825655849)) (lf 8929278100447367282850) (lf 963859940119330832)) (node (node (lf 115458788458643) (lf 105564793733166) (lf 115458788458643) (lf 115458788458643)) (node (lf 1646665) (lf 7674728341350577111096) (lf 1646665) (lf 1646665)) (lf 17248936173) (lf 13087637548)) (node (node (lf 1843357) (lf 123159664394326) (lf 1843357) (lf 1843357)) (node (lf 15101206733) (lf 1099008065946943596) (lf 15101206733) (lf 15101206733)) (lf 3178761) (lf 6198808649475800924176))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 8707610877302113878028) (lf 7449468967) (lf 7449468967)) (lf 15101304989) (lf 3514795)) (node (node (lf 112710479093899) (lf 8264952085320225423400) (lf 112710479093899) (lf 112710479093899)) (node (lf 1581213) (lf 6789149506826970382372) (lf 1581213) (lf 1581213)) (lf 15906676901) (lf 918820090991370268)) (node (node (lf 10256777044238822162438) (lf 7822284277342989189172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 128107668971721) (lf 118760409710660) (lf 128107668971721) (lf 128107668971721)) (lf 8389566579) (lf 1135006073083625524)) (node (node (lf 125905692598437) (lf 972855593964519432) (lf 125905692598437) (lf 125905692598437)) (lf 14295916691) (lf 3391773) (lf 6346436645261274316816))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (node (lf 1369119578441187344) (lf 1153035863212032012) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 1843297) (lf 3252619)) (node (node (lf 9961448981879765196810) (lf 7084333445201925619756) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1581241) (lf 972891879727824932) (lf 1581241) (lf 1581241)) (lf 1908841) (lf 954852741804097566)) (node (node (lf 1515671) (lf 9298023804341949300790) (lf 1515671) (lf 1515671)) (node (lf 44535388872717) (lf 1108004268743245892) (lf 44535388872717) (lf 44535388872717)) (lf 135805189939383) (lf 1135012670153392192)) (node (node (lf 1384489) (lf 9002758780282980319240) (lf 1384489) (lf 1384489)) (lf 9003002018649834291348) (lf 3211559) (lf 95667175669776))) (node (node (node (lf 40134926016521) (lf 98966650126366) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424767508519) (lf 140751985033230) (lf 65424767508519) (lf 65424767508519)) (lf 843877) (lf 734173610343907344)) (node (node (lf 44531361898509) (lf 109962706092076) (lf 44531361898509) (lf 44531361898509)) (node (lf 117111747322053) (lf 8560118003799113007142) (lf 117111747322053) (lf 117111747322053)) (lf 15906726061) (lf 11275624488)) (node (node (lf 1279072873654468620) (lf 116561118134336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14027415695) (lf 140753058463814) (lf 14027415695) (lf 14027415695)) (lf 1711436586065756252) (lf 1135023665269669972)) (node (node (lf 57727112224777) (lf 1044909887320539144) (lf 57727112224777) (lf 57727112224777)) (lf 15101272279) (lf 3350935) (lf 112159850332176))))) (node (node (node (node (node (lf 90119) (lf 138548129792016) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 140746615734280) (lf 128104447402149) (lf 128104447402149)) (lf 15101272265) (lf 3547567)) (node (node (lf 9740205152083120300038) (lf 7822284265248361283614) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 135802102669479) (lf 972878684514353172) (lf 135802102669479) (lf 135802102669479)) (lf 1892581) (lf 810727101253836816)) (node (node (lf 5435957257) (lf 117659287601196) (lf 5435957257) (lf 5435957257)) (node (lf 125908377247941) (lf 972885282792177702) (lf 125908377247941) (lf 125908377247941)) (lf 15906480301) (lf 900814494413422636)) (node (node (lf 10551960982613777399822) (lf 9298077857433082495048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130855844003982) (lf 1098997070293794896) (lf 130855844003982) (lf 130855844003982)) (lf 141304157438144) (lf 1135024764781297750))) (node (node (node (lf 1335435) (lf 6420241642551826022428) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 8707529812508821061644) (lf 3020201997) (lf 3020201997)) (lf 6510321741) (lf 3408215)) (node (node (lf 13624254603) (lf 7084324435803647606824) (lf 13624254603) (lf 13624254603)) (node (lf 12416639157) (lf 7674728322658879438870) (lf 12416639157) (lf 12416639157)) (lf 7852630117) (lf 10939924496)) (node (node (lf 14295408787) (lf 8265105211006091182126) (lf 14295408787) (lf 14295408787)) (node (lf 44535120453641) (lf 8707800052675719594040) (lf 44535120453641) (lf 44535120453641)) (lf 15906709713) (lf 11677491246)) (node (node (lf 303139) (lf 6789032397843495747592) (lf 303139) (lf 303139)) (node (lf 14027399313) (lf 140753998905462) (lf 14027399313) (lf 14027399313)) (lf 3326217) (lf 7822122127965194256400))) (node (node (node (lf 11074084997) (lf 9298023790048298139676) (lf 11074084997) (lf 11074084997)) (node (lf 15973343374) (lf 8707691942095406694412) (lf 15973343374) (lf 15973343374)) (lf 14832738461) (lf 3309929)) (node (node (lf 112711552868493) (lf 7822284270745919422504) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417373) (lf 8781397866791225835556) (lf 1417373) (lf 1417373)) (lf 7986864231) (lf 1134996726765027356)) (node (node (lf 12282224791) (lf 109963242962996) (lf 12282224791) (lf 12282224791)) (node (lf 1044953874766045320) (lf 972891881875308612) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 134706483601589) (lf 954863187500105782)) (node (node (lf 8412526037914533249156) (lf 738665110377365512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 64327135043605) (lf 3359007) (lf 9297915697060171284496))) (node (node (node (lf 2617434119) (lf 7084324430306089467934) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864371) (lf 6125057700878335901710) (lf 64325255864371) (lf 64325255864371)) (lf 15101321433) (lf 3187075)) (node (node (lf 10671497359) (lf 7822230229749414133804) (lf 10671497359) (lf 10671497359)) (node (lf 614467) (lf 9076734923155465437220) (lf 614467) (lf 614467)) (lf 15638241481) (lf 10940039198)) (node (node (lf 1777813) (lf 123157516910646) (lf 1777813) (lf 1777813)) (node (lf 130305886871749) (lf 118761215098950) (lf 130305886871749) (lf 130305886871749)) (lf 135805122822326) (lf 13422362691)) (node (node (lf 3825541159) (lf 9002839845076273135624) (lf 3825541159) (lf 3825541159)) (lf 135804116164759) (lf 3260715) (lf 98965710602256)))) (node (node (node (node (lf 548883) (lf 6641539521041959993372) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 9076734907762302648328) (lf 101716168319113) (lf 101716168319113)) (lf 778315) (lf 3162439)) (node (node (lf 13490004103) (lf 109961766567966) (lf 13490004103) (lf 13490004103)) (node (lf 135252279746710) (lf 972891878654083092) (lf 135252279746710) (lf 135252279746710)) (lf 1990887) (lf 819744752043212816)) (node (node (lf 114908697059465) (lf 8264952088618760306734) (lf 114908697059465) (lf 114908697059465)) (node (lf 8412634141899923931268) (lf 1153035864956862502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1648378493627318318) (lf 963864884029186092)) (node (node (lf 12953313437) (lf 9298113888429124780108) (lf 12953313437) (lf 12953313437)) (node (lf 1712209) (lf 1153055658985029712) (lf 1712209) (lf 1712209)) (lf 3260675) (lf 1135030262339436640))) (node (node (node (lf 7158066364012550996100) (lf 94568469331996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 6125057699778824273932) (lf 130303739076749) (lf 130303739076749)) (lf 6241820701) (lf 3490139)) (node (node (lf 24740957921293) (lf 94569274638376) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953526441) (lf 9002947939163911618582) (lf 12953526441) (lf 12953526441)) (lf 6778560549) (lf 756694358065217564)) (node (node (lf 14295670933) (lf 7379517383576880857140) (lf 14295670933) (lf 14295670933)) (node (lf 57729259970569) (lf 1098997068683182136) (lf 57729259970569) (lf 57729259970569)) (lf 130857723298000) (lf 900818892459933748)) (node (node (lf 1351843) (lf 972854494452875272) (lf 1351843) (lf 1351843)) (lf 114912724066449) (lf 3162383) (lf 6420178585559972954128))) (node (node (node (lf 13221601413) (lf 7822338307344378200092) (lf 13221601413) (lf 13221601413)) (node (lf 4362461225) (lf 9002893890470824935436) (lf 4362461225) (lf 4362461225)) (lf 6510338079) (lf 3162479)) (node (node (lf 7527046280383705464964) (lf 8265096200508301541416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362592311) (lf 8560118002699601379364) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 756694358199435294)) (node (node (lf 118208171532435) (lf 8265105214304626065460) (lf 118208171532435) (lf 118208171532435)) (node (lf 15772262603) (lf 9002947964452679057476) (lf 15772262603) (lf 15772262603)) (lf 1135041812513980596) (lf 918839882200645667)) (node (node (lf 88859811120682653817520134) (lf 9002749773083725561864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 134704738771141) (lf 3178789) (lf 7822194185559232315408))) (node (node (node (lf 10134560903) (lf 94568603549726) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 7674728318260832927758) (lf 64324987297813) (lf 64324987297813)) (lf 15101305049) (lf 3416479)) (node (node (lf 10671480967) (lf 7084369473998944649260) (lf 10671480967) (lf 10671480967)) (node (lf 1728707) (lf 1098997067341004836) (lf 1728707) (lf 1728707)) (lf 7449976939) (lf 783718705078321192)) (node (node (lf 1777849) (lf 109964048269376) (lf 1777849) (lf 1777849)) (node (lf 130305886822541) (lf 140751447654470) (lf 130305886822541) (lf 130305886822541)) (lf 7852597305) (lf 1008918477656555596)) (node (node (lf 57728185999399) (lf 8560172030501967134728) (lf 57728185999399) (lf 57728185999399)) (lf 1108004270019068054) (lf 3162419) (lf 8264961079325340647440)))) (node (node (node (node (lf 1204357) (lf 9297870667660967264284) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 1108004264716713992) (lf 828755251310133384) (lf 828755251310133384)) (lf 1810643) (lf 3457353)) (node (node (lf 11342585993) (lf 116558836432926) (lf 11342585993) (lf 11342585993)) (node (lf 31339772813353) (lf 1098997066267262996) (lf 31339772813353) (lf 31339772813353)) (lf 1925315) (lf 954842291477176336)) (node (node (lf 936828446616682632) (lf 100067235512366) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12027736542807803314182) (lf 1108004266729979942) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911023) (lf 1135001675037114412)) (node (node (lf 15100797073) (lf 9298167936022699835476) (lf 15100797073) (lf 15100797073)) (node (lf 53331750363153) (lf 1099005866923688040) (lf 53331750363153) (lf 53331750363153)) (lf 3514795) (lf 16912449603))) (node (node (node (lf 4630585349) (lf 9297969746852769595420) (lf 4630585349) (lf 4630585349)) (node (lf 3154468879) (lf 9002749775282748817420) (lf 3154468879) (lf 3154468879)) (lf 15101305045) (lf 3408225)) (node (node (lf 81000833945388945089052676) (lf 6715425583125804515368) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11585104751532353863706) (lf 1108004265656238102) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 15638241445) (lf 819744752848519196)) (node (node (lf 47832447049751) (lf 9297978767246163886132) (lf 47832447049751) (lf 47832447049751)) (node (lf 128107668906181) (lf 1153055657374416952) (lf 128107668906181) (lf 128107668906181)) (lf 16577896691) (lf 963869282075697204)) (node (node (lf 88255274378863047984037892) (lf 1152998479547695112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5839167571) (lf 3162391) (lf 7822131135164449013776))) (node (node (node (lf 7231862348606289805445) (lf 8265105201110486532124) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020234769) (lf 8707800028486463782924) (lf 3020234769) (lf 3020234769)) (lf 1827031) (lf 3309935)) (node (node (lf 25840603766799) (lf 9298167911833444024360) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 972885282657959972) (lf 4228243487) (lf 4228243487)) (lf 16577847527) (lf 819744752982736926)) (node (node (lf 7896026205551422750854) (lf 7379562420672666271798) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15772246155) (lf 1062968272469459012) (lf 15772246155) (lf 15772246155)) (lf 2023543) (lf 963875879145463872)) (node (node (lf 8486285992611741450374) (lf 7674593206973476683784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9003002018649834406036) (lf 3309861) (lf 7084333429808762830864))) (node (node (node (lf 11208417415) (lf 7084360459103108497438) (lf 11208417415) (lf 11208417415)) (node (lf 1098979476296204436) (lf 1153035863346249742) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 17248821465) (lf 3539325)) (node (node (lf 1187857) (lf 8265006130714777223212) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 1153055656032239652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13429720636300764741676) (lf 1008898686447255592)) (node (node (lf 253979) (lf 112163071557696) (lf 253979) (lf 253979)) (node (lf 8707854109071898132620) (lf 134154915053638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 206715971502136) (lf 13691805772)) (node (node (lf 7046766629) (lf 1153029265873731592) (lf 7046766629) (lf 7046766629)) (lf 119311441764553) (lf 3359035) (lf 9298023783451228373008)))) (node (node (node (node (lf 1204359) (lf 7527028272577902870556) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 1153055654153191432) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1728715) (lf 3391829)) (node (node (lf 7379454313395251101828) (lf 138549069316126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543157) (lf 8707601875600417259542) (lf 4362543157) (lf 4362543157)) (lf 1876069) (lf 963877532305375248)) (node (node (lf 1220629) (lf 7527172397661583638574) (lf 1220629) (lf 1220629)) (node (lf 44535120453701) (lf 972885284000137272) (lf 44535120453701) (lf 44535120453701)) (lf 17248936169) (lf 918829992434565166)) (node (node (lf 1581201) (lf 138552827412566) (lf 1581201) (lf 1581201)) (node (lf 1712333) (lf 140753327816812) (lf 1712333) (lf 1712333)) (lf 3211529) (lf 6346382602065745772560))) (node (node (node (lf 4630683653) (lf 7379562406379015110684) (lf 4630683653) (lf 4630683653)) (node (lf 7449468943) (lf 7231952416195958210572) (lf 7449468943) (lf 7449468943)) (lf 14832804045) (lf 3539297)) (node (node (lf 112711552835723) (lf 9297969753449839362088) (lf 112711552835723) (lf 112711552835723)) (node (lf 2072769) (lf 7674593222366639472676) (lf 2072769) (lf 2072769)) (lf 16443547845) (lf 954852741669879836)) (node (node (lf 10256777044239291965446) (lf 8265006135112823734324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 128107132035209) (lf 1044942872669372484) (lf 128107132035209) (lf 128107132035209)) (lf 8389566549) (lf 12080930868)) (node (node (lf 99517145063557) (lf 1152999579059339272) (lf 99517145063557) (lf 99517145063557)) (lf 16309215443) (lf 3440925) (lf 6420223621556246741008))) (node (node (node (lf 2617319431) (lf 7895963155152276619294) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 1044953870201847820) (lf 3691421747) (lf 3691421747)) (lf 193520556818524) (lf 3408249)) (node (node (lf 9961448981879765196806) (lf 8264925065921484406828) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 2105537) (lf 8560226089090658467876) (lf 2105537) (lf 2105537)) (lf 7047028777) (lf 963859941058854942)) (node (node (lf 1777815) (lf 105565330604086) (lf 1777815) (lf 1777815)) (node (lf 59928820162573) (lf 140751985475652) (lf 59928820162573) (lf 59928820162573)) (lf 135805928259798) (lf 12886237248)) (node (node (lf 2751782949) (lf 1153012773199069192) (lf 2751782949) (lf 2751782949)) (lf 1761367) (lf 3227943) (lf 6715425569931664982032))) (node (node (node (lf 9740061023700435124228) (lf 7527091324072197799966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424767508503) (lf 972859992816402452) (lf 65424767508503) (lf 65424767508503)) (lf 827459) (lf 756694357259911184)) (node (node (lf 1140973577) (lf 112161729380396) (lf 1140973577) (lf 1140973577)) (node (lf 125907840344261) (lf 8707691956389057855526) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941) (lf 13087604776)) (node (node (lf 10537312397) (lf 117660629778496) (lf 10537312397) (lf 10537312397)) (node (lf 16040730767) (lf 140753998102598) (lf 16040730767) (lf 16040730767)) (lf 1711436586065690716) (lf 14227767363)) (node (node (lf 3825541129) (lf 1062924286098456584) (lf 3825541129) (lf 3825541129)) (lf 14564384969) (lf 3375425) (lf 9298113855443775946768))))))
set_option maxRecDepth 524288 in
private def p18681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe218ac1ed099e300a041c08315b900de03a80368107077454d89c9159a016462380850b4a18cc2f181d3157e01d453480ff02ce020a0e9c27b1895020e02c8a9b05ca07744e48c47010a169c2fe861518462b9c2d286330bc6167c33485b30c122b340108023150204640418123078a0c540ee805907be10240ca81a10f6a04dc3f58c4b03a62afa041c4d3188e0b94131826d15ca12cc29b8c490a9e127427c8082879b0f6420b83dc8007000c61f89c886db08ac570436985d60c42105c41f083a0fa20c4c5e90bb5046e26a820d0676195a018c6670b6d000e56f800315b200c40ee806103fe07a407f8acd157e29a40d884d503b20a1c08d8ae680632b640188add00c211f46238c3281130d341c4407b89de13da018c03100f602220bfc119027901ee26a81b1006207740ec807b03fe03fc5668a69050e2b9c56c811b89aa06c40ee81d704822b8c263823318a21334570861309de082a018c03115b100de07f8a68806301841e68ae700622afc08d8a9b186e00da08dc2e50502308c6258c390c2500de1e68ae700c2309c2664031879a2b9c0d8806101ee03fc0818a6914620294266860f0cce167462a8031006e00d456a8a8105d6129c0bf802f06da0da408d8421031230bc6064c5580c20212266c4cd180d31060818a31006e00d456a8a8106de129a1e6cc51079930f61b6836908410f3656c83cd15b930ee22b842087e316e432a83f0879b0f3455f805f1882311c0424c099812309e61e860e95d30f1c57243cd95b206c457084d300c20f340eb8ae9010a311c56e4ae98466169c2fe865901fe29a41208ae309de132428744a7809603dc07f8c2714d10f3607b80ff020629a451883cd15b911fe0bf804b01990d3e05281b105d6013c1878311005e0db41b483bd069d0f3657484e909d60f3456a8c4700c2147c23b8ae3099230ea1e6c2eb009e0c3c188836d06d20f341a7c42108ae062460681d10ac5020e57084a915aa129c572849f08fe11f456e806105d6311c19b83cf01060c4414285a70032013c2fe861506320f7c204843906ee0d3c6158ae718462fee0af8a9a80072b7c0018bfa98a706c40ec4657896a13b2105c50f0c66195a001cad903fe2b340ee8003011307a455f400380c20b940d884d50416076454d8279050e2b9c61183e10c1e184433386550b3a16e404080030279021e0438001011131161758c44989314dc6244c4d878e3132628c52515d1313e2de85c8989b059c5404bfb95b22b745fd8ade988b014c6224c498aa60f141e78c48989706a426781ce98930be456a4bfb97f61324621cc4315c52fee5fd8c47806200dc01a8a8115aa0f4417584b5188b0cdc1884c03835209ec60180869887147c5744c418b4e17f430a8c08987f05b456e4c339866021261ec6670b3a021261dc08505c6167c2d386690bfa182430a82f906320f141ef8408987318cc2f14c37806a05645404c35847a073224ac4950a9930ce2d385fd0c2a301a618c26d024530be07b80ff14d2302c1208c1106d20e0c15d845503490fc6172861106290fbe1f7841b07e130b61fc83b907d930ae29b84bf093930a66118c25984a04f2320c2eb0c81309e0bf8c0a984b30743084c23899a0f8418c4567808604242b34c21896613b260fc06301460042069c1a701a517860d4811904f6073c09e85e1183b19542dc4c1b88ae0fa260cc12908860f5a60bc1af009a07022aac34d070915462aa84890aa130562a0854312f502a61c58383015203d2609c4c10391304605280ca981f14dc2a7422d8a6e12fc2a741b7834e00ec11681b6981b029407a4567814a033a2b1c563091e159a331c2eb086e10e418945fb856e181c2fd45f38cc617ca605c0a501992fee0308bfa9813133c603c2e5062d2e8e5d1856f166130162b58b2a9807073c600c5990b392ffe22a8384936b041408389b497fb2ff43f2853f0fc12ff62a085430ffd17a633385e897f70b9418b80830c1e19b6333859c8cc30f2433886218cc618822c9c66d0b2618dc22f45958b2a198217bc2e305ed2fe6333860e97ef069c0db40d384d2129401e81b881a3034400a80d297eb10fc17e837297e713d42bf4bf180a60c32142c4b50615082e0d88285041607625f7c4a5036d2fb622e81a497d710fc1bb45f58ba217d25f4c2eb035e01540174be7887e1082327c6670c9d2f9615c81a48bb3130402a830e8ba319a42e845658a6e15922c8c5910bb1171e21c834d073a0dca096c12d0b8d166e2e3859b0c6a11825f1c4db03b12f860d881da97bf03cc123412d8cf218d2093c127025a00ba5eec43f07a92f6e5e984608b5719742d545b58b6a048a5ecc6550b69193632e864c97af14dc2a646258c6a19e43124bd58b7a18da5e9cbb30c6d17c62f8888d179f066c40c45f183262f3a2dfc5f10cc616fa5e8c19312ed2f3e0c688488c8b18243348644979b121c2b04bcb8b2e19d25e4c4d70ac12f1e1a88420976f15e45db4bc58af210d45e1c5410af92f065dc82da977f18042dec66f0b792ef617682ef08412eee0ba843502f52ee65d98600922b0b441678914976f10d42be4641897e0c42302c5cf0b33199c2ed458b8b321812242c58b0c8212125dac3b907ad2ece337866c976317fc2e1c6790b8d165e2cb85c2975f05d4215817a88cb05dc22782d30309118e232840b08c5) (ReplayFast.packedGroup 6 0x19162a88ba489fb140427e849c8c7b19dc2e045458a8a15f231dc4bb06d117ce20f83768b9717cc2e546238b46188a319c58b0cc918c61dc83ea8ae7150c2b9462f8a7e15044a2462d881a0f22315c42d0c5314fc2be45c18a7e2eda2c6c3630b1a17021b2c6730b1a0d9230fc1d10485137e26f8a1c8b43011c0e241b983e606e2120c075048106d613481b4898313042d044d98982015426c44a5894a06e230ec4c100aa0c4a307c60105b5168602a8368840f081c3074079899601e227bc4f70b410bde17b864509c106e601d822717ed00fe01f82690371019e033827b039d186e0978bb48c33050c08e4617877230ea309c43f062d183e25b84d9838e0b040e2437b898207120e0c04703810dd61ba841906f5090612084d917c117962f28a9c81bf117c24f863681bb136c0eb400781be001c06e460b847e143a304c34d06e1181e0b683408b6716cc1ec45fd886e0f522fcc5190a6117de22d818a8bdf08ec0d445ed809217a625a830e8bcf146413f45e587c22bc2053c0a7019917662ec8acf03d62af22f1c3d5083e0dca2f0c4a309c1176e20d841f0709176610081e71585173626c81d68b8b2b6c18f8ad68b6710542d945b988aa15522dbcbd9002116d627781688b6710641c245af8856117a0e9c06b03a516b62b48c048b53069c5f745818af22fca0bdc17502f5060e0bb8182830f05dc0c343198af216020dac1a7036906e60d381b882fb05d40be42fb85c60bea0c2c177030907361728318835306a40e645a78af22f0a2bec5790af90c6e172831a8aff15e42bf45a58c0e17322d1c6070b89129e31e84a68b3f18f431d459d8c66184a2c7c6330b59163632d861a8b13196c30b449f8cde127a15bc66f056d13e63378618898f19e426344f78cba1872130c66704c110263338408882718c420944cd8c5a104a263c6290825129e3178412893f18ac20942b78bf20ada130c5ef04c108862f382208023163c00844098b1200421eec1af182506de25581b681a707ec06943d185d62fc2142c2eb0509075e0d881d6839306bc0e441c7835e071a0e1c1af038507160d781c483ab06c40ea430d85d60c32189c2eb062507060d781c0861f0bac187430b85d60c2a144c07705110f3e17585d887170ee41f44141828200ba1c3c5190a5d0db628c8532869f17f42f24317869a0dda18ac4d70abd000e0018adc851306c41448be2800705b40014311869a0e0a17cc66f0c3d073e0d481ce8407130c60341718a6e158209cc0ed005d01e60d48c3480072b644e4806100060ca426182e500f20c5a042c66d0b5d01e600183290986080c309860f0c66199c323859d010a021c6208ae10942138202cc0670bc100de21f83d6800701e44e4800302e22b72001cad9006e01e44e48071157e133c0378a9b00b20b9456f8acd03ce074c2f285fd0c2a000c2698138800700dc02c8ad900f227240378a9b00e22afc56681e703a617942fe865900da29a411d84cf011a000c18e8adf09da12c45708c43016f13bc287407995ba05bc03c40838cd2192a03ccacd15b22b7401b805900f201dc03a8a9b010602dc573427f870e10741c5403785f200da0edc65d0ca5076611584a906c201ea0c4c18904b900de56e803715b105a628781618bca17f432c413995ce0f8418d4037806e04e403ccabf159a01ac001831d15be01e4191821715aa12d427684d315ce020c5fd403795ba00dc03080691392058454d403782be2b7c26a81b1159a2a6c01b8ae701062724106828f03b100de54d8037016e04e60b689c8816f29a456f84d503622b341728003063a01e41918c4703fe03fc56a807f05d612d42cf86690b1a16a42d9834f06220a14622804f06b22a0451881170232028c60f80b9016e1a5c115812115c21a1c27d8c2b04ed00de0af8036808b19e42fb82b6806f2b7c26a8acd00060c7454d803715ce020c4e4820d18420112041c27f07c2000c18e8adf0646311c0ff8ad505d612d40418311188a013c5408a310232040c09e807f01c316e432a85a281070f3c022c56b15c900de56f84d503622b34001831d006e083408d84ed03ae308456a84b115ca2b84041804500862a0413b8a3104620c54136836104562394473843f06f5020e56f84b115c22b942458acd00060c7404f810901c205a45188231005e2a0413b822b023a0c5413683bd11cd00de54d8adf09aa06c45668003063a27241918c4703fe2b5417584b509da00dc03f859f0b4a167433486330cce16cc2f685b7069e0c446228015009e28c4041827903b608cc628836d04b9020e54d8a8102322b3456f8003063a04f409c83df030210240418ae504ee068413687df03a203d21a7c3c507a20f3c5408ae5023230c201bc0f702060d3c518400395be00dc00143d988aa11ea18ac4b509662ba456a4037806e0be60b78adc806f30fc4e48ad900b200dc03b8abf02b22b340f68a81006a302201bc9c915b22a6c01b8add066e101456a8c47159a0b9402c81671502046417c8ae707c209fc61442f995022b3417c80830c162b9432a826d078e16d217cca8101062b9425683c705f1020e25985370103154c162854c806f2a6c4e48acd15b2020c0408add159a01646238037157e07b40428c0103a5020656e805915360c5455f84d505ca311c610808115ca167c334860909da127c25a8ad5189a)) (q (ReplayFast.packedGroup 6 0x6223dfc59f08c51ef63de87cb04aa1efa450c25904a6096c4504ccf889a0f8a3dec24b049e1ef23e6c25104921f325f5c34d018e0e845f54c1785a622720e1c0550386305c1ba4ae78b7a2ecc5f987c3015a333a138c54304e1265e573899712a12b9e2a08cd880bb110c02e401f95ce009400f80f48a732ef429c842099bb0ab40df8093042d0a0e16a828299b705746164cd98a7e252a66bc3bf08413356221861699a70edc17983c897f707441558bfa838f071c11841bd837a08c2040c4bf010109c61388cb099a308b41eb49978a86265a667c4f30461333614a8caa94ef29dc49f829b126929de14f829912b529760e88244827704ec0828107136d04fe53b80ff142104ee52e81031421005e01280170199002609f80090275332e1ff83468a5b14d41bf852c99930ee41fc83ea998f32c45e58544998b06bc0d882188bef0dfc2fb4271824209c2661c0430199330614f82da997f0b3c4b34ca585d60bb46528a30997b13ac17e8405069132ee222850317c5325e2228503069a325a309c0ad0c2532e602684b7896e071a65bc4b7046132d6279837498b30eb462c4cb38b4619dc5e24c4789aa311a658c42f195f04840bd4cad8c0232ae16782da98530b5461445cb8a82316a2dfc5bd02f50a0e09b84510506172c0c242718b7e09c218cc43506322fca654c2ef05d60f4a653c9670ab22672637c2ad18dd3296014801b0195304e1628c12811314640444ca3896e12cc13b45db88ae176a646c2fd17b9304e6098c8c994306c41224c1f81e2091a609c19b01ee0ae40d28c1f108a0b0460f88f71302308c2d18677182616046348972993f18f43bd404b8096013413b476f8ede1dc40174c9d873e155264dcbb30c5531c6034831a882313e417c836308220f22095c12b18e1184e279839f0c25326626a8be0992f0c5c1b88c11809e304264acbb9176d324e21f83709923116c0444c13982609344954c5b98b6308a18cc5a306312efe5df82da991f30340098c0a98af116c5de44fd89fa315c24e4c8d983e260a645c32113f131fe0568c7e97e310d45f843198cee0c62644c15b042d321e20a841907193216295851f04fd320e5d98bb693bf115c1c149d193a2277a626c457189918f65dd85a30c793206036809f002a03d263fc59717e531f60388c5298f710c41af857e8bb7176c1f549d193a2079450e4c79887e2ed25efc51917bd31de0ac818a98eb06ec1184c738a0e08c2626cc4d07d531c60df827698df07445fd4c6d84962422634c45b0a3231a2635c259121131a6079808898cf05240c54c65828e0692631c36116390516129892a828305140a040ef80da027a075c0ef01d530661fc83b9183104e616b818681e303c409c4c61886a316c0bd4c5f81ae0b5c6174c5d9786316e5e58bb6828f051c0c54c3789d630da62cc2fd06e921ce16882d310e503ae075802e8e271c44389849c98af0d4c27846078c0e0d12613c43f05fa309c1e94c5198a216ea62ac15d031531462e18186989b107c1c14c4b809e0d22440c2d3059e2202624c04d1821311e03a8c52988b19342e94c4385da0e0a620c04f062514e629c849c987f0bf41b84c2b85fa30aa61cc207046130de0e8809d043930d61cd837498670b3c5e04c31976e047c29d83cc8cb7101432d4c2f88a2061a3efc4eb0fbd30ae20283cc985304dc2288184984f107c1b84c23886a1ed260fc25918270b044844c098a22145424e47df813a145e0dd821e8713115c1c445138a26145c24e44d9840a136202ec3b90fbd00d601a805c9463111451841b5807a06d22f7c0650bdd09860d68260844306ac1104c0588aa30125d1c4550b6d0dde21c83768a8b10b42a240b7899208fc05b437b974615a42b68b2e8317116c0c5405580aa0dea2f6c33b0bd90f7602a83dc957f10cc55f4c0788660b6c5df8abe980b0d341ce8388980710bc3da4bc388662f0a0c5c0f3031516be22685ae980305542fb45b788720e7423d40a3814600e42db4bfb828e0a2a5f9c43502f90dde1a6839d06ed2fc60be85a30cee15fa5f7c59b030d2f8e1cf8316978702c40be4bb1887e2bc61a6861695d30e6c2aa4ae780e6055a572c2af042d0fb60ad83ec95c7042c0654ae1808212bc5fb403f895e00fa117cbdb0afd071602684bd045e07123e1c4350afd17ae5d882da84bb17ac12e4189847a062403c45b78b6e048a3cec79d0f8602d43de4adf8a32091256ec51901e92b66156821695ab146c1c144a583ee129202ec05d00fd021e18e80868173028c07d80b88bd717442f54acf889e1faa566c05d02fd05a60b481a88137026c275834495870b4c16d4abf816a05f254dc1d10556087227dc4fb09fe12720a9c2ef07d5053e0a78153005d2a0617582ed06e129a6226897e8aa7123c24385529463140c1bc4a0b83a20a2a4f0c42b0f69272621587b5128b2f5422f492f88561ed4473cbd508c1239627183408fd7061c096c12d08bd1f7e1fc865a81130e7c04447b5815e05f234bc44f11191a1e5a48a0b06462da233cc31f065a2782339c32d06562872337cb5313ee0cc45b0466d81d2146412346698a060dc2333c1d10521197614f829b125d196e09483d48ae70a7c2b946599766170232ac4290b4d04761e0811c8ca7105c1f640ab86aa02aa0e1c4bd0385160621885808c970eac28c80e90711) (ReplayFast.packedGroup 6 0x312c3b5446d81621632235c43f19510c560a9846d08d60c545db87bf0ce90c5629f878116ca054c236846b086a0c5462189d9089634c4688431582a60bac5b28b530ed212645a383f7062a147c5a885691691026e175809a989710146184b65874a1da2236c46d14a311c4655446d85d634fc5a9446b88d61da4175846d149f0e9c69c446d886a15ec245849905d61a8c6a08c13198e169c2a7877b0cea0f342cb811f177511ae0a9876908d611b41d38d41198e10143bd446d8ed2054c23584050af6122c24c82eb0ef6153429f8b4e88d70bac236847716a5054e3b48d3b08d6293c0a9838f1502326c528415398f6293c0a98a511a7a101c3bd40e785da116c0734a5182a60ffc2bd848b09320f142a6863702a60bac29f8b6508ee2942527c153086a312c63d863707fe293a073c0e70709312e62585bd17660e3c1758bf3015a1f0c27983750b821dac69ec40502a534ee3b48153071e10d41758d371a7634f45408d430c6e16f45d98bf30f8602b42798375080a1daa6a1ca4f07ee1e0269ec153071e10046a1876a95031dec3b8843f150134ee3b48d35189718dc235815307fe294621a8793149f34f422f446b880e054e1c782eb0686054c04c84990af6122c4e6854d071e350c175846b149e1a5429f8d371a7e2d92527c9cd08d618ac33a8597020a2fca235c01b02f200a41c78d43019a0bac34d876b016234dc528846b1a75054e1c782eb02a60d0c0bc857b091600b4011801b093200a46a2877b18961dbc69b80990d46350406680b1182615042a78a4e9a8b331c04c8d409a8710e45404d418d46304c39d4d3b85d634ec5284d3f88d634ee2398bbc82a70e3c17581531a7618dc2de8bb3186231ec5f98bb70f8602b427983750a7e1daa0a9c38f05d60d0c2258d3d02b6054a69ec44d0f1934ee21a845e98f716f45d98c7b17e530c62de8bb318622eea69cc099068534de1ae835b17e12f2e5e587c29a6b16f45d98bbb078e2eda4e6c2eb05de10dc4e683d51a6714ec08f8c60939b0bac17789cc9a630bac17785bd17662eec5db811f0a760f6a236c46d19552a0617682eb15020dcc2798d2f815a2fc2655c4691779312e17682eb05de10fc1e98c9306e614ec27980ad06310bee1e382fa97f3010c625407f81f201fa0c4c22b03112f0611481f317ed1f2e5e087c280bf017c08387ca97cf017c3e5495786be08ac03d465d8cba255c14c893884072fe41014bc984f22f22302c4cf03be17bc3028ae0946708a45194aff80e2011c102809e953312fc695422f889e08ba4f2c29b1955175e1a68be68b571054318458f95fe2dea23ec27b0e5506e602980b9809205ca01dc03b044e02e42d5858f08fa175c0dc437f86fe2e822d5c5ef017216ac2ef460b93ca2dea0d4c26904d62a620b0c23f03ce132c0d481610c152bfe50c832316bd27965af831f1715276e1148ae0939b10dc1e94419883e10641e9441b88a618c20fcc41b08f507b60f689cd13ca07844ed41ed95fe07e40f68ac495ff2b440f18afe83af01c40eb4d2d96662bcc0fc8a189a5710dc1fa8bb4996b16bc31b85bd17662fcc3e180ad196934a62be856b05b5349e0ad83429a4b10ac3d54d23889a117a32dc4430cb530de1558c3682570ab40954d2181da02aa117c429045d347e39488dd0dd5245e16882cf122d34764188cdf13da0cac5094bbf977e05f230cc3ab04fd04960928618916b22bc12588b49a37113c226889a9a33035c46e4d17889e1eea68acbcb0b01344e55f87fc8273035c09c49ad81fe03ec08089ac9a2318dc2304d0d88ae0faa4d2c107020a269266cc41b19b12f9600e8013019526f622e8be4923f113c2dd85bd0b8618dc0c3810108c10dbe1b7891e8f9b1f3468681071379343e28f83469a1b1f3453a4d0193da34045094d0b849a23ea684c2531a0f09644704d0584b222ba681c68104921a12025c04b18152f961618be4906320c45aa832316e1340619089fa90630ca41978b3c9053109c21289708f4313041ba4619878218623cfc79f04961e82413c8311052094c413483184b209344184cff829a0a2a52bc229044e295a297cc410a5d33f667d8a090206295224ac4b9092a142a67dc107020a26ba67cc4b506d133de214842512f533d6424897701621fe2679caa516620a0457d4cf18faa1f74677c24b0ff133b62158427084a213a675c9a7020a278a56cc427084a1daa560c45d058a0ae42c349d9882a2b624e5cac113b2077c4e54ac183ea07a45604ce3888e0dc20dfc1af19c5015e0df805690cf219c342824b0d01219e12c82530e0116864338abf10250306060802e897b12f42d0427580aa0f5413a83d299d3005400980f499cf08c43de4ce585f20f22429c429085610944294c6398c62c9a671c1b1042d3386125880a99bf2d9c5c083291411310625d830a923f12ec620412d889e04b40c247c18f5a1f02450c14907fe0faa438c16f07a91f5e214842712e91f3607f810114111f06433891f10e11ef63de87d70f9a1f023dec8a10f79123e24784870a992b6620c8382916306ec56c4863978218aa3d7c25311611eb63d7886304a61eb23d7c24b04b21eba5f7c44f05a62fba48fc24d0f65237616b8ace8f831f0445348b1872e0e5448f47d78fae22c412b88dc8f83092412687c08fd7113c16987ea99b3107c1c647cb83d2))) (q (q (ReplayFast.packedGroup 6 0x84657582291725081e1138a60831306245a3832117010626192831f16a9058618e8491091613b20a9cb85063e2d62089c11305d6054c0b0883082d31d0c65786cc82c314ac2c7415382260584295815282c30bac2c7415385d63402089c2eb022627b44fd831f1411044e1758113064e0cb459e411385d62d1c1918b6680cb1154621405f82a600b44e682ed05d60bbc69f860b08e211a4210403b80d608f40b4402d862a07740a98179005a017c1968d37063e0cac01d816d140e27f428f8525140227fc2548065138e01041148bf7188a01ea032c4a909de0cb4195831f13fa077400d82070422275433c84cb00ca26e408986490b32019c0af89c08227006c014895700f626ac1118ae280cb01940b0403b805a054c02f832b063e34dc196831503ba044c17582ef13f62dc410a8213041a2c8c2e28b0b03120e5c01d869502b6343465a869e807704440868a53007629ca0c4c02d02a6017c196831f13f634dc18a81131502331c04b8d4080bf00b4089831500be1e4a030c32f1915017e0ee82eb08c618dc2de8bb319362eec5f98bb70f8600e405684ad09e60dd417d860d0b2206dc00185410e6606ec115870a805b0c540ee811302a6006c175802d168e2cec5a9805f02da27ac03083291692147c2928b4d16960b8423186370b7a2fcc0568103031208ac5828c390d050b862bd848b09320bac3518d41182615042a78b4e80bf044c175802d16a62cec5a3815300be05b408589eb065232145a4405f81ee0bac089802d16a62cec18a81dd02a6125c248848b05c2006c24c8a4b00be27ac03083291692147c2928b4d16961324277818904562c1410380030462069c25581b70e26173c23184850c6e14f4641405f85d600b4089816d168d00b60a982eb005a2cf402f8b3f066205b44f4405f85d600b459e8b45022610d40b6851f13d214945a1810700be02b45f985bd0c6e0de41ed86a286f3044c01682eb167a2d140b689e90a4a147c5a1805f02160de202fc2eb1682006c524837506be08ac02f870b18722c0a1bcc02d05d632145a2402d862a044c0a982eb064e0de4016816d13ed00b60a98113062a0de4192832705d600b40b689ee805b054c089831506f20c9c21a851f0a4a05b401680ad17e616f42d186370cee0f6c13f85a7021635021edc45f0896310a016c2eb13e200b4011801b00520dd44d4810506be1a543b7811701ce03a406a86db11ba1c821bcc325064e0774175860b13da2d541068b0700d6133c28f852516b22d5c11e85b500f10c560898153063a008c00d82eb062a027c086816d0c160de45a38b3d064a32145aa437986f20c7c1958c8516e10de65b38321190a2e0218ac11302a60de418e849109160bac1ed89eb13f20c8418a43db863a124424583db063e0cac27689fc87b70c74248848b05d627a419284ed13dd0de60898153063a124424582eb08d60de431b8463065a0c9c19884ed167d0de60a9843505d616f45d9837917e61f0c05684f306ea1bd403e86950322067c36d8751089e0f6c239c6030b3e117a235c11302a60bac37c807d0d4606440cf86e30eb20f6c30085bd17662fcc3e184f306f202b41ba877086f3054c18e849109160bac63d8c9b16760ca418ac4ed0d0d044e239860702261be418a83ab06f10f6e0ff8ac286f3006c016802900461dbc0a9817905d61a8c06680b100fa26ac4db89a9064214ac4d8431588e6044c37c83150ef605e400d802907621a8c1bc80cb04b60aec3ac4379887e125c248848b05da126417583db06f214ec62d85070e250f6e17682eb05de10fc1ed8379023e13cc5e58bba82270c54239877b05d60bbc32f81130ee210fc235816707b5044e2398435092e124424584990d1a1f0c2c085a709e61c4c6a0873b022631d2346c473092e124424584990cea19dc2cb858b17862afc35187130322067c371875915860a7c160873a8cbf11cc2bd84970922122c016802300361264014853b0a9e2edc13186751a82165c1d0876f157e0b043894607862a11cc3bd802d0046006c1758029022a05b4351816308d60f343b7853b18b915c668a8abe88e70e7c23944df854e33fa239c3ab062a11cc3b5869b0cbe2f0a239c01b02f200a41d580cd02a60c741c784350922122c17585710cbe181c34a8c230e16118c31b8bb318621f0c2d3816d09e611cc5608c7509da1bd403e84de8c0f326c303465f871e16f43034571871e15c4303c63708c516362368bc28ae310d417585bd176630c40b685710b4e11ca2b8cbb30f8616f45f9815300360bac5608b4513ee0ca45b0852116c608ac081868317ce2b9c1038b0888e71a345e18732856f06ac0d682b6862b0e3c18a840188c6196431b4315998e0eac6a041538ed2163420084730ef6331c6a08a4f0b1a11cc200877b198e35043b483a7062a10042c684730ef634d432f81530ed215ec245849905d62ef41e383ff02be181c2a68785155e13745b583e10ae12ef62c684730802327a239c473139b119c2378bbc88e7054c4e6847108e62e2a4e6c455177910063b48c350802273261ac58d0f252f761d3834288d70bac1778bdd1a6611aa527c2eb149d16360a98463189616343b482eb0c6e16f45d98bf30f8602b42798c3498970c546258637193716f45d98bf306c21f0a625c15308c516360a98463062a1da417586371a6a) (ReplayFast.packedGroup 6 0xb42028bdc805b00ec04c801b00be1bac0118793018a0664366802d0fd6078c1d780d50c6e045c2de81b6805b006c366803b00461e4c062809900be1bac169812d0fd6078c09980d50c6e18fc2de858b005a2ebc0be81691586047c0568293054605cc08b86ff067a145a01dc01b00be1bac16980230f26084401d87eb030e10a421585c30f321b3431a819908c601e4355403b8ed200ec0b7815f00be1bac01187930036000424882ed093203541c6827f08ae0e3c3c6855f08c618d42e18c290e9a076435580670cce096c37f405f83ee017c04d879883ef0634366409b8136110462b409b831a06543c982090322078c31b85bd0d9a026c0be4079871e0e5403c8776813702b40bc82ed05d60194518809a83c70004176845f08c6112c1c7838283b71e043158798818b2b6410483af018907660008618838f27440f181fd1635063e2ec81f303ee077c57e418988522f6c2d341698d9a1ddc55f871c81cf0c9419889e881872af40f489c481371ddc36680b10d55000600080230f25010606a8ace8003000400dc1690ec5000600087770312039c28f81d900021ddc073851d084e063c23186370b7a006c35582530081006e04d86ff04aa1c7400d80ad0185006e245801b0582071a0c7c0010eee0e540c786aa83b31da401d839102da076a073c0010eee039c1ca83910d561da40c7c51901361ca412786fe81cf146407340c3818605f436640e783122dbc1758b5300021ddc213872904a6093c35586ff0136039c3b486eb04ba0c8c3f58a1104760834587418982d21d8c28c83ab0e52094c3554169857e066c0324153845228e2020c5190e5100b60b48780800300b41ac82ed05d6054c0ec8447073e338c1b9851d16a62dbc5c6825d0986128c0208003038a07742f082f70c860004101415383120192020c4a3008207dc17b402d85da0bac1c78079005a338c032402d831e00b41c780790d9a054c3cc86ab085214640338d1e831f141c01686cd031e1c743b1824b18d21ca2016c38f00f21e6422e802c818b0bb417580c4854b0a941708bab0ad62cd2170c5690ade2ce2152cb37175a15b45d44283815a045a12ec2eb16a62dbc1908b8c847f19cc337423d845605f2032c0650f31084622786ea818b111c06242098856109436041db85d6076c3438321040b0ca44f541db85d62cec0308b6883b30bb417585210a36338a0c4c189059232920e9cc89051506de056817c83130ec403cc44500f1058665886230795054e17682eb088e0ec4062c0c506e5044e5dc8ac2821f18cc2bb409b876a026a06bc25f0532156414140d3959207a44e740cf88b2228205bc63717661512041c39508c101e617682eb0cd1019602f86cc80530e8c1a0402394a20bb422a838500ca008c01481a1032a2b72033c6eb01ae1ca201fc45307d500ee08982eb02c2077401f80670312083403c8b070c16062428f852502a600ec5ab407b8876114c23d4079807e0c7c033807917060bac17d818880f300fc033811302c20bac0c4820d063e2c3410a807904260b840ee89db0b9e16640e9815b155901e658f831f1649019e05b8161022601ec1098af3007e033c03580b702c2019c0ee82eb16be2e7c4ed80830b9e29f42cc807906fd033e05b811302c201ec1068b18807713bc01d40b78a5601ea041c2290c0901ee033803f02c2077408982eb0106033c5aa8a79172612a40698523172a1324277823f016e00ec03d865116220bd42e88209040a2cac5e08aea81a72e6c067c08300ce00fc175832114e22d5c08782eb007e0c840b081130986020c538806716ae12840db8ad703b2033c5838209163e174c06940cf82c2077408982eb0bde17742e880cf17ed076601f832105d6044c0b0808314e2019c5ab81b704522b5a0dbc4c303ba081458385ef0bbe043e0ed80b716b2148c5af40cf807a033a041c39f021d01ee5c984ef03ba00ec2878b110ca20814041821100f5043e0118113021e019c01f816103ba00a411e8523036e0c845ca8b93099213bc01d8b11040a2bac1088ae10b9e174c327864d0a1e07641198a5f181a0634661403b899200ea0dbc2eb063a044c01f816103ba2d545ac8b57098613bc0db8aff00762c1a0dbc1dd005206dc2b382c7198506de1758b5715ae13bc52681b70b9e193c286423d80ce14b208aca6507c228aa069c0d3019f058c54540678a4e14a45cd82eb007e0c845af403f85d62cf40898161007e2c2c1068b7106562d9c1028adb095e01041048b2303ba006c014811500ce12942d48bc114a6088c067406782260bac59e8161007e2c2c1048b23040a2b6c1068b710baa2f642e9864d06562d9c257804116f6148c294815b02c62dd45b98aab151a08a403d826902320bcc091403f822600fc0b58b22807f0c540b0811305262b6c0e582eb167a077410c823d007e09645bd8ae10a3e056c2e78b75155616642658066807f056c0b18aab151a09ec01f82690bea0a9211ec2eb167a12bc0208b7b0a3e14945ba8b73047a08a412e8bc0819f033c1b58b72862b0584089821316e213141078b2303ba124424c815b02c62aac546805907be15b42af8b7882c30c74245849102c20c542768b70862b05841758b3d0036008c089831d013e0cac08a8b6685f7149430542e185d6171400141618036008c089831d013e0bac0b081150311)) (q (ReplayFast.packedGroup 6 0x7b40878037037e124c2b28281005600840ab833f052606c40d7816f02d6068410d84dd05be1b5c36f8559055d0b7e1e587830e92156409b8ab685031ab435b86c3055a035c3594251837e0aac0ae816f0926126c2b083ee83db0644087c28101a61a4401b853b037e0a4c0d881af055605ac347821b09ba043c4f240378502094401b8191032a1a8201bc1bf055a0b7c1288281037e0a4c0f6819102de05940c686810cf63494344868f059e097c4f28c0704e2180c34986990b3e00dc69183b90d39094616f8281037e0a4c15582ad02de05940b5833f04a20c64165833f01a606941e986b30daa1ce4395844f05b6061430181370b3e0ed40f1873487a70cfc1e986b70dae1d2421582db0c02180c2de859f1962348c1da874687a7097c1e986ad0dc209c421586dd05b611041eb86030772167c69186de87a7097c06b83d30d8a1b0c22782db0c06167c0f186bf08822ed21e9c271076a1de41e5c44f08560b6c5df85ff0c0602b42e1859f030e118406a838f022d0ed622083d707721e0c227838d88560dae23982da863306740d086890d1e19f433d825f01ae09c434e8d2b0d31094618c819d0342094218cc31905b6066430086890d421a945d98654867f0b4c16786d686330b6c3008bb306321c0c3588bc50e2d0c6616d86030b3e18042de83190f1e1b1c39e842b1a46301c65887870ee631e43be431985b618045d983190d661954362431985b618042de8435047a1f2a128c019035e009c340868f019619ec35283af059e09443e5431788a60fd423d42f78852117a16fc281037e034c34881910db20a4c15582ad02ba05bc0b281990e8a1cb435c825f01ae09c43aa8753077216ac1eb426f94fe2ad41378a9c8503034c140875e852f065436e428184b21c620f6c2ab037f33140df838b02b6027416e81ed1416219a0f6c15b02da13740d882970d1e0b3c14d8afb154a0a040f6429782da09643838705059e0a6c16f8711033a0a5c358825d0e122e8c292837685bf0e5c592852b16650b76069875e857b06c456f41ed83da0b6a157c5750cca162c4f28ac30dad07b63198574835303d413f4153875a30fa069c2bf05ba034c15c8717091a126c2a7831505721c0c15e86b1035e0b7c6308b3715ee047c0d440d385be0af406981ed052e06bc115815284a308ac12842978032009c08880ca84a308a451b40d383da0ae416e81bf01a60a5c0d18250852f0ae416e81bf01a60af400c8027052d034e246849b0a9e06c40d786ed062a034a14bc22b052e067c0654297836206bc11480c303ce28ba128c2bd03621abc37d86f7033e10d433f87b50b76170c0c986cf089e04e4157422f845e1cf42a1877c845f150429f873483db08bc0f640d3871a034a0f6c2b904a20b7416f82f703da067c0d7868102b606cc1b5868f052e2b4a0f6c25105ba06bc0d8818f03da146c122819f1a050bde0cf868884a30bdc12882bd0572123424d82df0a9e0c5c19f81af012e1a041d78319044e2bda19fc0970d490c5e04b867a85ef06c40d78ae504a3067c33f422f845e0c5c12882f6862f06c40d78ae485ef06c4376824d055f2b7c377422f857a0ae40d881af045e0b74157818f05ee1abc37886fb0a820c62157c0f70032008404f802701960cfc0b1815b0346064c1b5825105ee1abc37d86f30dee1b3c1e58bf305aa113c0808c50845f0abc1e982bd057206bc18b81050006089c0d18193045d0c5e00c802701ee032c10a81b1035e02740e981a302b6058c1e583170d8a1e3c1da8318862f0e5c35d8765062e0c621e5c1b1035e000c51d8a4314520f2c51243d3857a006401380f701960ae40d881af071e0f4c16e815b02c6074c0d1819307aa28d451e8a47145a0f2c51343d5836206bc1178227015e2b145688a9f04f61ada117c7170e2208bc36843d38a4e0abe1578cc4879709a423e43b58e7215043c743af8d4a1504344438d83ea077c4ee438b812e06fa1bfc29515ce32b21bcc1950dcd0dae0d8828a86c3179456d434187520f6219ec1950da90c5e39785410ec90c5638185410e2d0bee37885410df5094612b81b104a22b7c38042f78dda02bc35742ef8a92186a176c9ad134a26ec0818a2285d7007400980cc85c3115c57441858bd60612097c12f1a55097621980b1177d08461d0831684130e5c231420389662f5a0fec44d03c507de227813882c30e8c1ec408f885e04840b0407f812a023c017405b80aa12f41ba403380b600cc03f41e3884a117a051cbbb01462fca0edc435177e1f2c05684f306ed0766229838a8003000427e4141800205020eac001183d06de0008c0881e3000407840eb800203aa0b4c0010a25053e000814e824f000409340dd800213ea062c001093900be000802e8183012418640bb81ba0a3c0ea4059898a016204dc98d109a251c663898880f313541068c7c80cf134c2af4065916e0a6c45c405f890e157a01dc2d30856247c0be402d87720fd41e94023800202ec060401b8036008c52a835b1499008e1af8361168d006e5c18a6106ba2d5a000c0230f260bac177803b00021e6403284290cb6076c5e981e2800300ec18e801b00be1bac0118793000200b43c084250fd603545b2827e805b00b4355803b0036017c37582d300461e4c17582ef0882196c20283d50d9a047c215891f175d00b601d82eb0132) (q (ReplayFast.packedGroup 6 0xee468640bd875a02f2130c29f058a1cda0a7c3f7029d08de17482e702ee113c06f4235846a1b2a002c0050f2108d60cd82350ec1060e0c1877e846b0abc16382590e35060e22682e305d210940f18183044218dc2b58ce4821f10a408785a681d703ac2eb422185d20b9c1b582b3056a037a075c3bd01d5079619c833b16e1060e17482e5199e18940fe4005800a0b7a0b0c2e305ce1632006c1930dd10016002876702c208843ba843903ca16140068af10efe0af43cb400d83ca16140c1819d0f2e1b2c006878a83cb11542db840308aa16dc1fe800508aa16dc0c1818102da05bc0f2851900fd07961a6839d0872115411a860915aa079211ac0f7073a08d41b4804f19d20bb211ac489090e12d425f855f0549003621a81750af20b8c17482e505ce0b4c228800d099a131c24f85890b7617241998bf301f2061a110c297000a1d9c0c183930061060e0d086a8801f10ec007414f85c60b941aa8267167a0c0c0a7408f8a86023a002c00502c30654374412f85fa08d429d8c27083213cc6978bf481fb14ec2bf84f3184d00c617182e7178610cc2364005800a10ec203800f8b0a0582002c0050f2d00360bb82e905ce104c2d285a3030e03f40be400b84f62c2a002c2bd0efe09ac097844b052e101c16f82bd000a14ec3c583b91a5605641f5400585a615e40bb8483001e0034005800509022edc63081bf0cd619d433b829b053e170c2cb812317e616c45ec803104c204f42fd8183044a08dc110412f880e0b8c172812f086a10c414682fd1679049e1a88126825f0e8c2bc840702ee0ba41738413094e168c33a857d0afe169c29d84f3184e0bbc60c812f03421cc435a8bc30d150bbe3b687370b020b0438742df83461d8215ec2e305d20ac629f842d0cc218aa135c45102ee0ba417282e705621e5c2bc849f094e1804313867507c6068c135876085631e5c21a8296855f1b2c0cc86a8852f0674365428d833a1af2135c2d31a51099e22c8630847f26644d0885b198e254a11ccbd5178504a61ce85b8817b0bf4202843f0252196c2f183bd017a00641a14235887e31845db811f0cea31fc2f1421b889e225a03fc455073a0c4200cc01900fd008e00c80228003006400041f1803214e20a0c019028106de00c81b681e3006407840eb803203aa0b4c01902d1053e00c814e824f006409340dd80320372062c019018900be00c802e81a7054c20f8c8c8033034c00c403783ce07cc4e14019806e006412a875e806f1bf40f8803681a7034c0f8c22300310796337823f171a0cbc50841e183c22c6a0e3cb35160207945694055838e274456581f115e9014602a8051079907d608c80630811077e1dd85d683b312cc258858283ab0a7c1b54153887e054a0e9c3f905dd01861958060836310dc18b41af87ea0762085c457199100b665081d4800306dc000402b88ae0222013c429004e1f1c21588230336232c16382591159009e214842b0332208a010c0c718e5006638c82bb057a1c640d7802104620b0416482c7015a1cfc00c875d00561ae200cc73f015a1b2401681d304a60b4412781df018e0064149802702ea02b40d881af0af22fcc2dd85a30cee2edc133826b008a08d411b810b14cd077e36486a5086a0a7c5df41d38d921c94015c43517e6168c33b85a680430af438c80210ebd009e1c586fa804313cc2828507004e0b1c01680210e4a1c8c160873f032207b436940218a0a0b1c36482d1049e00ac37d838b05260644010402b85a21b240ba84f3036206bc2bc87c30f9619ac33a859705822eec39f826504d2011411a8239159614745634027804e1c7c1298692804f06c40d782c1058e1cfc364802704a60b4412786a50f9619fc1bf829303a61a3a013c7250d0a02c45f84021835e0b1c16d860115ce086c37d86e5012e0f2a00cc019004200ac0138bbf03be10ac3b741df88662efa061c0c303be07d44e9428182ca21c2117c3fb07dd086e016878e832f02b42e340cd8ca611ea016c1970d92124c24d802d019a0a9c10d856108a6336a10dc197005a1b2406682a704360a4c14082db0c022ecc160870d04b208ba140c197005a1b2406682c105021c5c12c828c85031b240cb802d019a0a4c153821b10c508be0d082808437065419f40cd8526123424d854f043608bc066877d037e0b4c14b40cd819a1cf465882710b7a0ac430740cd837e331c169833c805b123424d82af0a9e065c36482df0f2a0c640168c61023e34ac0668cc70e7d033614f8734805b1b240cb82af0f2a123424d854f08a600640d78027045e10dc1dc802d1a56047c5dd85a30cee1f0c27982fb062a08c461e81a101990bee12a825905f60e2c1d74319886a06bc16d81bf0f962efc300822b15ce0c5216fc2d306f10b761db808e855f0b040d082bd10cd0a360d086a4832f1b24157849b0926157c3ca819703620a4c1464197886a065c38c82dd1766169c160873e85bb18045618378832f096435382dd0c022b0c0cb86e685bb10d40d785bd17662eec5db85a7023e14ec39f82a704ed0abe36487950f121d2c15782cf13ca06fc2ff86010a82170c2de873f18521b9c16087191846065c35342af85361d2a140c6a50b821a62128cc330af9086e0b28d2a83db10a4089c29f0226169a087cbd31a4500de0878199006d06fe64a82da806f06fc155825105ba) (ReplayFast.packedGroup 6 0xf5e0ef80ce860f06441eb40c7853624c2010c0c70a0e1e8401041df8a2a0d340ef81b701ba0c1c64943dd837600821edc9070ab223ca1ebc3d712260f6c1eb87dc87b70f5c1608d0687af094c1eb87e687b3096441543d784a60b041e943d58c6e16ba1e9c2d919e1070e1d881c2850305940b78cd105010cf64cb8b36817702ec1454211818e1424222821083930b24484819f03920cf41d8837c867b24ac12589828393260c0e4899283a3095412588b282470a7c09141c9921207241e9896705360cf44b341c987aa0f4c0e482c512a5072648480b504c60a7c12a88d9012e30dc15581d11536262c10b84e907ba07240268a3f134e0c8c52043d598da24aa1e9c19910b5022e045802e835b0edc0474123854622f2008c011024506ae0d581ad00890ef621b83d6876b31041428534875f10cc0be439b87460fec1a140a38232028a0dfc541053e06fa1cbc86f049621d2167c2cf05a621fa1c8c4e90a1508d61ca823486af0d5c424438b81d2187a1bec0e90bcd0de628c861886e30eac0db8530867f109c19f436b90de2afc40c42e985a60ba214bc009052d0616169818486cb0b44169887486af2afc47d435192ba1604477401197b2004219fc2350b0213d42078364867b0b3c60343399a162472199c35709e1002615d800883d30ee40f4432f900e053c400431986f62e5a18bc44f029d0c5654a81ef150501660f7805882a305441f742ff854a0bfa188c4e9018904fe09f8107020226fa184c543112908762588cb683f712245e641e9829a34320f3c241043905461df856080df01bc318411d82a204720f0c1e903fe079a0e3c1c703c207bc0fd8aca83c3078457a41e783ce275a17fc3ff1a19074e22081d285fb134c1a342e9859e220a173c40d03c50026160800885b70e54428403b885600ea15ec4290856211a15ac42b084a210a136c30901920dd211bc97d128632c4424415592aa266c658885c80130b1c22e80090349033e1a6839f0705026e0a4810a801300241fc800908ae0524318400985fa00241cf8507069a115c04d826b0a2214540a483ff019e0fbc20b81f105fe0dc204dc2c705920bec00482c90aa22f7c1cf82c708ba161c04d82b302aa0c5204dc45d0b0e154404d829f057a150c173409b8aa2253404d82531221026e29f809b02ab0e5c5c7400985920b1c22e8009034902a61ff80a880130b1c17d8155074a0c641ff831d03020f7c5bd8149019e2ae41f78c4d077e2f240044155858e0c445ef83190aa20b1c22e844919da115c3d784630c6e18fc5d9858b02aa052411b8c0102de059c174862b04da0df421083e5051d09b65c78b29152609b44aa4237922e0ad43158cc1062d05563d7818107be0b6c5c5827902aa0cbc55c82370c210cbe55c85f717422dec2648c7085b70b6c2ab814907dd0c6622e858685b733b416d839708c618dc31c863f176616542c582b50c5615cc18bc9e5126d0ad615a89e512c50b6e32e891505b618042de8bb3062e18bc2be4183872a060a18bc9871786212a18ac96b107e24e4663896c862325f44a18849198e261217dc2fb10010bf622e82c703490bee3d587e7198e201a004c00900d20fc2177c47f02e50ba64be82e784a62492172c2ad0fbd0b8e1698cc083d3278c0f48af881530e9405442b5856a15f216fc4eb013a0d1a15ecb3702de2e9215ac5a70a7e279449942b3982a250429f893c855f10a421287fe840b1a1c030820516750a960a58143005d02a6054814b18990a5e0ba82bf048d0a360c9824684e3066c123412798221822069cc5902a6034c5f28126848f25fc12382711005091e164817483b730740084175933e0a340d1828d1006091c152897f04b60a5c401885911aa05d428c8a5d055e076c14d8964855f26444b2829b04b9091e1238802854b06741464297832a0a36401828d052e0a94482819b10ae304c2e5894e854b200c14682970336064c68d89071392216214bc2bb051b0a340d28803058e09c44bf428d90062f7c123427184b2241a123c97f04a624a2041c1f70b8618d42278427010508de60e8008846b10a42308bd30b0104be202812e84430e5c49741f5989e27820c1c44f0b3607da0bac2d31135001600281f4814700140514011800a00420b0c3770c76171a07ec0fd0af900ee01d80fb020a2fba0a7c62b17a6078a06fc169048d00c631a82f6801b180c1c887be800b05d40068761000a09c40c1400582c200143ba8bb10519001606f844102ea00140b0828d0c2e00c41c8814f0ecd00c611a8175006208da0b0c0df001a1d8411a800508560b143a0829f0441037e06f877502c21aa40c8817481bf1e5c5d880de84e3319c0c8872704a61aa211bc1910d5105d611b86e8801b08dc00640df851a08d4002842b02ea0ba4173857901bd058611a800508560e540b04261812e045a11bc261000a08d421587970af208da130c26104e20fe41388261046a00142158237089e117c31b85bd02f6047c0be863f0b160ad456783b908820f5c2a4874119820a943b042718efe09c414b42a5833e03ec3544299897e0c2a0c1c0050ec2060c3c54261800a113c11a842b057e0a643ab826104410a6615f8005046a10ac11b82b51a4618fc2c5876119820a5e1628740851b0014226878a84e308d4174808e84bf097c14c827084d70d341cd89de84cf))))) (q (q (q (ReplayFast.packedGroup 6 0x98c0038039089a0c1c019818102a205e40fa80df03321eb20fac263000e0c1c01c844d006606040a8819b02f320540a7881682a306040bc81510332214a0a8c17902a2098c0038031030200cc01c844d08be18dc5d9819903ea092c14141f5905a18ac415417982a206041318007006205e41578cf682f3098c003803102f205460cf826303020b640a8827510a506060198263000e0c1c018818103ea0c040cc8ce110250c060fa818104c6001c18387c083eb098c0038307030200cc5e7418184c6001c019818103320afc01881f5049621220fac033030206644174181857e098c0038031030210940fa824b049a1fca0fac181084a0afc131800700621f3c12988f48303098c0038031057e05e668c8cef04c6001c1a8803082a3001c0188033033634643d540df81be222a019c263000e0c1c019803102a2092c0bc888c82a3098c079c007060e21ba019c0f304c6001c0188151006610ac01c85af0c6e2ecc125819f050505e60cf803282a303cc1318007006200cc2158179007216bc31b85bd02fa092c056819f19760d5a079c263000e00c416b8033085605e401c8151159e18dc06a85bd033e23ec0be83ab049e02b408b8097116900ce0bc8263000e00e4226830701e600cc0c089c90f6e053c3dc418184c6001c1838180806703cc131800700721134018830103ea092c15c803283eb07d462f4301885605e40a88d190c6e1f3c32c87d281e710ac0bc8263000e00e418380f304c6001c01882bf060233c21a8cd190fa903ce07985ae860310ac68c42d581e6348a003c66d000d06ae2de80638b8615e40bb81870356018a138cd2304e10ade12c87ba826f257c16a813702590a0e209898484eb066c67b4233857e22320c5c44f08be18dc0bb8579029e0adc180418190a621a40c086750b2e103a0c0c80b0b8221b20a8c5af03fa20aa0a0c429085620b209cc033089e1eca07ccbb102e903ce31b85bd081d037e0a7888680af314c26a834680a310046294007800e26f2019c3fb0fed009e56787eb05aa0d42003c191031a051c013818b18d203446908141025631dc0ad8057097e14ec0af8c6701e607741628193030208cc003854701bd009e63480d10326062c6338c7718aa34840af815b0282009c13b80510505009e0c98c67048e113462a80f3058a11742c38283070a00cc13f838f1a5a009a019c19318ce0a0c1c280f319b2321c13a4007848e113422e8587027229f450c80f9000e00ca09cc85308be18dc2de81510271009e013841908c10a0e123844d19da117c20c86370b7a0a0c12d835786ae25da141c44d05061ff220cc63f0b1618dc2de87c90832229c4f288a48833278412c881c882718a44be440f90321eec3da886e881331f4200c4db07dd0f76011837482a70d340a943af8b7e18da1b5c32716e1021620b85f2800f021400341518c6e0dac0a843a7955a0f845b343858a96151c0b4436b8c6e16f421587b517e6242a1aacb5d07c22aa20a8cbb30afa217209cc17d03a502460a883ea8073024401c82bf033e05d2048c0390122067c09c432f865e242a09cc3070146002409c819b089e109c0c18283884e1f543d58945157d04e60cd819f001204e431b85bd06d504e62138463072a345c22f40918072067c051809100720024141819b10a21ff422781390b9216f44f088fe85072ec40cd82bf10a60a0a197c14f12050a0e2278d19065d074e3d4814f0f4d024601c830703a5022e048808a83a7067c449819b050600245d8881910de074c62d89c90a7e086a141c2bf113d074e3db8d17029d00e601c80a306aa25fc01cc38503a6028c1838039074e0b045f6824f0756113c213845f049618dc2de82d7159e035441788af075e025c14143a788020664213818319e100e60e9803901460b0412588fe83a700e41ee81d30fae0e140518409081e0e9c0e98984881f074c3eb83c505ae25d43a78301108110260e987d7033225dc0c187f887bb00e4051838507ba1024414844f081e0e9e2bc82d7089e05dc567812d08be18dc2de8849074e0adc031440f829e25c2204c3dd105225dc204840d85922612204c44f08be18dc2de83568803066414b43fb829e1fca1eec829033234643fc4385860e028c1ee82c107090f76183888c874f170433886210a7e109c200814f1a6e18b20f3c5bd17662fcc30987c2807300e405181e706ab092c160890683cf00e44bf404183ce14ca01cc3550146010416282c3024a2ec401c8853089e117c1258637105e242c32c8902855f094c157404181460d545d882c505ae33dc1cf8457008215521aac30701460d541238889049e092c42f83dd10d50d565d88354874310a4215881686ab04941aa8039873e0a5c01083ff00710d561aa8385849621ba1aac2c511162ec44438697029d00e61d080388603113c0968acf08be0c0431b42e18772115c1d3809906860c0c17f835501c60e1201cc09905c20d0c07280e300710fc622b83a10aa90c062de8062814700c44894039860200ba018c2b9060e21d448e8039089e0b4c01885c308ca061c0a7842902ee15e422f86370b7a0adc03182c31069018e03180a302f500e6162892c802300e4008430787e20c1c0c9894287ef20dc4e488ea87eb18dc0fe43f183220c1c0c987f905820ce2120c3390ff1033e12080ce86a30d444ac43e3873e) (ReplayFast.packedGroup 6 0x2f61038aec81372c7c59783c7150d01760cf8026808b01d402b4033889e0ebc22f4027813623ec0198027026e109c05e80b3072a118c31b84f9008a0174178836306963352022c137017a0e54059833f008a026c0198007048e0b2c06c8940817b011404d87f8804f026c05e8829008a0044003813701b605dc09c8551056602cc1ca833f08c6222c4bd863703062ecc208891b04ae0bcc465896d013a30dc1ff8a1501fe009a06dc09b017a20a40088045026e001c08b888d0ff2060c06d891d186e04b612b88cc822f20a408b845f0c6e0be4123896f12fa04b44a14137813602f44bb412d8a86334a08bc44d089e222206dc13712fd026e0bd80db089e109c08b809b08bd045e08b812c82f7045c05e88fe81b7045c06d4133889a075205ec0bd1762001c00881330d2e05dc0bd8cf708bd02f60038033008a04cc3fc817702f608240c080bd12da10a41384181800e0114099817702f6091c67b8d2282f718dc5d989430caa2612099c033022e05ec0c08133017a082447e4181822e01143ea417b822e0044437844f065e05de16580328267045c008863f0b1621bc08b82d30265045e08b8045000e05ec12c844f02ee0bda0bdc259008a00cc165880682ef18fc2c582d319821f9a05bc0b703f9045e0228011056d01160cc803380222fb408b842b008a00cc06a80e902ee0114008888c82ef2b3c0a8c2d7123905061cf8c96822f2124022c01108ba06940198045089e035416981870b8617fc074811702673304096411785a6092c66080a281b700444374045826603a4019c01108ba06940198045109210ac0088697128a0d5a022c01100661a5c02280db176210ac22f86370b7a05f40568cbb01a72614069897e81b72124019c37900220d940a0844f0066036c08b414186f204ce008839681b7036c003824b11d9045e227801106ca028c06dc29f0719023e1fc82e0808b011406d844f056a023c003845f0c6e16f45d98117127a210c47a817d030202b41d88261118e070c0d9823d0afe2bb4281897a822f011406d844f056a117c31b85bd109232c400380451285036e00880070436204a022c08f01b6045c022812d085605e2096c00711d9011608b814108560b4c2278177000e0e34096845f052604cc31a86370b7a05ec0be811f04ca09a41128173008a025c0e089a28283045c003842b05a6113c1c6812d08be095414981330c6e16f40bd811f02e6025c460411790aa113c0f1814101370b4c04d40db8022054406d408f8022001c0478ced022e07d410d844f08be18dc2de8188843721dc01c888683eb045c0478ced0022204c227845f0c6e16f400382368313060447a8cb111c5060655f8baf12e2048449d4117811e33b40c0844f05a6117c31f858b19820eac08b4181811e004406d8ced0022051c01c821b1122117c31f85a3157e21a204dc63f0b163302047c011000e023c15a869708be18dc2de8236811f023c1c7811702a2113c04d808f071e045c0a88179084a21520bcc2d3089e07520a8c011028e00e444b41478022206208bc01101b6113c0a0809b8856117c31b85bd022d023e00384630c6e16f40a3823708c618fc2c582e308c618fc2c58ccd0c6e004404d808f10162044125861f1019051e1d884630c6e16f40a0842b022f05f4056816d022d0506003883881b7001c43e409b8b7a32c444b408f9016095440440118326004404781910136091a047c18d011d036622681891309023e0c8808f01b2036c09ac7d5072a23fa06dc0d9011e036c1ca825917a1036e0c8808f01b6001c3fe87e703261fe455f824b0b7a1f743008147199a1fc206dc191011e036416d87aa81b3036c06c808f089a0644079c42b0faa23fc06fc23908c1036e41780d9889a036c0c9819101b21eaa06dc92f0856023c0c884610c6e16f4689408f8022023c1c780de811f064c079842b089a023c230863f0b16036c47d89e504b6094c47988af17f62382079c82f01b7064c06d838f0022037e22d83d681b7023c226892f01b30964424408f8322023c3ea40d383ce0f52047c19303221fe41258c690fb9018e20280d2802306340084039996216f431b82e7011d00c605b882c802300440c9803101b225f2018cc67006200440318039032623d453489c881b3240c125892480c7004401c8259120500e60088191100100c600880310326210a018c01103220f643d340118322004401880390326090201ccc67000e00e42de863703fa0a32018c191006234241e940318022064416c8031000e07f431b85bd007332c43f38c0311d900460c880110072064c41387a4807300440c882d9104e1e7a019c82f049620d2008c19103260044018cc67048d00460c98191000e07f431f858b028e20bc41c8849199a09643d1400784c6001c183801101b2018c1318007060e0b1400883a1006600e40188d230c6e16f412580db1116204c2d081e71109036e0cf8263000e00e418382c500220e8416a40d98332066c3e0406384c603cc008c2b9058a098c0038031002210a4031819901b2092c12687f681b31f4c12988f880c7004415c82c504c6001c01882bd04960502008c2c304c6001c01c844d08be18dc2de803105ae04b409a8635159e036c06c82b9058a00cc1e280df04962124031817b02fa1d6c00840df85ae098c417806302f605f438a80108067)) (q (ReplayFast.packedGroup 6 0x26720fec007130107de003897283eb001c47441ed800e252a0f3c007127d078e003895083bf001c3e841d5800e23da0e9c0071201070e00388bc8383001c45541bd800e23220d9c00711ad06ae00388448317001c46c4189800e233a0c3c0071041061600387c48307001c4194181800e249a0bdc007123105e6003899282ef001c4d04153800e262a0a8c0910a2a31320a7c5010379042605281091985051e299853106a60e420a2c3d100a60582057c0af103602cc40f40af815e02c44544139800e227209bc00710b504ce09980a2826b001c44081be826706840c880070392018c42d8007182e06fc4d0402190c60b4c21a8ac3030a00842ff4121824221e429f887a82431504184410f821e0c6208bc19d0105043e29d85ad06f62e6207ec51b189903e60038551067903ce0038123127e0a8446440eb84a60a7c01840e9800e1f8c14f87f481cb039446885411175039629f8543117d037e12980a281b3001c0a240b7833a02da069c455084102de0cd8082815b001c48440a3800e260a041c00700120b1c635898280c7001c4a9405d800e304a01dc42d022500e60038ca6801b001c4954009900a001e0048bdf000e00344de4007801a00e402e8009000e1f9c4a1803b17be21f202ec00701ca20e2003c00d01e6017400382bb0106018c2d7863f0b16043c4c28ccd12d1020e031844d01ca20f442e842908be18d431f85c30b1630a466685f080bb00e4072800908ba319201cc2bb000d00461a68c3a8013018c22680ad01e6028c041805d08b600244968835000e10a40088039124102b600680090fb9028e0318083001201741838925015a20d2031c00d01bd00e61cf850701b209b40318c90801301740c9805d060e020c00482d104a600340038039052d002602e830701d200340038297016e0024051857b01062124069897c8073098c01c40e9810601741838263000e003414b80e905b20b44129803881d301740c9840d000d028e041805d060e098c00380a304a60b4416c800d00720a5a056c0e91961028e041800d000e0a5c226805d0146064c006884919ea25dc215812102f9028e0c987f88107063402ec00d00ba21d4041805d000e0a5c08780ea810701743dd889f04a608ca02ec0f9000e0a5c02e80a3021e24b202ec0ad000e0a5c07c805d03ee170c31a82090106001c07e84291a4503f64ca898d0a0e054a056c007052e03e405680a3021e1f6a056c0e501f2201c003829705ae1eac08780ac81f3039407c82bf0fba20d401d891c81f3001c0728297057e0b1416b803903ee170c31a82530b5e212201cc7ab0ff200e43f3405d81e6039407c805d106903e607c80f301ca214c68c40f981e6039417d87dd0f56201c13182d7015903a62de83f481cb0b1c00340df852e001a056c429031500ae074802a8133004c5f0408f8ab2257a02ec0a3124a331c496400d8cda003201cc42b026500360cf80ad01be01740798039001a10ac0c58984801b003405680f30072017404c80df07960a8c21580070316255417288da807303cc056805d01be003404c803901ca25f44c2808f021e25fa072c29f079502b60cf8007015a064407540ad81e6003406f8039032202b40478896815b22342158365037e04cc44c402183561802006c66d033e003406f842b01e606444b7888f131a0d940f6818a801b0eac1be819f001a03cc00383ab0322037c21580eb089e0174567818b08be03544c28637071a16f40be82a3015a098446d400d81e6001c010819101be10ac006844f08be18dc31f8bb30b162f14072898481e70b24003400d911a224c00680e481d70b0443e40e586ca330206fc199033e212400380df084e10a407240218a0e2fac01040e590a2084442e40df800e064440c8179058220e206dc3c105fd03661cf81de8153342419c406388b603aa010c3b1004101761698150806703941f840318146243a013c457015100461ca80de800f001c02e80270062066c008886f089e03ca018c05d006200cc06d80f8806704d40138031000e16bc31b82bf03ce242a003c0d9089e03f44e480db000e017407e88070ae21ff2003c05d01b203f42158031026e009c0cd8007057e018c27f8117023e00ca08bc405185632341dd854e81fb0364013805d022e03f40cd844f0f5608d442840fd806204dc1d68117080a10a407e86750b3e01742bd8d2301f104de06c844f00ba04d409b89c90ff504de06c813500ba001c09b844f044210ac3f38593178904de06c844f026a088402e80db100d04d608b842901b2113c013819b000e117c31b8bb30b4e20e208bc0270336036c42e40ff94ae000a06cc0070022009c0cd805d10fa036c1d0889f0b4e19d4013819b00220e842cb859f08be102c207403181b2240c06c802701fe036c0cd844f000e045c0f18039006104861ca88e681e720bc09a80f2822f113c0a788ea81ff009c0cd801101b2001c432803910150366013819b01b2009c00380ff057e21544f085a30cee25345e2899a81ff017440080d9804e066c06d80d901fe045c2a286750b2e278418b8146822f036c06c80ff0072217207fc011000e03fc18b880f0a7e316a07fc00710f6113c1fb40d981b60174008800701fe045c22780d9029e1f9208bc0390f6103fe008879b089e074a06dc2bf004d03662128121006502f605e822b1465) (ReplayFast.packedGroup 6 0x93402e404b80ea03dc01d80b7080e0ae415d8405009601760e9805d105d01d601d83ff01ee05d2025c25701ee00ec05b8407057210140258c37057e06cc16a813880bb06b40fa404b81ee017201dc16f0076012c0af82bb015a03dc05b824d001a05e412b8a0b03150186031854102ed012e0d1803b861206741fe8403007605b407b807d08ea11dc0b7804b09ca033c03a821701320184624804d014d02662728099033a037c16488b1015101d65f08075027d02662608cf90132085a067c16d00760c24025846702de11d403e83fd0806158c06a81270242036c2608cf9042e013c06782ec8243048408389f5049e2812090cb5116da097c50740d5861200ec0b6804b09d211dc23a807d033a0ff420180df05920484283830b058202a607b82470aa204fc06a80a882430c2423b84750bf102a60b382b302420ba461785c90b7a08440aa407d861200ec0b6804b007601f405480df02da00ec184813b00fa03dc20182c90aa211d423b813f19d233e40b382b304a608444964167840e059c083825f16d5059e501824f141901f6155807c82770aac16080a900fb057c505406188ea08fa025c40308ea05bc030821e807700ec184819d08060c1c0b6847508ee05bc0b3846f04ee130407b813f0276012c0e2860880770c240ce83fd08060c1c0b680df060200ec03e847502de28344f38105040207cc4d98a1b1972273a01dc8c1060203dc12383111a0a0b2446982dd101200ec4114311918e0b7440e430186020c4418b83190a86231a18cc2c91a090c5e45c82590592228a188c30104b6095c18885430592238a188c25704b60b2447a4307860e0c2607b80df01050c1e201847508ee0c1c1848553058a123a184cc2106d90c1e07b87bd05820b242a8430181ca096c15940a788aa15540538bfe83272e6412e8b5c81bf06545ef800d0326037a093c12704b20f6a17fc141007d0bee5528b2307c22cc217cc1a300110bde29d8d2b01c90bd6024811685e72ddc5c3824f16b50bbe1aa8b3c84730c7427041cd863a08e20a4c31d039901f603e814885cf0e4c0a442e3865a052216bc32b02910a5e17a8148851b0ca40a44281864e052213ac3250291097e191814884bb0c840a4424f863e0522124c3310291090612f8b7083ab02a467840db866e0972012c02501b5074625a828c837b066405b402781b2009a0bdc1bd02f609240ea41c183a2090412781c080c313040304175857e05d212fcab107c22e6212ec403050909461e1816883f307e4675423f88ee04ea11bcd1d0692052211ac35f18c508ce16b843b057108ae0cc8008842314fc2a0894c8413335c06e420793e6041c5a741f9820e040c52141df868e077c0a4419784c628fc1ad8a4280c30d140308148830f0bcc0a4c187029225ba0bec4350a7e18ac1db86710cea18842cb83c902fa0bc40cb415388a616141fe85b6829305240a98259040d052647e81f9111e0b040a482c9109a251c16981bf1319081e0d087fa83f306540a941c3974a2e6c2b48ba6830f068c0a94149833a054a0a0c41703f1033622980cc8273070c0c382dd0311045e1878a99061903a60cf800880bb04e400480e9046e064c02e8235046609d40df814081d3002402e814101d2150403140e982f200240a0857b0b0e01740748139022e08240a4856300722ce40b78ba6829311640a48206841315ec02e823e840f30b41dc81fb0502303c59b41178af6108c128811682f3064c09cc137027208ac004805d00c6035c12f8207042205045e286750b2e2ec45e1817880f7161403d4191891213b20c6c29703f905060bb8205032208240c680f70592116c0a08c9c8413081407b8177057e020a0c0c181049a08220c8c20502ee064415f825c85b705b41f6425d81ee020a0c8c20501ee02dc0c88137032609d407b80e904ba05e211ec3ad013a32f2102c17703ef0724004411783fa045c0d5823d05b610fc10281f685c303640d242db80ba0a82102c05d178632cc0f341df99be077c10289fa80bf122402f42d78876072216ac57b01c9034e21c834d01a50b46142852e8597139418842c788ee11e462642c38b0e0a0c32240b38af60a0c63040318062094c0f340b1816202cc41740d9832a03640c8c193014503660c8800918ce036215ec19100110ae602e8008856f079c0d5823304be088215ac58701f10abe66182ee8543079c0d58221198e07f205cc3d101720c32102c3251425077e198836a81cf2c2c58b83e1154101860ef820500c2039a132c5591189098e5908b2706ba291a0efc20503be0cb418f89fc83bf27bc1938b3e830b013c2f44127811e25fa091c39d0872049c1bb40eb88721822041c083034903a605180e904e20a6c02e826481d3028c0c2808301d2048c0d28bfb01d50616161805d01460a8c0c281a518de098c12582c103bd0a5e0fb81d50ae206aa149c0dd07b9038625a84bb0a6900d601a80e1159904ce1608199033e04ca146c33b00920da2003c00710e5048e003812283a3001c0e841c9800e0722141c007132d08fe003823e84eb001c65f4271800e29da136c0071101099600387ee84c7001c3ec4241800e237a11ec0070fe908e60038398846f001c41d4235800e24d2119c00712b508ae0038966844b001c4b04221800e25e210dc0071245084600389988413001c4824207800e))) (q (q (ReplayFast.packedGroup 6 0x12402380430b8e01e40448585006209dc16080bb092a0e1a018c055005a024c03c8043008e017400881a3008a0ff40a680310462147416340318aa203840188aef0faa089c531408980f2020e008814d014901e601680550022010c023809302d601740d1804507fa115c0a6847b019a10ec03c855d010613b4258808915be339a044c5f903ad020e041836d03ad020e2a88ba5038e039202ac02d00ba00440d1804507fa115c0a68083174611ec066843b00f2023c045822d098206e41558287174a015407240838022053405280aa805b00441fe814d010605040168c4d0bb6147c064402d805a022400883fd01060f040178141077e01740de8045058a03b405580df058219042a68273097203ac0688034815700441fe81de811300441fe802d054e020c1e0802f028201740228457029a027c0b98089046e029628f82c681130a9c0a280b9014a0a2c60280890b9900b604183c1005e00441fe8141077e107c0d180450156147c1c4802d01da149405284b719cd02ae02e8083078200bc00880ab02c2029409440ab80ba020c00883fd008a0c3411b809f00220ff411b83bf034606f4022814d189a176c28c81b70212053c0ea408b811e08da041c01107fa053401f405d829a00441fe841a808b06840084035817a006c47f40118022017401a81630222043408e80ab011500d606c8082802301140cf80f507f203640a683df04f206f40b781a501ee04cc0e480f1016600d403c8061051e06341f28010806b154415a828301e62aec50f81dd006903d60f480f5029a03ec0b9811f008a02ce0de81370392067c0598061044218f40fe40b3826e02cc07c82a1053e078a07dc2a7055201140e482c281eb01140cf80f18392161a076c51f0a4a0ccc16540e186022ff204cc01b0ff9014604c805081bf0a9c0d0816304ee2bfc26f40dd84621f5206dc3ab0752011206bc03b0579035609b80d5026a0ada06ac27103ce07b4136886281a72e0c5ab824f16e501460288b52819711d459940a9968e282412f8b6681330264127828113ed026650382e3168902561318235032d023e047828500f9023e21b844305c101f65af8b8b05c6286203cc079082e053420a83fd07d501e615c819f0466161c0a6812500f2105420b83f307d615742ad83f908920ec406e8371006603841494079887a066415c4077838205ea006c24b001901ce1c582550315018615c806104960954006838b0315018605681330612002202ec19f008901360ef8479143201341468b9a80a3284412f8b6e809b2dbc23a8b7a808b00ec0044031804e04b447d802784b2096c4574025874e2e2200fc05d01ee037c018803b003e0114028802519d211542b181fb004e05441c084d70a2207c43318d26804b0144022801f007600c402e856308a6018402680ed00320bf41cd807302e202440ae8143054a056403e81e103f22fa4181827700060c0403282691521006604a8025003101ce2b1845305fa0e6c048804f054901862b1806d00e60bf4048405180760e8c02e404d85120142022c01f007600c402e83a300f2056c03b401f80760174022801f074602a200fc01f01da00ec02e83a3008a067401880df01ee056c0ae806100fa0784065824704ca023c0268098819711541d182a518360e6c1058383077e0c140b4401f808a00ec01880df00ba03dc1d980cb003e009c60d814102b6343a065c05d00760ecc02280a982b601e2047c9b5141e040c52d404581ee00ec02e822f048e0e8c01880450202023c5c4404581ee00ec02e822f048e023c01d805d074600c453d8b89008a0414532408f84ca096c0474045808a0136052803b033a00c406f805d01ee01340658ba30746141c054838701ea032603681de809b00ec0188ba30746067407b80c917f214940914045807601741d180f701a6091c0ce80310212302c022804d1396099406a8107171103560188a1681a708bc01d407d80fa00ea067c0f101a6094403f407d80ba0e3c018807d17460d1c054c51f00fd01f6080838f006200ec0ce807d0152033c0848a6c819f01f40188105148902a601d819d0062037c02e80f700f207e404cc01705d6302c052804f055e0e6c0ab407d80fa096c14e895e80fb233414d88c480f300c43e640778bb6158a030c15b00ee015a02ec03b0062037c03e805d00f20182000c21d0322000203cc07901ee01d456f8c8080eb32142d9406180fa01840188cfc80bb01f401881df00ba01f4030803101be03dc05480751902146404c40a9820203ec52a409981ee0914640827e80bb01f4030804b006203dc0ef816b18fa01c426d809f0092056c028824704820bec02e8201020a09940c98b6c80fb0ea401d406180760ea401d803101ee037c030819d013201f46478c0b009e08dc6238ade813303dc030807d007600c41ce8ba300fe147c0ef407d808603ba030c03b033a03dc0308043013e04a4175407594ea29cc13a8a7880c300ec01883a90f990176526825d14a5012e0d1803b81ee0ae418482bb03360afc09b806102ee316c056403181ee00ec20380b7026e00ec20380f70572018c01d8407080a03dc1ff80b70096091c06f803100ba096c0d68189112e30dc06b8224806303dc15c803100ba094c0c181ad043501760d581ad0441012e07b803b07fe02dc20284070576012c0c082b9001a) (ReplayFast.packedGroup 6 0xcd400f8b1315422c4425080690986006c0a4859d0c8e0a7411c4007802e056c02e804d0006001468683bf04ce0744003804902c60f7c26c80710812027c0178279014202040328ab1152a2bac034811900790196032856f152d0196261801b0ade2ad200dc0690035005e014800502b60174001826703a205ac0b183df00ca2bec5438aa516462cac204811900d2130c13c8016807b05fc0d3803d03b50196014815b00ba000c0b5801108122bea02cc005009a000c02481630097036401ac0ef014500a60268003000a056c0b5816300ba00a4591804900c60f7c01a809f00de07443208b710ade2dda01ac1e5155601645464029800a0124001815b02d6058c02e83df00d6133c13381d100522a9455881ef006a0cd40a4801f0b3a2acc32384a1047100d602e8aa504ce010400884c10c8209bc13b8064805300140ad805d04ce0744267806b02c60f7c014831b04f6072c3088615183a0d3c09e81cf02320c52014c00502b6017413381d1099e01ac0b583df165600a419a8149003e16745968647094207ac11c402983a22cac13a8b25006e032a002c0db00090066679827b04fa2ada002c05d02b6313402e815b00c6001400c8515011d001602e815b009a000c00280d70a3e00a200ec2310069006e08c8017984a0522002c015003a027a001c003013a0044046809302d6058c0de804100c6030c01d805b003e00141b484c10c8207ec13b82db0782021401780bf0599001600f80df0007036c02e809d000a01ec0b18093016602ac001801102b605ac0de803f0082005c03e802c802f154400b82b3059e006c04d898f109e06fc4a4401b853e031a00bc073165e2a5c55a8213041a2bbc58a826904f624c2002c01f00ba058c04e8093016602ac0de804d0ffa001403d801b01a20b042a88bfd16b60d6c5ce400580ba058c0558b47012e000c0de809d030e1e9c1ac805d000a03443e780b514a9001604b809d00221fb400f805d002e00141184017841e06ec3f08b25052a0be43f94005837a1e9c07187e105760b243f9837f0ffd000e04e83590182025c04981dd003e06f402e82e70106084c10a820d0006069c0448297030e012c111823115c2005c661810901c6173c05082430262022c5358a8502b60014551408b94ea2c34547826904762432025c09d037a007c0ee8093012e0d6406082e70106084c10a8089030e004406880ff012a23c4025829b11e902261ac8b1d0112292c11880b081132d2c0018229034e005c661810901c602845378131151200f40da815b0b9e00145534083813a01741ac80c1005901f602e80630106022403e848719460574048407d80ba01ec02680890106049402d801f037a018c06280e909a6080c2b0809109da0efc0ae815b029604ac160808b005e02a403e80d119f60262074c05d00c60fa410580b90a3e277a062c05d00f6049400f806309c602440ae815b02960d0c04583e9041602e41df851f09e20312045c06307ce080c13b861d00fa2fa2044c08300ba018c0ac83ef09a60242041c05d029a020c06b405b80ba016c07480890116099c269814d02e1016e1dc805a81d30564085407d80622f1a02dc05d1a1a056c0ef401f80ba01f40ad80fd00ba007c014805a81570ee406a405b80b601f40ad805d00c6023e008809080e72e1c5cb82d716b5016e02e801f11ca004403e815b00c6054200fc07d02b601740748041009a018c02484bb00e600e4292826706de0c4c31d850706ce02741f7805b0412136c2ae818f003e1f2203ec05d00fa02ac0ef80630a4a023c04383b4815701740318ccb0a4a146c4ec803880fb017411b8525015601f2074c05d02ba03f402e816b068e05ac02e81df00ba05ac03185250a36023c04382d100f903960728a5902062832072c107020a26ca071c2c101a103865918b25049e2c7a016c02d168e2cf413a8b54805b00b45b3825d170100b612782d716e1001e016800681bf03ac00340cb8196001a06cc2f5000d035e17f800681ab17f400340a7814e001a067c0cf000d01d603a8006801f003c00340cd85ee001a064c17d000d030e0a9800681770ef400340b98282001a059c117000d01ee03d8006815b048c00340ab8736001a052c341000d01fe03f8006814704a4003408f8362001a045c1af000d02266958006810f16dc00340799746001a03bc377000d01ce331800680c7114c00340618806001a02ec3fd000d015622a8006809b06840034047880e001a022c585000d01060d18006807f0654003403b873a001a01cc47b000d00de23c8006806710ec00340318872001a014c029000d00ae23b8006804711d4003400d800e11dc00381df071e0132004c0c303fe00da003c03b01d2028c01d80090266001c16c803b0012003403980ac800f00fc16c80d7000e00340188137037e0184031400d8076002409980450072115c01d81f70b0e00fc0048133004600ac051800d015900ae01d8009075607dc28c81470c95008e01d8009012e0eac06b802b033200cc5d880d5024a0ab4011826101c601040178c9919b900e601d81f70b0e002409980390ac60eac5c88047008b00ec0228008808f00ec00481dd012e2884023828116fd011e0e684f7010d01163368076807f00ec1024031807608aa016c3c1007d004600883a9005a004c0a6801100ba01540b5809302c6)) (q (ReplayFast.packedGroup 5 0x58c006811514a500160008023001200b40038213007a008c004802d000a005c025801c800b00b400b804d005d000600580130006008c0268247016e00240168007002e056c002803d008a000400f829105de039c1ae80191185000626a8000800b008c005800702c60384016800509aa13b4259803319460f3400d82f2800b008c005800702b60024016801701c2004c001804d048e007c14882ef00a6093c17380050546256200fc023001600b4001801e8017002c011804d000600d42f4865709aa134401f824519d201d201ac1df0092005618784bf00be043a005c04d002a008c00581de802700dc001804d048e004c01a800b8016195a01ac0230006013412380370026077c00ac0490069004e01f80230006004c0ef804902b60c3c02f8024802701342f48657002a004c26a84d1048a06a201bc00300460134123802d000e056c012801f89a6017c276401b85460aca004c0230012010c02680b70036029c00f81088037000c00d802d0012010c32083690912121c2af816b021d006e0048043009a00dc67c801b0012010c02680b70212029a01bc0090086013405b801f05d6330c2f6809f02c6035405c83bb01d9007e02a83e2802305940ae8025001b01a403340098012077c006851f00fd003603c8009800e06140ef400380c601740048057002200ec043800300b6007c0278cf90019007e008803b003e01da008c0570012014414c828500ba004418581fb0182077c01b81c280af036c02e80090006001a028c0db00b5002602e8009000605741d28d0d189a0d1c28f80b88013011c03180510012021c28f826a80130e94001804700120d0a029c2a3053a1fa2004c05109ce0e9402d84eb00060134023807b0626187403e8013009e014c0dc8551029a015c00480cd01ca1f22028c003074a332a022c0af0f3900ae4008807076e0ac2011c04702da00ac030802300ca0144142804480cb00ac01f802302da01340238061014601fc028806519f20112034c3bb0a6e02ea032c51919d101160348065008a0a0450e4069971a2dbc1468a10808b09d40324033806601140ec406596fa092450340398072295202ccb8b14320a045bd404b8a4a2e2a01eca55149a093c529403994a609d452f402f820a00b43fe835f01a600a6292851b13b2029200dc007007e010c01880a30c1201b460684b1019d005e018837506e6149420e8038800f02a400389ed049e27ea005c4d100fd001e054828105c62cf2002c00b1555000e02e815b000a099c68683bf002e000c02c81e50ade02045bb4003800a0134001804902c6012c1ef805d02c6056c002826703a200a400b80071506) (q (ReplayFast.packedGroup 4 0x6f400288488013001402081bd00020024424400180020104023800f130900260008041074a000c09780c912f900160008047001e0014001800704b600fc4308003000e06f412d8027104a0b4c46d81bf05822302001c003008201341234007809a002400387fd0862002c00080b700821fe43d5803f0f76044c2b887e705ca1f52003c007001600042758047074a027411b82f1047a00aa005c007100e003400587fd086202dc01f87ab0f921eec08982a308a20b4c010400d80821fe2005c0410ff20024000803f016e0e943d587bb0f920b4c09782a310c62002004c807000f0004023800e800b00041d2804705bd000606d8005004600040b58058800b008c000816b03be000c02080090a4a00140b581df000e013412383cf050a02f4006823100220b9c47f40018082008c0048001000b00c45f1807f0a3a01e2000c005004600040ef804900060052000c009000a00041e7802300ee149403c40018002002c011804d016e002400980bd0462003417680b1015a23fa009c0230051003602680bd01b9000600580050002000c011804d048e002410985ed03a2056c0b1800d004a0d84082822718e61f52005c0050002008c00480130072084c08d800a802729545298281135d002e00280010006008c02682470012085c10c81d102b6) (ReplayFast.packedGroup 1 0x1200140208003000e002c00081bd01ee33d44bb8bf30b4619dc2b88bc511f60b044a1400b8082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18681 : (runProg 6 (evenMask 217) (s18681,get4 s18681 0) p18681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h44 h60 h63 h64 h76 h80 h94 h99 h103 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s18681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4888 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),(R Z6852 u99 99),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2279,Z3615⟩,⟨⟨(R Z163 u12 12),Z5253,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1380,Z7207,Z1380,Z1380⟩,(R u49 Z2500 49),Z3990⟩,⟨⟨(R u24 Z363 24),Z5489,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1751,(R Z7587 u64 64),Z1751,Z1751⟩,(R u120 Z2773 120),Z4314⟩,⟨⟨Z724,Z5745,Z724,Z724⟩,⟨(R u103 Z2019 103),(R Z7797 u44 44),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z3183 u30 30),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5083,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,(R Z6883 u64 64),Z1065,Z1065⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3710⟩,⟨⟨Z194,Z5313,Z194,Z194⟩,⟨(R u60 Z1428 60),(R Z7325 u44 44),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u49 Z2523 49),Z4030⟩,⟨⟨Z478,(R (R Z5558 u63 63) u127 127),Z478,Z478⟩,⟨Z1821,Z7692,Z1821,Z1821⟩,(R u120 Z2872 120),Z4388⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5868 u63 63) u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u103 Z2060 103),(R (R Z7829 u44 44) u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3353,Z4754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5139,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R Z6983 u99 99),Z1193,Z1193⟩,(R u109 Z2361 109),Z3765⟩,⟨⟨Z286,(R (R Z5351 u63 63) u127 127),Z286,Z286⟩,⟨(R u94 (R u93 Z1531 93) 94),(R Z7494 u44 44),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2558 113),Z4164⟩,⟨⟨(R u76 Z539 76),Z5606,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1865 u99 99),(R Z7736 u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u60 Z2959 60),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z930,(R Z6770 u99 99),Z930,Z930⟩,(R u109 Z2122 109),Z3455,Z4788⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5207 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1278,(R Z7017 u44 44),Z1278,Z1278⟩,(R (R Z2459 u16 16) u64 64),Z3860⟩,⟨⟨Z329,(R (R Z5430 u63 63) u127 127),Z329,Z329⟩,⟨Z1659,Z7541,Z1659,Z1659⟩,(R Z2651 u56 56),Z4234⟩,⟨⟨(R u76 Z600 76),Z5688,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1943,(R Z7758 u64 64),Z1943,Z1943⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z991,(R Z6830 u99 99),Z991,Z991⟩,Z2209,Z3503,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5057,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z6856 u44 44),Z1023,Z1023⟩,(R Z2289 u124 124),Z3633⟩,⟨⟨(R Z167 u12 12),Z5262,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1406,Z7249,Z1406,Z1406⟩,(R u113 Z2508 113),Z3998⟩,⟨⟨Z380,(R (R Z5502 u63 63) u127 127),Z380,Z380⟩,⟨Z1756,(R Z7596 u64 64),Z1756,Z1756⟩,Z2780,Z4334⟩,⟨⟨(R u80 Z759 80),(R (R Z5773 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u103 Z2027 103),(R Z7801 u44 44),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3317,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5091,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1108 24),Z6924,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2332 45),Z3733⟩,⟨⟨(R u65 Z233 65),Z5318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z1445 76),(R Z7355 u44 44),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u49 Z2528 49),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨(R u76 Z498 76),(R (R Z5576 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1828,(R Z7711 u64 64),Z1828,Z1828⟩,(R u120 Z2880 120),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6721,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z7841 u64 64),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z3373,Z4766⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5147 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1202 24),(R Z6992 u99 99),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2381,Z3810⟩,⟨⟨Z292,Z5368,Z292,Z292⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7498,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u49 Z2587 49),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u76 Z545 76),Z5618,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1870,Z7742,Z1870,Z1870⟩,Z2991,Z4494⟩,⟨⟨Z934,Z6798,Z934,Z934⟩,(R Z2157 u44 44),Z3462,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5215,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z7087,Z1321,Z1321⟩,(R u80 Z2470 80),Z3868⟩,⟨⟨(R u103 Z336 103),Z5438,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7545 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2667 120),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u76 Z606 76),(R (R Z5707 u63 63) u127 127),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1957,(R Z7770 u99 99),Z1957,Z1957⟩,(R u60 Z3054 60),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R u24 Z995 24),(R Z6839 u99 99),(R u24 Z995 24),(R u24 Z995 24)⟩,(R Z2236 u99 99),Z3545,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5061,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R Z6862 u64 64),Z1030,Z1030⟩,(R u45 Z2306 45),Z3647⟩,⟨⟨(R u76 Z178 76),Z5278,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1410 u89 89),Z7269,(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2513 113),Z4006⟩,⟨⟨(R u80 Z390 80),Z5519,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1762,(R Z7612 u44 44),Z1762,Z1762⟩,(R u120 (R u103 Z2816 103) 120),Z4350⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5806 u63 63) u127 127),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z2041,(R Z7817 u64 64),Z2041,Z2041⟩,Z3328,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z5104,Z35,Z35⟩,⟨(R (R Z1144 u85 85) u88 88),Z6951,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u45 Z2337 45),Z3741⟩,⟨⟨Z262,Z5329,Z262,Z262⟩,⟨(R u29 Z1473 29),(R Z7377 u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2549 113),Z4130⟩,⟨⟨Z510,Z5589,Z510,Z510⟩,⟨Z1837,(R Z7716 u44 44),Z1837,Z1837⟩,(R u120 (R Z2890 u88 88) 120),Z4435⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6725,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u120 Z2072 120),Z3412,Z4771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5164 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1207 24),(R Z7000 u64 64),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u45 Z2395 45),Z3820⟩,⟨⟨Z297,Z5401,Z297,Z297⟩,⟨(R u29 Z1555 29),Z7517,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),Z4194⟩,⟨⟨Z554,Z5645,Z554,Z554⟩,⟨(R u109 Z1906 109),Z7746,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2995 u124 124),Z4520⟩,⟨⟨Z967,(R Z6805 u64 64),Z967,Z967⟩,Z2177,Z3489,Z4808⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5224,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1330 u30 30),(R Z7130 u44 44),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u80 Z2476 80),Z3876⟩,⟨⟨(R u103 Z345 103),Z5447,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1712,(R Z7550 u44 44),Z1712,Z1712⟩,(R (R Z2731 u85 85) u125 125),Z4262⟩,⟨⟨(R u76 Z611 76),Z5718,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1971,(R (R Z7776 u44 44) u99 99),Z1971,Z1971⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4604⟩,⟨⟨Z999,Z6843,Z999,Z999⟩,(R Z2240 u99 99),Z3566,(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5072 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u88 88),(R (R Z6868 u44 44) u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2315 109),Z3672⟩,⟨⟨(R u76 Z185 76),Z5301,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u60 Z1417 60),(R Z7291 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2518 113),Z4022⟩,⟨⟨(R u1 Z408 1),Z5537,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1789,(R (R Z7617 u44 44) u64 64),Z1789,Z1789⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z5846 u63 63) u127 127),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7821 u44 44),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3339,(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5126 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1152 24),(R Z6958 u64 64),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u109 Z2357 109),Z3760⟩,⟨⟨Z270,Z5341,Z270,Z270⟩,⟨(R u94 (R u93 Z1527 93) 94),(R (R Z7382 u44 44) u64 64),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2553 113),Z4146⟩,⟨⟨(R Z533 u12 12),Z5598,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1859,(R Z7732 u64 64),Z1859,Z1859⟩,(R u113 Z2933 113),Z4450⟩,⟨⟨Z907,(R Z6739 u99 99),Z907,Z907⟩,(R u109 Z2110 109),Z3427,Z4782⟩⟩,⟨⟨⟨Z88,(R (R Z5182 u63 63) u127 127),Z88,Z88⟩,⟨(R u24 Z1215 24),Z7013,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 Z2421 109),Z3825⟩,⟨⟨Z314,(R (R Z5411 u63 63) u127 127),Z314,Z314⟩,⟨Z1606,(R Z7531 u99 99),Z1606,Z1606⟩,(R u113 Z2614 113),Z4210⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5654,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1924,(R Z7750 u44 44),Z1924,Z1924⟩,(R u60 Z3009 60),Z4536⟩,⟨⟨Z986,(R Z6811 u44 44),Z986,Z986⟩,Z2186,Z3496,Z4821⟩⟩,⟨⟨⟨Z141,Z5240,Z141,Z141⟩,⟨Z1360,(R Z7152 u44 44),Z1360,Z1360⟩,(R u80 Z2481 80),Z3881⟩,⟨⟨Z354,Z5462,Z354,Z354⟩,⟨Z1736,Z7580,Z1736,Z1736⟩,(R u120 Z2762 120),Z4296⟩,⟨⟨Z671,Z5733,Z671,Z671⟩,⟨Z1975,(R (R Z7780 u44 44) u99 99),Z1975,Z1975⟩,(R u45 (R u29 Z3115 29) 45),Z4654⟩,⟨⟨Z1003,(R Z6848 u99 99),Z1003,Z1003⟩,(R u76 Z2272 76),Z3591,(R (R Z4858 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4893 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1008 24),(R Z6853 u99 99),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u76 Z2281 76),Z3618⟩,⟨⟨Z164,(R (R Z5257 u63 63) u127 127),Z164,Z164⟩,⟨Z1383,(R Z7220 u44 44),Z1383,Z1383⟩,(R u49 Z2502 49),Z3992⟩,⟨⟨(R u24 Z365 24),(R (R Z5493 u63 63) u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1753,(R Z7588 u99 99),Z1753,Z1753⟩,(R u120 Z2774 120),Z4318⟩,⟨⟨(R Z745 u16 16),(R (R Z5746 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z7798 u44 44),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,(R Z3205 u125 125),Z4674⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5086,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z6893,Z1095,Z1095⟩,Z2329,Z3715⟩,⟨⟨(R u1 Z195 1),Z5314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 Z1431 60),Z7345,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2525 49),Z4032⟩,⟨⟨(R Z483 u12 12),Z5567,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1822,(R (R Z7698 u44 44) u99 99),Z1822,Z1822⟩,(R u120 Z2874 120),Z4402⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z6375 u44 44),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 Z2061 103),(R Z7830 u44 44),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3355,Z4756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5141,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z6984,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u109 Z2362 109),Z3793⟩,⟨⟨Z287,Z5354,Z287,Z287⟩,⟨(R u94 (R u93 Z1532 93) 94),Z7495,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u49 Z2578 49),Z4166⟩,⟨⟨(R u76 Z542 76),(R (R Z5607 u63 63) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1866 u99 99),(R Z7737 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u60 Z2962 60),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z931,Z6793,Z931,Z931⟩,(R u109 Z2128 109),Z3456,Z4790⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5208,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R Z7019 u44 44),Z1307,Z1307⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3861⟩,⟨⟨(R u103 Z330 103),Z5432,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7542,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2660 120),Z4236⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5691,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1946,(R Z7765 u64 64),Z1946,Z1946⟩,(R (R Z3048 u124 124) u127 127),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z992,Z6831,Z992,Z992⟩,(R Z2210 u44 44),Z3505,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5058,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1024,Z6857,Z1024,Z1024⟩,(R u45 Z2297 45),Z3637⟩,⟨⟨(R u76 Z172 76),Z5266,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z7250 u44 44),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u113 Z2509 113),Z3999⟩,⟨⟨(R u80 Z381 80),(R (R Z5508 u63 63) u127 127),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1759,(R (R Z7598 u44 44) u99 99),Z1759,Z1759⟩,Z2785,Z4336⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z5782 u63 63) u127 127),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z7802 u44 44) u64 64),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,Z3318,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5095,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1111 24),(R Z6925 u44 44),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u45 Z2333 45),Z3735⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5322,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u76 Z1447 76),(R (R Z7363 u44 44) u99 99),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u49 Z2529 49),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R u76 Z499 76),(R (R Z5580 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1830,(R Z7712 u44 44),Z1830,Z1830⟩,(R u120 Z2883 120),Z4422⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6722 u99 99),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z7842 u64 64),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,Z3375,(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5155,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1203 24),Z6993,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2382,Z3811⟩,⟨⟨Z294,Z5371,Z294,Z294⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7500 u64 64),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u49 Z2588 49),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u76 Z547 76),Z5633,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1871,Z7743,Z1871,Z1871⟩,Z2992,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z936,(R Z6799 u44 44),Z936,Z936⟩,(R Z2159 u44 44),Z3463,Z4799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5216,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,Z7120,Z1322,Z1322⟩,(R u80 Z2471 80),Z3873⟩,⟨⟨(R u103 Z341 103),Z5441,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7546 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2673 120),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5710,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1966,(R Z7773 u99 99),Z1966,Z1966⟩,(R u60 Z3056 60),Z4596⟩,⟨⟨(R u24 Z996 24),Z6840,(R u24 Z996 24),(R u24 Z996 24)⟩,(R Z2237 u99 99),Z3546,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5062,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R Z6863 u44 44),Z1031,Z1031⟩,(R u45 Z2312 45),Z3649⟩,⟨⟨(R u76 Z181 76),(R (R Z5284 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1413,(R Z7271 u64 64),Z1413,Z1413⟩,(R u113 Z2514 113),Z4014⟩,⟨⟨(R u80 Z394 80),(R (R Z5520 u63 63) u127 127),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1763,(R Z7613 u44 44),Z1763,Z1763⟩,(R u120 Z2817 120),Z4352⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5810 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z2043,(R Z7818 u44 44),Z2043,Z2043⟩,Z3331,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5110,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R Z6952 u44 44),Z1148,Z1148⟩,(R u45 Z2338 45),Z3756⟩,⟨⟨Z263,Z5335,Z263,Z263⟩,⟨(R u29 Z1475 29),(R Z7378 u44 44),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2550 113),Z4138⟩,⟨⟨Z512,Z5591,Z512,Z512⟩,⟨(R Z1840 u44 44),(R (R Z7717 u44 44) u64 64),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u120 (R Z2891 u88 88) 120),Z4436⟩,⟨⟨Z894,Z6728,Z894,Z894⟩,(R u120 Z2073 120),Z3413,Z4773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5176,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1209 24),(R (R Z7002 u44 44) u99 99),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u109 Z2409 109),Z3821⟩,⟨⟨Z299,(R (R Z5402 u63 63) u127 127),Z299,Z299⟩,⟨(R u29 Z1556 29),(R Z7521 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113),Z4198⟩,⟨⟨Z556,(R (R Z5646 u63 63) u127 127),Z556,Z556⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7747 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2996 u124 124),Z4526⟩,⟨⟨Z970,Z6807,Z970,Z970⟩,Z2183,Z3491,Z4811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5230,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 Z1351 94),(R (R Z7138 u44 44) u99 99),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u80 Z2477 80),Z3877⟩,⟨⟨(R u103 Z346 103),(R (R Z5453 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1723,(R (R Z7551 u44 44) u64 64),Z1723,Z1723⟩,Z2734,Z4266⟩,⟨⟨(R u76 Z615 76),Z5720,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1972,(R (R Z7777 u44 44) u99 99),Z1972,Z1972⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4614⟩,⟨⟨(R u24 Z1000 24),Z6845,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R Z2241 u99 99),Z3575,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5073,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1038 u88 88),Z6871,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2318 109),Z3675⟩,⟨⟨Z186,(R (R Z5302 u63 63) u127 127),Z186,Z186⟩,⟨(R u60 Z1420 60),Z7312,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2519 113),Z4024⟩,⟨⟨(R u65 Z441 65),Z5540,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1791 u39 39),(R Z7622 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u120 Z2867 120),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z5852 u63 63) u127 127),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u103 Z2057 103),(R (R Z7822 u44 44) u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3341,Z4751⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5133,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),Z6963,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2358 109),Z3762⟩,⟨⟨Z277,Z5345,Z277,Z277⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z7396 u64 64),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2554 113),Z4150⟩,⟨⟨(R Z535 u12 12),Z5599,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1860,(R Z7733 u99 99),Z1860,Z1860⟩,Z2946,Z4452⟩,⟨⟨Z920,Z6740,Z920,Z920⟩,(R u109 Z2115 109),Z3451,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5186 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1218 24),Z7014,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3830⟩,⟨⟨Z317,(R (R Z5417 u63 63) u127 127),Z317,Z317⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z7532 u44 44) u99 99),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u113 Z2616 113),Z4220⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5658,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1936,(R Z7751 u44 44),Z1936,Z1936⟩,Z3041,Z4545⟩,⟨⟨Z988,Z6813,Z988,Z988⟩,Z2187,Z3498,Z4824⟩⟩,⟨⟨⟨Z147,Z5245,Z147,Z147⟩,⟨Z1368,(R Z7156 u44 44),Z1368,Z1368⟩,Z2482,Z3978⟩,⟨⟨(R u24 Z356 24),(R (R Z5463 u63 63) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1737,(R Z7581 u44 44),Z1737,Z1737⟩,(R u120 Z2763 120),Z4306⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5736,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1976,(R (R (R Z7781 u44 44) u64 64) u99 99),Z1976,Z1976⟩,Z3158,Z4656⟩,⟨⟨Z1004,(R (R Z6849 u44 44) u99 99),Z1004,Z1004⟩,Z2273,Z3596,(R (R Z4867 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4897 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,(R Z6854 u99 99),Z1018,Z1018⟩,(R u76 Z2283 76),Z3619⟩,⟨⟨(R Z165 u12 12),Z5259,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1394,Z7240,Z1394,Z1394⟩,(R u49 Z2505 49),Z3994⟩,⟨⟨(R u24 Z369 24),Z5494,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1754,Z7589,Z1754,Z1754⟩,(R u120 Z2775 120),Z4322⟩,⟨⟨(R Z747 u16 16),(R (R Z5752 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z7799 u44 44),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,(R u120 Z3304 120),Z4676⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5087 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1098 24),Z6909,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u45 Z2330 45),Z3716⟩,⟨⟨(R u65 Z221 65),Z5315,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1434 u12 12),(R Z7346 u44 44),(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R u49 Z2526 49),Z4042⟩,⟨⟨(R u76 Z488 76),(R (R Z5571 u63 63) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1824,(R Z7705 u44 44),Z1824,Z1824⟩,(R u120 Z2877 120),Z4414⟩,⟨⟨(R u80 Z827 80),Z6713,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z7831 u44 44) u64 64),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z3357,Z4757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5143,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R Z6985 u44 44),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u109 Z2363 109),Z3794⟩,⟨⟨Z288,(R (R Z5362 u63 63) u127 127),Z288,Z288⟩,⟨(R u94 (R u93 Z1533 93) 94),Z7496,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u49 Z2579 49),Z4170⟩,⟨⟨(R u76 Z543 76),Z5610,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1867 u99 99),(R (R Z7740 u64 64) u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2965,Z4470⟩,⟨⟨Z932,Z6795,Z932,Z932⟩,Z2136,Z3458,Z4794⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5209,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1310,(R Z7020 u44 44),Z1310,Z1310⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3864⟩,⟨⟨(R u103 Z333 103),Z5434,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7543,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2661 120),Z4246⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5697 u63 63) u127 127),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1948,(R Z7767 u64 64),Z1948,Z1948⟩,(R Z3049 u124 124),Z4582⟩,⟨⟨Z993,Z6834,Z993,Z993⟩,Z2218,Z3506,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5059,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1025,Z6860,Z1025,Z1025⟩,(R u45 Z2302 45),Z3641⟩,⟨⟨(R u76 Z175 76),(R (R Z5267 u63 63) u127 127),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1408 u89 89) u95 95),(R (R Z7258 u44 44) u99 99),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u113 Z2510 113),Z4000⟩,⟨⟨(R u80 Z384 80),Z5514,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1760,(R Z7605 u44 44),Z1760,Z1760⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),Z4342⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5788 u63 63) u127 127),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z7807 u64 64),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z3319,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6927,Z1114,Z1114⟩,(R u45 Z2335 45),Z3738⟩,⟨⟨Z247,Z5325,Z247,Z247⟩,⟨(R u76 Z1453 76),(R Z7370 u44 44),(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u49 Z2530 49),Z4122⟩,⟨⟨(R u76 Z500 76),(R (R Z5586 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1831,(R Z7713 u44 44),Z1831,Z1831⟩,(R u120 (R Z2888 u88 88) 120),Z4426⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6723,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u120 Z2068 120),(R Z7852 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3378,Z4769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5156 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1204 24),(R Z6994 u44 44),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u45 Z2383 45),Z3813⟩,⟨⟨Z295,(R (R Z5372 u63 63) u127 127),Z295,Z295⟩,⟨(R u94 Z1552 94),Z7514,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u49 Z2589 49),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u76 Z548 76),(R (R Z5637 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7744,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2993 u124 124),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z959,Z6801,Z959,Z959⟩,Z2164,Z3467,Z4802⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5220,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,(R Z7121 u44 44),Z1323,Z1323⟩,Z2472,Z3874⟩,⟨⟨(R u103 Z342 103),(R (R Z5442 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7547 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2678 u124 124),Z4254⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z5715,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1968,(R Z7774 u99 99),Z1968,Z1968⟩,(R u60 Z3061 60),Z4599⟩,⟨⟨Z997,(R Z6841 u44 44),Z997,Z997⟩,Z2238,Z3550,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5066,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R Z6866 u44 44),Z1035,Z1035⟩,(R u109 Z2313 109),Z3651⟩,⟨⟨(R u76 Z182 76),Z5296,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1414,(R Z7272 u44 44),Z1414,Z1414⟩,(R u113 Z2515 113),Z4016⟩,⟨⟨(R u80 Z397 80),Z5522,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1787 u39 39),(R Z7615 u44 44),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u120 (R u103 Z2819 103) 120),Z4361⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5816 u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z2045,(R Z7819 u44 44),Z2045,Z2045⟩,Z3333,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5114 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1149 24),Z6954,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u45 Z2339 45),Z3758⟩,⟨⟨Z267,(R (R Z5339 u63 63) u127 127),Z267,Z267⟩,⟨(R u29 Z1476 29),(R Z7380 u44 44),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2551 113),Z4139⟩,⟨⟨Z525,Z5593,Z525,Z525⟩,⟨Z1857,(R Z7722 u64 64),Z1857,Z1857⟩,(R u120 (R Z2892 u88 88) 120),Z4442⟩,⟨⟨Z904,Z6729,Z904,Z904⟩,(R u120 Z2075 120),Z3417,Z4774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5177 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1212 24),(R Z7009 u44 44),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u109 (R u103 Z2410 103) 109),Z3823⟩,⟨⟨Z300,(R (R Z5407 u63 63) u127 127),Z300,Z300⟩,⟨(R u29 Z1565 29),Z7523,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2605 113),Z4202⟩,⟨⟨Z557,(R (R Z5652 u63 63) u127 127),Z557,Z557⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7748 u44 44),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2998 u124 124),Z4530⟩,⟨⟨Z983,(R Z6809 u99 99),Z983,Z983⟩,Z2184,Z3493,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5234 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,(R Z7145 u44 44),Z1353,Z1353⟩,(R u80 Z2479 80),Z3878⟩,⟨⟨Z347,Z5457,Z347,Z347⟩,⟨Z1725,(R Z7556 u64 64),Z1725,Z1725⟩,Z2754,Z4280⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5723,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1973,(R (R Z7778 u44 44) u99 99),Z1973,Z1973⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u24 Z1001 24),Z6846,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2269,Z3582,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5077,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),(R Z6873 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2319 109),Z3691⟩,⟨⟨(R u76 Z187 76),(R (R Z5306 u63 63) u127 127),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u60 Z1422 60),(R Z7313 u44 44),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2521 113),Z4026⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5541 u63 63) u127 127),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1818,Z7689,Z1818,Z1818⟩,(R u120 Z2868 120),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z5856 u63 63) u127 127),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u103 Z2058 103),(R Z7824 u44 44),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3351,Z4752⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5137 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1155 24),Z6966,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2359 109),Z3763⟩,⟨⟨Z282,Z5347,Z282,Z282⟩,⟨(R u94 (R u93 Z1529 93) 94),Z7490,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u113 Z2555 113),Z4155⟩,⟨⟨(R Z536 u12 12),Z5601,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1861,(R (R Z7734 u44 44) u99 99),Z1861,Z1861⟩,(R u60 Z2947 60),Z4462⟩,⟨⟨Z922,(R Z6741 u44 44),Z922,Z922⟩,(R u109 Z2116 109),Z3452,Z4784⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5192 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z7015 u64 64),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,Z2435,Z3854⟩,⟨⟨(R Z324 u39 39),Z5420,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z7539 u44 44),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,Z2628,Z4226⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5661,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1937,(R Z7752 u44 44),Z1937,Z1937⟩,Z3045,Z4546⟩,⟨⟨Z989,Z6815,Z989,Z989⟩,Z2188,Z3500,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨Z160,(R (R Z5246 u63 63) u127 127),Z160,Z160⟩,⟨Z1369,(R (R Z7157 u44 44) u64 64),Z1369,Z1369⟩,(R u49 Z2490 49),Z3982⟩,⟨⟨Z357,(R (R Z5472 u63 63) u127 127),Z357,Z357⟩,⟨Z1749,Z7582,Z1749,Z1749⟩,(R u120 Z2764 120),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5737 u63 63) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u103 Z2007 103),(R (R Z7786 u64 64) u99 99),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R Z3181 u30 30) u64 64),Z4666⟩,⟨⟨Z1005,(R Z6850 u99 99),Z1005,Z1005⟩,(R u76 Z2275 76),Z3613,(R (R Z4875 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4903 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,(R (R Z6855 u64 64) u99 99),Z1019,Z1019⟩,(R u76 Z2286 76),Z3620⟩,⟨⟨(R Z166 u12 12),Z5261,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1395,(R Z7241 u44 44),Z1395,Z1395⟩,(R u113 Z2506 113),Z3997⟩,⟨⟨(R u24 Z372 24),(R (R Z5498 u63 63) u127 127),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1755,(R Z7590 u44 44),Z1755,Z1755⟩,(R u120 Z2776 120),Z4330⟩,⟨⟨(R Z748 u16 16),Z5759,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z7800 u44 44),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,(R (R Z3313 u124 124) u127 127),Z4686⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1107 24),Z6912,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u45 Z2331 45),Z3718⟩,⟨⟨(R u65 Z227 65),Z5316,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z1442 76),Z7354,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u49 Z2527 49),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R u76 Z489 76),Z5572,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1825,Z7707,Z1825,Z1825⟩,(R u120 Z2878 120),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6720,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2063 103),(R (R Z7832 u44 44) u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3359,Z4761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5146,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z6987,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R u109 Z2364 109),Z3799⟩,⟨⟨Z289,Z5366,Z289,Z289⟩,⟨(R u94 (R u93 Z1534 93) 94),Z7497,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u49 Z2586 49),Z4182⟩,⟨⟨(R u76 Z544 76),(R (R Z5616 u63 63) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1869 u99 99),(R Z7741 u44 44),(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2982,Z4486⟩,⟨⟨Z933,(R Z6797 u99 99),Z933,Z933⟩,Z2156,Z3460,Z4797⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5211,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1311,Z7082,Z1311,Z1311⟩,(R u80 Z2468 80),Z3866⟩,⟨⟨(R u103 Z335 103),Z5436,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7544,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 Z2666 120),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z5701 u63 63) u127 127),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1956,(R (R Z7769 u44 44) u99 99),Z1956,Z1956⟩,(R (R Z3050 u124 124) u127 127),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u24 Z994 24),Z6836,(R u24 Z994 24),(R u24 Z994 24)⟩,Z2231,Z3522,(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5060,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1029,Z6861,Z1029,Z1029⟩,(R u45 Z2303 45),Z3642⟩,⟨⟨(R u76 Z176 76),(R (R Z5276 u63 63) u127 127),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z7265 u44 44),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u113 Z2512 113),Z4002⟩,⟨⟨Z386,Z5516,Z386,Z386⟩,⟨Z1761,(R Z7611 u64 64),Z1761,Z1761⟩,(R (R Z2810 u39 39) u56 56),Z4347⟩,⟨⟨(R u80 Z806 80),Z5800,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z2030,(R Z7816 u64 64),Z2030,Z2030⟩,Z3323,Z4702⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5101 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z6946,Z1140,Z1140⟩,(R u45 Z2336 45),Z3739⟩,⟨⟨Z261,(R (R Z5326 u63 63) u127 127),Z261,Z261⟩,⟨(R u76 Z1456 76),Z7374,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u49 Z2532 49),Z4126⟩,⟨⟨(R u76 Z501 76),Z5588,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1834,(R Z7715 u44 44),Z1834,Z1834⟩,(R u120 (R Z2889 u88 88) 120),Z4430⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6724 u44 44),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2069,Z3382,Z4770⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1206 24),Z6998,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u45 Z2386 45),Z3818⟩,⟨⟨Z296,Z5398,Z296,Z296⟩,⟨(R u29 Z1554 29),Z7516,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z4190⟩,⟨⟨Z551,Z5638,Z551,Z551⟩,⟨(R u109 Z1905 109),Z7745,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2994 u124 124),Z4517⟩,⟨⟨Z960,Z6803,Z960,Z960⟩,Z2176,Z3488,Z4806⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5221 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,Z7129,Z1327,Z1327⟩,(R u80 Z2474 80),Z3875⟩,⟨⟨(R u103 Z344 103),Z5443,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7549 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2682 49),Z4258⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R Z5716 u63 63) u127 127),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1969,(R (R Z7775 u64 64) u99 99),Z1969,Z1969⟩,(R u60 Z3067 60),Z4602⟩,⟨⟨Z998,Z6842,Z998,Z998⟩,(R Z2239 u99 99),Z3553,Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R Z6867 u44 44),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2314 109),Z3656⟩,⟨⟨(R u76 Z184 76),(R (R Z5297 u63 63) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1415,(R Z7275 u44 44),Z1415,Z1415⟩,(R u113 Z2516 113),Z4021⟩,⟨⟨(R Z402 u88 88),(R (R Z5531 u63 63) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1788 u39 39),(R Z7616 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 Z2820 120),Z4362⟩,⟨⟨(R u80 Z812 80),Z5845,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z2048,(R Z7820 u44 44),Z2048,Z2048⟩,Z3337,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5125,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1151 24),Z6956,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u109 Z2356 109),Z3759⟩,⟨⟨Z269,Z5340,Z269,Z269⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z7381 u44 44),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2552 113),Z4142⟩,⟨⟨Z531,Z5596,Z531,Z531⟩,⟨Z1858,(R Z7731 u64 64),Z1858,Z1858⟩,(R u113 Z2921 113),Z4447⟩,⟨⟨Z906,(R Z6730 u64 64),Z906,Z906⟩,(R u45 Z2084 45),Z3422,Z4777⟩⟩,⟨⟨⟨Z87,Z5178,Z87,Z87⟩,⟨(R u24 Z1213 24),Z7011,(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3824⟩,⟨⟨Z308,Z5410,Z308,Z308⟩,⟨(R u29 Z1567 29),(R Z7524 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2612 113),Z4206⟩,⟨⟨Z564,Z5653,Z564,Z564⟩,⟨(R u109 Z1917 109),(R Z7749 u44 44),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2999,Z4531⟩,⟨⟨Z985,Z6810,Z985,Z985⟩,Z2185,Z3495,Z4815⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1357 u89 89),(R Z7151 u64 64),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u80 Z2480 80),Z3879⟩,⟨⟨Z353,Z5459,Z353,Z353⟩,⟨Z1735,(R Z7565 u64 64),Z1735,Z1735⟩,(R Z2757 u56 56),Z4294⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5724 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1974,(R (R Z7779 u44 44) u99 99),Z1974,Z1974⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u24 Z1002 24),(R Z6847 u64 64),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2270,Z3589,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5079,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R Z6882 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2322 109),Z3708⟩,⟨⟨Z190,(R (R Z5312 u63 63) u127 127),Z190,Z190⟩,⟨(R u60 Z1426 60),Z7315,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2522,Z4028⟩,⟨⟨Z459,Z5542,Z459,Z459⟩,⟨Z1819,(R Z7690 u44 44),Z1819,Z1819⟩,(R u120 Z2871 120),Z4386⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5862 u63 63) u127 127),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z7826 u44 44) u64 64),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z3352,Z4753⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5138,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1158 24),Z6982,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2360 109),Z3764⟩,⟨⟨Z283,Z5350,Z283,Z283⟩,⟨(R u94 (R u93 Z1530 93) 94),Z7493,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2556 113),Z4162⟩,⟨⟨(R Z537 u12 12),Z5603,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1863,(R Z7735 u99 99),Z1863,Z1863⟩,(R u60 Z2958 60),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z923,(R Z6747 u64 64),Z923,Z923⟩,(R u109 Z2121 109),Z3454,Z4785⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5202,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),(R Z7016 u44 44),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3859⟩,⟨⟨(R Z325 u39 39),Z5426,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z7540,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R u60 Z2648 60),Z4230⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R (R Z5662 u63 63) u127 127),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1940,(R (R Z7753 u44 44) u64 64),Z1940,Z1940⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u24 Z990 24),(R Z6817 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2189,Z3501,Z4826⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5249,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1370,(R Z7181 u44 44),Z1370,Z1370⟩,(R u49 Z2493 49),Z3986⟩,⟨⟨(R u24 Z359 24),(R (R Z5480 u63 63) u127 127),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1750,Z7583,Z1750,Z1750⟩,(R u120 Z2772 120),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u80 Z708 80),(R (R Z5742 u63 63) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u103 Z2013 103),(R (R Z7796 u64 64) u99 99),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u24 Z1006 24),(R Z6851 u99 99),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u76 Z2277 76),Z3614,Z4887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18681 ok18681)
