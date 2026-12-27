import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s41106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548160517701820) (lf 882780299124572168) (lf 57349)) (node (lf 3691372583) (lf 954862082686738484) (lf 828753596807315494) (lf 3691372583)) (node (lf 9298023808193998979228) (lf 95669054717996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353229) (lf 1130494775464869902) (lf 16980353229) (lf 16980353229))) (node (node (lf 13355901063) (lf 3309861) (lf 828739302619283468) (lf 13355901063)) (node (lf 130304007577741) (lf 15033172035) (lf 8560181070686570725444) (lf 130304007577741)) (node (lf 14430036103) (lf 116559910174766) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 1130531060825522212) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 3473749) (lf 1107963581578215438) (lf 26939175837705)) (node (lf 1482805) (lf 954873077803057168) (lf 1482805) (lf 1482805)) (node (lf 1062962225558880396) (lf 7896161332227578953792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 107758045659163) (lf 1957999) (lf 1957999))) (node (node (lf 1237141) (lf 3244417) (lf 9076843001849941131286) (lf 1237141)) (node (lf 4362543159) (lf 7822338307344378200092) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 1130484879457419272) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 630578719991365640) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1062924286098604040) (lf 1335431)) (node (lf 3825606695) (lf 918839882200670272) (lf 9076861025044543668262) (lf 3825606695)) (node (lf 4362592305) (lf 9298023798844391161900) (lf 4362592305) (lf 4362592305)) (node (lf 53332555800657) (lf 738675560972320788) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476770955) (lf 3457327) (lf 9076861010750892507148) (lf 11476770955)) (node (lf 61026049777679) (lf 1134992876326060048) (lf 1107994367903793222) (lf 61026049777679)) (node (lf 44535120437257) (lf 7527172400960118521908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 91269867700262) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465171) (lf 3375457) (lf 9076536755975767752724) (lf 29139004465171)) (node (lf 103916265447589) (lf 14227767312) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 7896125307828606435400) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709681) (lf 138001997561926) (lf 15906709681) (lf 15906709681))) (node (node (lf 1269899) (lf 548880) (lf 792723700276658212) (lf 1269899)) (node (lf 16711622837) (lf 123155772080156) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 85221278679048) (lf 53332287332425) (lf 53332287332425)) (node (lf 1117028513516142774) (lf 8707502788712033533960) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 6789068428839538032652) (lf 4630683653)) (node (lf 10920940896786177097736) (lf 963880284506996808) (lf 8560181059691454447664) (lf 10920940896786177097736)) (node (lf 1728707) (lf 117659287601196) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1107970730417373204) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3408193) (lf 8560027918612425900046) (lf 112711552835723)) (node (lf 131404458746023) (lf 11543085072) (lf 1062977062656868440) (lf 131404458746023)) (node (lf 110514207752328) (lf 136351522422836) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712016073) (lf 96767425773616) (lf 16712016073) (lf 16712016073))) (node (node (lf 14295474325) (lf 3309933) (lf 1071938082557329428) (lf 14295474325)) (node (lf 31339772698647) (lf 6715389547731715719196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 7896161338824648720460) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 135250333057104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 882795692824231972) (lf 10551960982613777399830)) (node (lf 1564851) (lf 7527082316872943042590) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643)) (node (lf 8121131097) (lf 738665111048454152) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 8707601870102859120652) (lf 2617319431)) (node (lf 59926403915789) (lf 963886874261880867) (lf 8707746009480191049784) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 7822284274044454305838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 1130494776941264932) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750411) (lf 3293511) (lf 792711605648752654) (lf 25840603750411)) (node (lf 3288702993) (lf 1135006070465789968) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 117659958689846) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 1130512370469748792) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256777044239291965446) (lf 3228023) (lf 792716003158392854) (lf 10256777044239291965446)) (node (lf 135802102669463) (lf 7527082315773431414812) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 9298276022413756923988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 1108013062084804712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1107975676206186532) (lf 1351843)) (node (lf 4094074925) (lf 9150503881753393463326) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 137998105182220) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933496) (lf 7231916385199915925512) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 155655) (lf 8389402689) (lf 9002893888271801679880) (lf 155655)) (node (lf 100617059360903) (lf 12080930868) (lf 882796792335859750) (lf 100617059360903)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 882790748645785614) (lf 1826911) (lf 1826911))) (node (node (lf 1140924423) (lf 3260711) (lf 9002839847275296391180) (lf 1140924423)) (node (lf 130304812884109) (lf 16643981379) (lf 1062957271447371844) (lf 130304812884109)) (node (lf 44535120453701) (lf 123156980039726) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1107975678689460260) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035244958226898321416) (lf 3490135) (lf 1107963581578280974) (lf 10035244958226898321416)) (node (lf 31339638464533) (lf 1135017065582231568) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 116561118134336) (lf 16040681671) (lf 16040681671)) (node (lf 201218077802542) (lf 1044942876092203076) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 1515671) (lf 95668450738192) (lf 7231871364596804927524) (lf 1515671)) (node (lf 66524816023605) (lf 9298077833243826683932) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553951430) (lf 747682759421771784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13798705064518622036022) (lf 9076428662987640897544) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 1597579) (lf 3482023) (lf 9003056017858387312648) (lf 1597579)) (node (lf 7046897703) (lf 1008913531800387648) (lf 828759094365454384) (lf 7046897703)) (node (lf 12953575601) (lf 7822338316140471222316) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 828747553519894548) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3506485) (lf 6789068429939049660430) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1008893184392282128) (lf 1098987168514900038) (lf 91277957943850287122169870)) (node (lf 57730333810761) (lf 8265060178308352278580) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 1062940781927301158) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182836931262867980292) (lf 3539297) (lf 747678907372978196) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 1135030259721961488) (lf 103915996881045) (lf 103915996881045)) (node (lf 1513262256791060552) (lf 7896161336625625464904) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15973843120) (lf 1130533262130511942) (lf 15973843120) (lf 15973843120))) (node (node (lf 10478164998020038606860) (lf 918823944650850332) (lf 9002803831672416895012) (lf 10478164998020038606860)) (node (lf 499755) (lf 7084324430306089467934) (lf 499755) (lf 499755)) (node (lf 12691792317210438565960) (lf 1062934733338279944) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1112522164304265398) (lf 6493920521460625080328) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 6051207673089068548108) (lf 11074084997)) (node (lf 7181033515) (lf 954875276826345507) (lf 1044931877553176624) (lf 7181033515)) (node (lf 97926090784102505085681668) (lf 136350985551916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 828747553654112278) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3522881) (lf 6494001589552452780046) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 954858784151683088) (lf 1108015258624950360) (lf 8781442908838841073806)) (node (lf 127556839309448) (lf 105565330604086) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040960235) (lf 1130531061630828592) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3244399) (lf 6493992586751244533782) (lf 99516339626117)) (node (lf 65424633159703) (lf 7895981168451274506268) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 116561923440716) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415221) (lf 138004279394392) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819095695) (lf 10603749406) (lf 891802891542118436) (lf 12819095695)) (node (lf 1466539) (lf 7896026205547059920926) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 66528305946681) (lf 9002749773083725561864) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 7231871351402665394188) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 1117009263874179107) (lf 9076689898154307928120) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 9298023799943902789678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 828752501791981604) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480971) (lf 3391821) (lf 828740402667782158) (lf 10671480971)) (node (lf 11879702701) (lf 918834384642424848) (lf 11879702701) (lf 11879702701)) (node (lf 100344237589254090412032012) (lf 136351656640566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 138001058037816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546503) (lf 3342711) (lf 7305739397988488773654) (lf 10671546503)) (node (lf 135802505322663) (lf 9297969746852769595420) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 9298276023513268551766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 1108015261108060268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351717) (lf 810743601377476654) (lf 9076861023945032040484) (lf 1351717)) (node (lf 8389107757) (lf 116558836432926) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1044920335097200652) (lf 8389369941) (lf 8389369941)) (node (lf 1007731) (lf 8560081958509419560968) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 8707754990291166740488) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 864791188510081078) (lf 91265371340838) (lf 1035927981531652258)) (node (lf 12953575607) (lf 8264961094718503436332) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 85221681332238) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004103) (lf 3522857) (lf 891789697939456012) (lf 13490004103)) (node (lf 8707709976289488486540) (lf 16913031292) (lf 1071964470836396100) (lf 8707709976289488486540)) (node (lf 48933703852103) (lf 8264961099116549947444) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 828753601303609382) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3277145) (lf 6493992585651732906004) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1008918473160097808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966907023) (lf 117660629778496) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 1130534361507938372) (lf 1958119) (lf 1958119))) (node (node (lf 12416360585) (lf 105557613084688) (lf 8560036937906308562980) (lf 12416360585)) (node (lf 106115288719541) (lf 9150539909450900865052) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 828747552714588168) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538391) (lf 6124958618387998687240) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1089541) (lf 3211529) (lf 6493893502061884063756) (lf 1089541)) (node (lf 7046832165) (lf 12886237248) (lf 9076626843361478115376) (lf 7046832165)) (node (lf 869299194305118384) (lf 9298077842039919706156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876647) (lf 85222083985428) (lf 876647) (lf 876647))) (node (node (lf 15944059559941) (lf 3506487) (lf 9076473702282449567758) (lf 15944059559941)) (node (lf 105015240155303) (lf 864785690750451728) (lf 127550328864848) (lf 105015240155303)) (node (lf 99135164195684672269221896) (lf 8265096207105371308084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1098969578946330662) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645553156100) (lf 3178857) (lf 7231952420594004721684) (lf 10182981059645553156100)) (node (lf 9002857885867424759972) (lf 16912449552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 10402594896) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861581) (lf 1134996726765027356) (lf 828752496758816804) (lf 12684861581)) (node (lf 417835) (lf 7895981169550786134046) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1098963530357309448) (lf 778333) (lf 778333)) (node (lf 66528440393817) (lf 666607517547266056) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 6125057699778824273932) (lf 13221601413)) (node (lf 11745452171) (lf 1008918473160097859) (lf 1062946276331159600) (lf 11745452171)) (node (lf 117111747322053) (lf 9297969756748374245422) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 137998776270870) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707914) (lf 3227973) (lf 747675609374965774) (lf 918828892453707914)) (node (lf 1450033) (lf 11677319184) (lf 9076870070726705397868) (lf 1450033)) (node (lf 13758980235) (lf 109963377180726) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1130534360165761072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3342703) (lf 738672807629848598) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 94568469331996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 123158993305676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300533) (lf 138005084799064) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1581215) (lf 864785697394393132) (lf 1044925280483409956) (lf 1581215)) (node (lf 2056363) (lf 7896071241543333707806) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1130500272888872972) (lf 1728715) (lf 1728715)) (node (lf 66527500640313) (lf 7231871349203642138632) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 7231916387398939181068) (lf 9597689991)) (node (lf 97318390292621) (lf 14228676692) (lf 1098979471933440056) (lf 97318390292621)) (node (lf 12027736542807803314182) (lf 7896107279136445759534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 1130511269615927332) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745353871) (lf 3178833) (lf 882783598196326414) (lf 11745353871)) (node (lf 1466419) (lf 1135007169977434128) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 8265042170506912530496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484301) (lf 1130533261190987832) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429905047) (lf 3375485) (lf 882787996242837526) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 136354475212896) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 1130538762775740532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 1135002774548742190) (lf 792724799251415078) (lf 125906229502117)) (node (lf 12953559197) (lf 9298167906335885885470) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 1098963530625744908) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 9076590792574226530312) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1062924286098538504) (lf 1335429)) (node (lf 3288653861) (lf 12214362166) (lf 1044926379995103270) (lf 3288653861)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1130533258372415502) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3457325) (lf 1098955282677628940) (lf 1006739467)) (node (lf 26941189316623) (lf 918820090991050768) (lf 9076861041537218084932) (lf 26941189316623)) (node (lf 48933166964745) (lf 8265006135112823734324) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 891803996086911014) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3440987) (lf 738671708118220820) (lf 12013707411)) (node (lf 101716973740197) (lf 963886874261880848) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 9298276011418640646208) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 1130538759554515012) (lf 16040911023) (lf 16040911023))) (node (node (lf 253979) (lf 117660831105040) (lf 6789194542823244169252) (lf 253979)) (node (lf 136902151184567) (lf 9150548916650155622428) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 891797947497889800) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775308983) (lf 7305550239107557474312) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 639588118806249484) (lf 4630585349)) (node (lf 3825606665) (lf 918844286085726280) (lf 8707746005082144538672) (lf 3825606665)) (node (lf 680003) (lf 9150539918246993887276) (lf 680003) (lf 680003)) (node (lf 876579) (lf 1062934734143586324) (lf 876579) (lf 876579))) (node (node (lf 42334217805837) (lf 3473723) (lf 7231862345302922264590) (lf 42334217805837)) (node (lf 131403519221903) (lf 963864884028997648) (lf 135247849783376) (lf 131403519221903)) (node (lf 110514274869385) (lf 9150593965840568942644) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 882802294390292528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339626131) (lf 3309929) (lf 882786896731209748) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 7526983236581629083676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 123158724870216) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 129752774836304) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414155484147122316) (lf 810737553727979550) (lf 9002839860469435924516) (lf 8117414155484147122316)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 1130481581190922252) (lf 1007711) (lf 1007711)) (node (lf 66528440295513) (lf 6125057697579801018376) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 7231862348606289805445) (lf 3326229) (lf 7305649320498383061004) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1135019264605519939) (lf 9076861030542101807152) (lf 1417261)) (node (lf 125907571875973) (lf 8264961095818015064110) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 1062934734277804054) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 3162439) (lf 9076545759876487626766) (lf 17043571204107)) (node (lf 4362477615) (lf 918833285130780688) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1130538758212337712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 3277173) (lf 9076536757075279380502) (lf 47832447049751)) (node (lf 105015777091751) (lf 9150368772665060474908) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 117661971955796) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 1071984265065775208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1843393) (lf 954857684640227372) (lf 1107975676206120996) (lf 1843393)) (node (lf 4362575925) (lf 8265042151815214858270) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1130511268005314572) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 8707610875103090622472) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 9002803818478277361676) (lf 10134610055)) (node (lf 103915728511141) (lf 14362001475) (lf 9003056044246666379320) (lf 103915728511141)) (node (lf 15503794375) (lf 8265060175009817395246) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 137999715794980) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 3342673) (lf 9076689875064563744782) (lf 44531361898509)) (node (lf 16308936883) (lf 1008911876090232848) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 1130538758749208632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488007) (lf 3473789) (lf 1107967979624726550) (lf 100615985488007)) (node (lf 1515577) (lf 7527172387765978988572) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1130480481410842632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618382004) (lf 6493884492663606050824) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1026915284114751620) (lf 819754099167117364) (lf 9002803832771928522790) (lf 1026915284114751620)) (node (lf 16980091061) (lf 7084333445201925619756) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 698139315632504846) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527037) (lf 8560117987306438590472) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 90117) (lf 9335178535360133824700) (lf 882780299661443080) (lf 90117)) (node (lf 30239724199943) (lf 954870335466537012) (lf 8560118003799113007142) (lf 30239724199943)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 792718756098211854) (lf 14832738461) (lf 14832738461))) (node (node (lf 13356032135) (lf 3326245) (lf 828739303156154380) (lf 13356032135)) (node (lf 103915460010125) (lf 15033983072) (lf 9076689904751377694788) (lf 103915460010125)) (node (lf 15503777927) (lf 117659421818926) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 1062939682415673380) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361882121) (lf 3539285) (lf 1044913185855569934) (lf 44531361882121)) (node (lf 31339638579237) (lf 963880277192015888) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062970472097464460) (lf 8265096213702441074752) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 201218077835366) (lf 107762542116932) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 10134659209) (lf 3277185) (lf 9076861016248450646038) (lf 10134659209)) (node (lf 66524816023607) (lf 7896125283639350624284) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068487) (lf 698140414741495816) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440148023) (lf 630578720528236552) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1597575) (lf 3326211) (lf 1098953083654438920) (lf 1597575)) (node (lf 3288653833) (lf 954868685058244672) (lf 7231952435987167510576) (lf 3288653833)) (node (lf 4362543153) (lf 105564659515436) (lf 4362543153) (lf 4362543153)) (node (lf 6510288977) (lf 1130493676355878932) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3506479) (lf 6051198666989325418510) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 10469212176) (lf 1044943972181147718) (lf 91276186993368266130636814)) (node (lf 57730333745221) (lf 8265042163909842763828) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 137999850078246) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509587) (lf 3408225) (lf 6494001592850987663380) (lf 46731190509587)) (node (lf 101716973625493) (lf 1117010363385823248) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 8265060189303468556360) (lf 44535388905489) (lf 44535388905489)) (node (lf 15973843176) (lf 1044943975603830854) (lf 15973843176) (lf 15973843176))) (node (node (lf 1286173) (lf 1597456) (lf 8560081973902582349860) (lf 1286173)) (node (lf 16711688377) (lf 136349911810076) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 137997836812296) (lf 66526963769429) (lf 66526963769429)) (node (lf 1117028513516011702) (lf 9002650693891923230728) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 666609716033650700) (lf 4630814725)) (node (lf 10920940896786848202760) (lf 1117002666804314179) (lf 9002902917461288992816) (lf 10920940896786848202760)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3440961) (lf 8781388847497343172622) (lf 95118293049477)) (node (lf 131403384938639) (lf 864786790262095888) (lf 1099005860212703320) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 138550545711156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 138000521101360) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12147925125) (lf 3342701) (lf 1098959680724205588) (lf 12147925125)) (node (lf 65424767508519) (lf 7084324429206577840156) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369429) (lf 8265096220299510841420) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 138005219033168) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 1134996726899245086) (lf 8560172045895129923620) (lf 10551960982613777399822)) (node (lf 1564843) (lf 8264952079822667284510) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 738667312957390860) (lf 1810635) (lf 1810635)) (node (lf 8121131065) (lf 738665111585325064) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 4764803079) (lf 3293463) (lf 9002749775282748817420) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 963886879429279828) (lf 8781532985775163473976) (lf 90671650296583557193433100)) (node (lf 7822338331541218279556) (lf 7896071250339426730030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 792723704772952100) (lf 7047258149) (lf 7047258149))) (node (node (lf 81604190059559036492267526) (lf 3342663) (lf 8560081961807954444302) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 12080021520) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 9150593966940080570422) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 101165472284728) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546515) (lf 3252619) (lf 792716003695263766) (lf 10671546515)) (node (lf 100617327796375) (lf 7822230220953321111580) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 136353669906516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028069) (lf 1130538761970434152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1368227) (lf 11544059948) (lf 8707908128071660404772) (lf 1368227)) (node (lf 4094074909) (lf 112160789856286) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 85221547114508) (lf 8389402717) (lf 8389402717)) (node (lf 136905708339384) (lf 7305703361494888349704) (lf 136905708339384) (lf 136905708339384))))) (node (node (node (node (lf 548871) (lf 8120967233) (lf 891787498379329544) (lf 548871)) (node (lf 127005875364007) (lf 12080144436) (lf 8560172046994641551398) (lf 127005875364007)) (node (lf 4228309039) (lf 9150395803058917769260) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1130511268139532302) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140924421) (lf 3309863) (lf 882782498147827724) (lf 1140924421)) (node (lf 6936768500368374268044) (lf 16644595832) (lf 1098986069003206724) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 136351119769646) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 792724804284579878) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457605750796) (lf 3178841) (lf 9076861011850404134926) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 13422362640) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 8265105220901695832128) (lf 13624729743) (lf 13624729743)) (node (lf 1648378493627318318) (lf 1130531062973005892) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12416376969) (lf 98966985670672) (lf 7305658340891777351716) (lf 12416376969)) (node (lf 8120639541) (lf 112160655638556) (lf 8120639541) (lf 8120639541)) (node (lf 999917328870719638) (lf 1130494775062216712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113038991888536552793096246) (lf 5460875831733246869512) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1335443) (lf 3514795) (lf 9076861008551869251592) (lf 1335443)) (node (lf 7046750217) (lf 1116999922857476160) (lf 8560118009296671146032) (lf 7046750217)) (node (lf 12953559225) (lf 7896125292435443646508) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 1130504671472320532) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3359031) (lf 6051207674188580175886) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 10603446288) (lf 1107994367903858758) (lf 91277957943850287122137102)) (node (lf 48933703852041) (lf 9150503893848021368884) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981046450943836164) (lf 3162467) (lf 8560036929110215540756) (lf 10182981046450943836164)) (node (lf 134702859460757) (lf 15033171984) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513254010118275088) (lf 8265096218100487585864) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 15973810352) (lf 1130534361642156102) (lf 15973810352) (lf 15973810352))) (node (node (lf 85837127663780156267462668) (lf 918820090991370268) (lf 9076590807967389319204) (lf 85837127663780156267462668)) (node (lf 1007677) (lf 7379472335485979164702) (lf 1007677) (lf 1007677)) (node (lf 12691900403601495457864) (lf 1130533257969762312) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2039929) (lf 6789068426640514777096) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 6789077436038792790028) (lf 13221568645)) (node (lf 11745468587) (lf 954875276826345539) (lf 1062946276331094064) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 882790749182656534) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 3547567) (lf 6789149494732342476814) (lf 774704907278172292)) (node (lf 8781505959783715651726) (lf 963865983540641808) (lf 1108019656671527000) (lf 8781505959783715651726)) (node (lf 1663051) (lf 7896107283534492270646) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1062946279485440048) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670533) (lf 3260783) (lf 6789140491931134230550) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 8264916049926136627228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 117661435084876) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 129752774836312) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140077751713934) (lf 783720904101576748) (lf 891802892078989348) (lf 8191210140077751713934)) (node (lf 1466523) (lf 8264961087021922041886) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 792710503452598284) (lf 1827019) (lf 1827019)) (node (lf 8121032793) (lf 9076536749378697986056) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 747674509326467084) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 1117009263874179139) (lf 101160975990840) (lf 90673421238057828838834188)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 828752499644497956) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222795) (lf 3457357) (lf 8560117990604973473806) (lf 11745222795)) (node (lf 12953460911) (lf 963870381587218448) (lf 12953460911) (lf 12953460911)) (node (lf 100344827885064449117683724) (lf 138550679928886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 1044936279022436408) (lf 16980484325) (lf 16980484325))) (node (node (lf 12282224791) (lf 3449251) (lf 828744800177422358) (lf 12282224791)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 136353804124246) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641205941) (lf 1130538762238869612) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3557138469) (lf 864786790463569966) (lf 9076870031144286797860) (lf 3557138469)) (node (lf 8389107741) (lf 9150548917749667250206) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1130531059214909452) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 8707655911099364409352) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 9076689871766028861448) (lf 1106053)) (node (lf 1035923583015338118) (lf 963870386754863158) (lf 1044926379995037734) (lf 1035923583015338118)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 1044920335231418382) (lf 1843423) (lf 1843423))) (node (node (lf 13490004101) (lf 3375405) (lf 76971720179724) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 810733698323546128) (lf 1098986069003272260) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 100067638165556) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3342681) (lf 6789140490831622602772) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1117004865827602448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040648847) (lf 9150593972437638709312) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 1098986071620747332) (lf 16040911023) (lf 16040911023))) (node (node (lf 1515657) (lf 112161125400592) (lf 8707610890496253411364) (lf 1515657)) (node (lf 12416639157) (lf 9298113862040845713436) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1130504670667014152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538359) (lf 6493893499862860808200) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 872488965) (lf 3227913) (lf 6789041407241773760524) (lf 872488965)) (node (lf 3825508361) (lf 12885450816) (lf 7305793455477668479024) (lf 3825508361)) (node (lf 565315) (lf 112161729380396) (lf 565315) (lf 565315)) (node (lf 942183) (lf 137998642118676) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3211577) (lf 6125057700878335901710) (lf 24740957921293)) (node (lf 97318524477583) (lf 900814488306286608) (lf 129749620555856) (lf 97318524477583)) (node (lf 99135754491495030974873608) (lf 9150539922645040398388) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282196222757368004680) (lf 1130537658029604902) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10537312403) (lf 3211625) (lf 828743700665794580) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 6346391615862070296604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 9150548940839411433544) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395719213236274) (lf 16845045840) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14832345229) (lf 10940022812) (lf 828752497295687716) (lf 14832345229)) (node (lf 1007667) (lf 8264916051025648255006) (lf 1007667) (lf 1007667)) (node (lf 761931) (lf 1130537656016338952) (lf 761931) (lf 761931)) (node (lf 8121147497) (lf 6124994647185017716744) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 6493992581253686394892) (lf 11074183301)) (node (lf 15772016811) (lf 1008918479804039244) (lf 1071953475720118320) (lf 15772016811)) (node (lf 125907840344261) (lf 98967723868206) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 85222218203158) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3260741) (lf 8560036925811680657422) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 819754091852234768) (lf 9076897092324469669996) (lf 3288719405)) (node (lf 1925323) (lf 8265060179407863906358) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1098975076504469552) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327059) (lf 3482023) (lf 738672808166719510) (lf 30238650327059)) (node (lf 93696104730989123407757334) (lf 7084333436405832597532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 136353133035596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 138005219033176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1843359) (lf 918828892922937388) (lf 1062939679261327396) (lf 1843359)) (node (lf 2056347) (lf 8265006123018195828766) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 828747552983023628) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 747672310303211528) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 792710505600253964) (lf 10134560903)) (node (lf 130304007577771) (lf 1117010368419266646) (lf 1044936275599753272) (lf 130304007577771)) (node (lf 98531217821732469624815622) (lf 8265042160611307880494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 891802896575283236) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 3211601) (lf 891790796914212878) (lf 783713206178758790)) (node (lf 3691421747) (lf 12214255632) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871749) (lf 9150485886046581620800) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484269) (lf 1071957876786708536) (lf 16980484269) (lf 16980484269))) (node (node (lf 100615985488019) (lf 3391869) (lf 891795194960723990) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8265006121918684200988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 138553498501216) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 5239505895649074839560) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125905692565637) (lf 11678277678) (lf 792724799788285990) (lf 125905692565637)) (node (lf 16980123837) (lf 123155906297886) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 1130537656284774412) (lf 15101305045) (lf 15101305045)) (node (lf 8389566573) (lf 7231952413996934955016) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1098953083654373384) (lf 1597573)) (node (lf 3825524773) (lf 900825483422752832) (lf 1071947978161979430) (lf 3825524773)) (node (lf 12819226783) (lf 7896071249239915102252) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1098963530759962638) (lf 1843297) (lf 1843297))) (node (node (lf 5033271307) (lf 3506477) (lf 1107962482066587660) (lf 5033271307)) (node (lf 61026184060967) (lf 954848888546885648) (lf 108857557385286) (lf 61026184060967)) (node (lf 57729259986953) (lf 9150449850652492824628) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1130512369261789222) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3473755) (lf 738671708655091732) (lf 14161191059)) (node (lf 99517816152213) (lf 1008922871206674448) (lf 99517816152213) (lf 99517816152213)) (node (lf 130856783528078) (lf 136352327729216) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040960233) (lf 108862053679174) (lf 16040960233) (lf 16040960233))) (node (node (lf 1286299) (lf 123156241842192) (lf 7231916400593078714404) (lf 1286299)) (node (lf 16711622839) (lf 117658213859356) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 1130512367248523272) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 639585919246123016) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 8559928838321111941132) (lf 1409392645)) (node (lf 7046897713) (lf 918844280247222339) (lf 9002893910262034235440) (lf 7046897713)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1130533258775068692) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 7305649321597894688782) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 1008900880973791248) (lf 1062977062656868432) (lf 96218744414351)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016101) (lf 1130511270421233712) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108525670547) (lf 3178861) (lf 891794095985967124) (lf 117108525670547)) (node (lf 1499191) (lf 8264852999531353325596) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 9298276015816687157320) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 138004547862608) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302559) (lf 864777994370547742) (lf 9076626836764408348708) (lf 1302559)) (node (lf 1548459) (lf 8264925058224903012382) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 698139315498287116) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 6493992579054663139336) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1105927) (lf 3162391) (lf 738667310071709708) (lf 1105927)) (node (lf 26941055082509) (lf 13691543628) (lf 882806687403638840) (lf 26941055082509)) (node (lf 125908377247941) (lf 9150404811357684154414) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1098963531296833558) (lf 1876069) (lf 1876069))) (node (node (lf 25839664226315) (lf 3211591) (lf 6789194530728616263694) (lf 25839664226315)) (node (lf 3288719377) (lf 954862082686615568) (lf 3288719377) (lf 3288719377)) (node (lf 59928551710789) (lf 8265096208204882935862) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 882806692436803640) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10256632915856606773254) (lf 3309941) (lf 6494001593950499291158) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 9297942725255005323292) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 9150593983432754987092) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 1130534363923857512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 123158188507292) (lf 1008900885470511148) (lf 1044925280483475492) (lf 123158188507292)) (node (lf 4362575917) (lf 109961766567966) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 891797947766325260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437736) (lf 9002758780282980319240) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 9076590794773249785868) (lf 11208351879)) (node (lf 97318390243469) (lf 14362894422) (lf 9076861034940148318264) (lf 97318390243469)) (node (lf 127008023060679) (lf 9298077843139431333934) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 90170356072484) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 3375445) (lf 78071231807502) (lf 26939175854089)) (node (lf 12282388627) (lf 1116998268757737488) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1130512371275055172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532423) (lf 3506557) (lf 1044917583902081046) (lf 118208171532423)) (node (lf 35737953558581) (lf 8265042150715703230492) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 698136016694919176) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150688575524852891828) (lf 6789032397843495747592) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1026919682161262724) (lf 864790095440904244) (lf 9076590809066900946982) (lf 1026919682161262724)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 738668406630473742) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703836) (lf 8707691939896383438856) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 155653) (lf 8389599329) (lf 8560172030501967134728) (lf 155653)) (node (lf 56628540203047) (lf 1008905283517022260) (lf 8707691956389057855526) (lf 56628540203047)) (node (lf 4362592311) (lf 7527082324569524437036) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 828747553117241358) (lf 16980353181) (lf 16980353181))) (node (node (lf 7305658333200028598407) (lf 3162407) (lf 8560117989505461846028) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1135043456478969976) (lf 107758045757508) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 9150593962542034059310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398541) (lf 3408215) (lf 1071934784022446094) (lf 44533509398541)) (node (lf 31339638579221) (lf 1008916274136809488) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 9150539929242110165056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318318) (lf 107760394633284) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12416376981) (lf 89620666875920) (lf 6494001601647080685604) (lf 12416376981)) (node (lf 8120639543) (lf 8265060165114212745244) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 738675560167014408) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798705064518622167126) (lf 8559919828922833928200) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1107960283043397640) (lf 1204363)) (node (lf 7046832167) (lf 954868679756505152) (lf 7305739412282139934768) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 7527172396562072010796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 747682760227078164) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3391797) (lf 6124985643284297842702) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 783713199668314128) (lf 1062958370959065158) (lf 91277957943850287122169894)) (node (lf 48933166948361) (lf 9150485879449511854132) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1044926383417786406) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 3473761) (lf 6789149498030877360148) (lf 29139004465157)) (node (lf 134702591025317) (lf 14362001424) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 9298077857433082495048) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723297968) (lf 1130531063107223622) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10478020865789331144716) (lf 774708756574732316) (lf 8707655926492527198244) (lf 10478020865789331144716)) (node (lf 1116998273120780468) (lf 138548935098396) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426865737) (lf 1044920334828765192) (lf 66526426865737) (lf 66526426865737)) (node (lf 9150697582724241866934) (lf 6051198663690790535176) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 666609716570521612) (lf 9463472261)) (node (lf 1400875) (lf 13422362691) (lf 9076689893756261417008) (lf 1400875)) (node (lf 46734412161093) (lf 9298167914032467279916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 747682760361295894) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3473729) (lf 9002749776382260445198) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 900815587817930768) (lf 1108013059601662040) (lf 7010555477762724118670)) (node (lf 1044945627757707400) (lf 7822284278442500816950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 96767425839152) (lf 1925227) (lf 1925227))) (node (node (lf 14295408773) (lf 3162479) (lf 9076861015148939018260) (lf 14295408773)) (node (lf 65424767508503) (lf 7527046286976412385308) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 9150539935839179931724) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867123) (lf 127553751547992) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671546511) (lf 1134993975838007326) (lf 8781532974780047196196) (lf 10671546511)) (node (lf 1564827) (lf 98966650126366) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1130493675819008012) (lf 2056413) (lf 2056413)) (node (lf 66528306077785) (lf 8560027915313891016712) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1543626759) (lf 3326231) (lf 6494001588452941152268) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 963886881576763476) (lf 9076680890955053170744) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1130500274499485732) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961376916589078724614) (lf 3457353) (lf 7231952417295469838350) (lf 9961376916589078724614)) (node (lf 4362477585) (lf 864791188308672528) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 9298167919530025418806) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 138001057972280) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159251) (lf 3277175) (lf 9076590800270807924758) (lf 12282159251)) (node (lf 135801968418983) (lf 8264952078723155656732) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 138552693194836) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028053) (lf 1130534364192292972) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1400995) (lf 11543273516) (lf 9003056033251550101540) (lf 1400995)) (node (lf 8389107765) (lf 7896161313535881281566) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 76974069055500) (lf 6510321693) (lf 6510321693)) (node (lf 136905574121656) (lf 792708306576998408) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 286739) (lf 211114555015264) (lf 891787498916200456) (lf 286739)) (node (lf 127005338427527) (lf 13087703092) (lf 9002893904764476096550) (lf 127005338427527)) (node (lf 4228309023) (lf 9297969755648862617644) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 85221681266702) (lf 6510338079) (lf 6510338079))) (node (node (lf 4899086345) (lf 3326247) (lf 882782498684698636) (lf 4899086345)) (node (lf 8707709976289488486564) (lf 16912769148) (lf 1044942872669519940) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 792724802137096230) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750792) (lf 3211609) (lf 6051207677487115059220) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 954875276826345488) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681615) (lf 9150548936441364922432) (lf 16040681615) (lf 16040681615)) (node (lf 1958123) (lf 1062957274601717828) (lf 1958123) (lf 1958123))) (node (node (lf 1220745) (lf 100066497314832) (lf 747687703466000420) (lf 1220745)) (node (lf 8120705081) (lf 7896161312436369653788) (lf 8120705081) (lf 8120705081)) (node (lf 1108007568553951382) (lf 792718755695558664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798705064517816729654) (lf 5534662808028219293704) (lf 13798705064517816729654) (lf 13798705064517816729654)))) (node (node (node (lf 1597587) (lf 3547567) (lf 6051171644292049518604) (lf 1597587)) (node (lf 3825606693) (lf 1135012670153392192) (lf 8707691961886615994416) (lf 3825606693)) (node (lf 12953559217) (lf 8265060173910305767468) (lf 12953559217) (lf 12953559217)) (node (lf 942181) (lf 882790749048438804) (lf 942181) (lf 942181))) (node (node (lf 15944059559947) (lf 3408183) (lf 6124994650483552600078) (lf 15944059559947)) (node (lf 97318524510375) (lf 783720896249823248) (lf 9076843028238220197958) (lf 97318524510375)) (node (lf 57729796874249) (lf 9298077846437966217268) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1071947981182058534) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645553156114) (lf 3195235) (lf 6789194534027151147028) (lf 10182981059645553156114)) (node (lf 134702322458773) (lf 1135043453861691408) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513262256791060496) (lf 9150539933640156676168) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 15839592624) (lf 1130537660177088582) (lf 15839592624) (lf 15839592624))) (node (node (lf 10537312397) (lf 1008895937198424092) (lf 7231952429390097743908) (lf 10537312397)) (node (lf 516147) (lf 7527046288075924013086) (lf 516147) (lf 516147)) (node (lf 12691900407449987498056) (lf 1071941932593037320) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147509) (lf 7231790284410349322248) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 10000375941) (lf 3490065) (lf 675616915288408076) (lf 10000375941)) (node (lf 11611234443) (lf 963882476215304259) (lf 1107982273275887664) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 7084360467899201519662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1130511268676403222) (lf 1892515) (lf 1892515))) (node (node (lf 918820095354028164) (lf 3178821) (lf 7231871352502177021966) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 1008901980485435408) (lf 9076861061328427384936) (lf 8781505959783715618958)) (node (lf 1679563) (lf 8265042165009354391606) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 1130533260654116912) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3285391) (lf 7231862349700968775702) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 9150359765465805717532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 9150593979034708475980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 138004547862616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302685) (lf 810742501865848876) (lf 8560181053094384680996) (lf 1302685)) (node (lf 2056371) (lf 100066161770526) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 792718755963994124) (lf 2056415) (lf 2056415)) (node (lf 8121032761) (lf 6494001586253917896712) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 8560036924712169029644) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 1135023667417153620) (lf 1044936275599687736) (lf 90673421238059478307602444)) (node (lf 12027736550504451858498) (lf 7527172397661583638574) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 1130504672546062372) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480967) (lf 3490125) (lf 9002839848374808018958) (lf 10671480967)) (node (lf 12953460909) (lf 1008906378532012048) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 7527172407557188288576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 1130531062167699512) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429708439) (lf 3187075) (lf 828744800714293270) (lf 14429708439)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 138552827412566) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 1099009161364930670) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88255274414894044026257412) (lf 954858784151855150) (lf 6789194543922755797030) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 117658348077086) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 1062934733606715404) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 8781442887394336833544) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 74772696924168) (lf 1138821)) (node (lf 1035927981061849222) (lf 963877534855512118) (lf 1062940778772955174) (lf 1035927981061849222)) (node (lf 12953575583) (lf 7379562415175108132908) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 1130531059349127182) (lf 1827031) (lf 1827031))) (node (node (lf 109960357789828) (lf 3391789) (lf 1044912086343876620) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 819740897712504848) (lf 1107993268392230980) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 7527136372163099492404) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 882796796832153638) (lf 7986798663) (lf 7986798663))) (node (node (lf 3422740499) (lf 3359067) (lf 7231862348601457147924) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 1135019264605519888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528134) (lf 9298167925027583557696) (lf 130856783528134) (lf 130856783528134)) (node (lf 1958063) (lf 1130537660042870852) (lf 1958063) (lf 1958063))) (node (node (lf 101165137297544) (lf 112155286855696) (lf 9002758795676143108132) (lf 101165137297544)) (node (lf 136901614297269) (lf 116558702215196) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 882790748243132424) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775440087) (lf 6789041405042750504968) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 7231763265011608305676) (lf 1409359877)) (node (lf 7046897701) (lf 13087801408) (lf 882802289357127728) (lf 7046897701)) (node (lf 581699) (lf 7896161321232462676012) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1044920335634071572) (lf 843811) (lf 843811))) (node (node (lf 42333143965709) (lf 3359035) (lf 6493992582353198022670) (lf 42333143965709)) (node (lf 131403519221927) (lf 918828887084204048) (lf 130849266401360) (lf 131403519221927)) (node (lf 99135754527527676485877768) (lf 116560312827956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016103) (lf 828759098861748272) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147925139) (lf 3228009) (lf 828743701202665492) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 6715326497336932417564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 117661166649416) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 127553751547984) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 10469531676) (lf 8560118002699601379364) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 9150359766565317345310) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 1107970729612066824) (lf 778323) (lf 778323)) (node (lf 8121147481) (lf 6493929528659879837704) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 6789140486433576091660) (lf 13221666949)) (node (lf 15771984011) (lf 1117004865827602499) (lf 1098975073886994480) (lf 15771984011)) (node (lf 125908377215173) (lf 7379517380278345973806) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 1044920335768289302) (lf 1990851) (lf 1990851))) (node (node (lf 918828892453707908) (lf 3293509) (lf 8707610878401625505806) (lf 918828892453707908)) (node (lf 35737416622125) (lf 864790088797028368) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663115) (lf 9150503894947532996662) (lf 1663115) (lf 1663115)) (node (lf 68726792478797) (lf 1130537658700693552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371475) (lf 3359091) (lf 8560027923010472411158) (lf 47830836371475)) (node (lf 101717107957927) (lf 7822203199355556839452) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 138552156323916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676557187077582389332) (lf 1062977065811017832) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1581213) (lf 918841537910636588) (lf 1071946878650286116) (lf 1581213)) (node (lf 9224227824150015983770) (lf 105563719991326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1130504670935449612) (lf 1728667) (lf 1728667)) (node (lf 136905775554745) (lf 747672310840082440) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 792710506137124876) (lf 11208302727)) (node (lf 130303739125925) (lf 14362001443) (lf 1107986671322464312) (lf 130303739125925)) (node (lf 12027736550504384708614) (lf 109962840309806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 1130512369127571492) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3244369) (lf 891790797451083790) (lf 9346855575561)) (node (lf 12282405043) (lf 900825483422728208) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 9298059838636526469184) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1130534360702631992) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171532435) (lf 3416479) (lf 8560181045397803286550) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 138555109113976) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618513108) (lf 6051162634893771505672) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 810742502000967812) (lf 11677491246) (lf 8560081975002093977638) (lf 810742502000967812)) (node (lf 12685058221) (lf 136350046027806) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1107970729880502284) (lf 15101305037) (lf 15101305037)) (node (lf 8389500989) (lf 828737103596027912) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1107960283043332104) (lf 1138823)) (node (lf 2617548809) (lf 900827140743299136) (lf 8707908129171172032550) (lf 2617548809)) (node (lf 864796144030826654) (lf 8265006130714777223212) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018385) (lf 1130537656418992142) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5033287691) (lf 3359023) (lf 1062926485121859596) (lf 5033287691)) (node (lf 61026184060943) (lf 1008892084880637968) (lf 1044943972181082182) (lf 61026184060943)) (node (lf 48933703852101) (lf 9298023803242437673012) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 91269867634726) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 8560027921910960783380) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1117009263874179088) (lf 134702322573477) (lf 134702322573477)) (node (lf 130856783495310) (lf 138551351017536) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040960177) (lf 138001997496390) (lf 16040960177) (lf 16040960177))) (node (node (lf 1302683) (lf 138549404860432) (lf 7305703376888051138596) (lf 1302683)) (node (lf 12953526453) (lf 9150593952646429409308) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769431) (lf 85221278613512) (lf 66526963769431) (lf 66526963769431)) (node (lf 135805189939383) (lf 639585919782993928) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 6051198665889813790732) (lf 2483134469)) (node (lf 7046832137) (lf 918844288233209928) (lf 891809488611885104) (lf 7046832137)) (node (lf 1630403) (lf 116559775957036) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1098963531162615828) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3350935) (lf 738668409583337486) (lf 95118293049483)) (node (lf 131403384971431) (lf 1116987273641295888) (lf 1099005860212703312) (lf 131403384971431)) (node (lf 128106595131529) (lf 123157382692916) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 891809493645049904) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537312389) (lf 3195245) (lf 1098959680724140052) (lf 10537312389)) (node (lf 31339772796967) (lf 9150296715071022415900) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 136352864600136) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 138004682096720) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551816850382935736334) (lf 918821190502998046) (lf 7305793448880598712356) (lf 10551816850382935736334)) (node (lf 1548443) (lf 95668115193886) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 1130484879725854732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440164409) (lf 6789140484234552836104) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1006706695) (lf 3211543) (lf 738667310608580620) (lf 1006706695)) (node (lf 59926672416805) (lf 13690830915) (lf 882806687940509752) (lf 59926672416805)) (node (lf 117111747289221) (lf 100067235512366) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1107970730551590934) (lf 7315726437) (lf 7315726437))) (node (node (lf 25839664226311) (lf 3227975) (lf 7231916388498450808846) (lf 25839664226311)) (node (lf 35737416622097) (lf 1008905279020367888) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551710733) (lf 9150539923744552026166) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 1130511270958104632) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10256777031044682629126) (lf 3162487) (lf 8560036930209727168534) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 95667980976156) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 9298167936022699835476) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320629) (lf 1099005862830047336) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 1116987276527599660) (lf 1062939679261392932) (lf 303139)) (node (lf 4362575901) (lf 7822338308443889827870) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 9076545756577952743432) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 7231952416195958210572) (lf 13355835527)) (node (lf 130304007577765) (lf 15033172003) (lf 891820483728162884) (lf 130304007577765)) (node (lf 118210990497927) (lf 112161863598126) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 137999715860516) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3391829) (lf 1044913185855504398) (lf 44531361898505)) (node (lf 16308953267) (lf 1135012667535654928) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464516) (lf 9298077853035035983936) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 107762542051396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782210711) (lf 3539325) (lf 1071939182068957206) (lf 118209782210711)) (node (lf 3825655861) (lf 9298059818845317169180) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1130481580922486792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 7231754255613330292744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8412526040113556504708) (lf 864790088998453300) (lf 7231952430489609371686) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 8264925065921484406828) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 738668412469018638) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 9002839845076273135624) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 286725) (lf 8389599297) (lf 8707745983091911983112) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1116991671687995444) (lf 9002839861568947552294) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 7896017206044386557996) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976408625308) (lf 1130504671069667342) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1122313) (lf 3211559) (lf 8707691942095406694412) (lf 1122313)) (node (lf 130303739076749) (lf 16644333688) (lf 1044942872669454404) (lf 130303739076749)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398537) (lf 3424599) (lf 1098956382189322254) (lf 44533509398537)) (node (lf 64324987412517) (lf 1117002666804314128) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097415308) (lf 9298113881832055013440) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1648378493627318318) (lf 138001863344196) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1237129) (lf 94568939094032) (lf 6789149506826970382372) (lf 1237129)) (node (lf 4362543157) (lf 9150503880653881835548) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1130493675550572552) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798705064518622167094) (lf 8707493781512778776584) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8707908112678497615880) (lf 1335435)) (node (lf 3825524745) (lf 1008911880586788928) (lf 828759093828583472) (lf 3825524745)) (node (lf 12953575609) (lf 109962706092076) (lf 12953575609) (lf 12953575609)) (node (lf 15101313244) (lf 792718756500865044) (lf 15101313244) (lf 15101313244))) (node (node (lf 13624270987) (lf 3424565) (lf 6493920524759159963662) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 864777994168942608) (lf 1071965570348023878) (lf 91277957880799342247591950)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1130531060959739942) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 3514795) (lf 7231871355800711905300) (lf 46732801187861)) (node (lf 134702591025301) (lf 1117015860944044048) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 112163608428616) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857723297968) (lf 1062958374113345606) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10478164998020038606868) (lf 864780749122306076) (lf 8781442902787499622436) (lf 10478164998020038606868)) (node (lf 499763) (lf 6715389548831227346974) (lf 499763) (lf 499763)) (node (lf 66526963769417) (lf 1130531058946473992) (lf 66526963769417) (lf 66526963769417)) (node (lf 1117028512710705334) (lf 6124985639985762959368) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 9002677717688710758412) (lf 10000343173)) (node (lf 3154485291) (lf 13423370312) (lf 96762929479728) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 123156845821996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 792718756635082774) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3506497) (lf 9076536752677232869390) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 918829986595848208) (lf 1071986461069115480) (lf 8781505959783715651750)) (node (lf 127556839325832) (lf 8265006136212335362102) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976939) (lf 1044931880975925296) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295670933) (lf 3211631) (lf 6125057705276382412822) (lf 14295670933)) (node (lf 30239992635415) (lf 7822194192156302082076) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 9298113888429124780108) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 127551604064344) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12819095703) (lf 10940039198) (lf 9076680879959936892964) (lf 12819095703)) (node (lf 2056383) (lf 7527091324072197799966) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 8707601867903835865096) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 6789149493632830849036) (lf 2617368583)) (node (lf 90673421184014633310388236) (lf 1008922871206674499) (lf 891813887195267128) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 9150449847353957941294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 828752495148040219) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448974183116652550) (lf 3539273) (lf 828740402130911246) (lf 9961448974183116652550)) (node (lf 106114751783085) (lf 900819985864507408) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 101165472350264) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 3309943) (lf 7231952421693516349462) (lf 14429642899)) (node (lf 105015642742935) (lf 9150395794262824747036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 123159664394326) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028021) (lf 1130537662727225452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1466531) (lf 13087637548) (lf 9076843009546522525732) (lf 1466531)) (node (lf 4094009373) (lf 9150539910550412492830) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 137998105247756) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 792708307113869320) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 548883) (lf 211114286383168) (lf 8560181037701221892104) (lf 548883)) (node (lf 819750800901554310) (lf 864791194952532022) (lf 891803991590617126) (lf 819750800901554310)) (node (lf 4228243487) (lf 98967589650476) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 137998239399950) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205138888510980100) (lf 3457321) (lf 891789697402585100) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 16912449603) (lf 1062957271447437380) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 7822239241346715402292) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1130500274633703462) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035389090457605734408) (lf 3227993) (lf 6125057704176870785044) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 963882476215304208) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040845511) (lf 9298122889031309770816) (lf 16040845511) (lf 16040845511)) (node (lf 16040943791) (lf 1130533261996294212) (lf 16040943791) (lf 16040943791))) (node (node (lf 1515669) (lf 105564055535632) (lf 747687704002871332) (lf 1515669)) (node (lf 11511308769138242404404) (lf 8265096193911231774748) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1108003719927611542) (lf 1130500272620437512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798700558169410289718) (lf 6051171642093026263048) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 6124958620587021942796) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 1135012667535679552) (lf 9002839867066505691184) (lf 3288637449)) (node (lf 12953526449) (lf 9150503889449974857772) (lf 12953526449) (lf 12953526449)) (node (lf 827459) (lf 137998642053140) (lf 827459) (lf 827459))) (node (node (lf 24740957888523) (lf 3424567) (lf 6493929531958414721038) (lf 24740957888523)) (node (lf 97318524510351) (lf 810742494416699408) (lf 9076861042636729712710) (lf 97318524510351)) (node (lf 57730333745161) (lf 112162266251316) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1130534359494672422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981059645083369476) (lf 3309923) (lf 9002803822876323872788) (lf 10182981059645083369476)) (node (lf 6936804533563976614036) (lf 16643981328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513262256791027728) (lf 116561655005256) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1990771) (lf 1130538759688732742) (lf 1990771) (lf 1990771))) (node (node (lf 14832345237) (lf 1116982328255512604) (lf 7305739405685070168100) (lf 14832345237)) (node (lf 516139) (lf 7822194193255813709854) (lf 516139) (lf 516139)) (node (lf 12691900407449987481672) (lf 1130534357481406472) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528440393833) (lf 666607517010395144) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 675616915825278988) (lf 11074117765)) (node (lf 15772000427) (lf 1008918477656555596) (lf 1044931877553242160) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 8264952088618760306734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 85222218137622) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3195205) (lf 747675608838094862) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1116988373152940048) (lf 9076897090125446414440) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 9298059833138968330294) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1071953478740197424) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7305649325995941199894) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 9297933718055750565916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 9298167931624653324364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305913909) (lf 134150821412952) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12953313437) (lf 819749701120606252) (lf 90165859713060) (lf 12953313437)) (node (lf 1400987) (lf 7527136360068471586846) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 792710508485935116) (lf 1826971) (lf 1826971)) (node (lf 8120901689) (lf 6789149491433807593480) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 6789194529629104635916) (lf 4765048839)) (node (lf 97318390292645) (lf 14227767363) (lf 1062950674377605176) (lf 97318390292645)) (node (lf 12027664485213765386246) (lf 7822320302841473335342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906709733) (lf 882795697320525860) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 3539277) (lf 882783597659455502) (lf 11745222791)) (node (lf 105564995961004) (lf 1116992771199516688) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939107644646129676) (lf 7822320312737077985344) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 1062950677531951160) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429642887) (lf 3219847) (lf 9076626829067826954262) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 100066027552796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 9298276029010826690656) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664461525) (lf 1108016360619688046) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413499013) (lf 954870335063883822) (lf 7231916401692590342182) (lf 99517413499013)) (node (lf 12953559213) (lf 9150593953745941037086) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1130533258238197772) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 9002803816279254106120) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1044909887320621064) (lf 1204357)) (node (lf 8486322024707295297670) (lf 12215148598) (lf 1098969576328790054) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1062934733740933134) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3440941) (lf 1062926485121794060) (lf 1138699)) (node (lf 1433647) (lf 864776894657298448) (lf 9003056050843736145988) (lf 1433647)) (node (lf 57730333745223) (lf 7822284277342989189172) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3391835) (lf 7305649324896429572116) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 13690830864) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122059348295822) (lf 123158187999296) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943791) (lf 1107993270875504708) (lf 16040943791) (lf 16040943791))) (node (node (lf 237595) (lf 116553870237712) (lf 9076545771971115532324) (lf 237595)) (node (lf 12953526455) (lf 8265105201110486532124) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 1130511267736879112) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775440055) (lf 7231763262812585050120) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 639588118269378572) (lf 2483101701)) (node (lf 7046733833) (lf 918844280247222307) (lf 882802289893998640) (lf 7046733833)) (node (lf 614467) (lf 8265096202707324796972) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1130531059751780372) (lf 942187) (lf 942187))) (node (node (lf 42334217707533) (lf 3391803) (lf 6789140487533087719438) (lf 42334217707533)) (node (lf 105015240155279) (lf 954857684640038928) (lf 134148203937872) (lf 105015240155279)) (node (lf 128106595147973) (lf 117659824472116) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1130504673351368752) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295408787) (lf 3260777) (lf 8560117993903508357140) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 7084261378811794538524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 9298167929425630068808) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 138004279394384) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 13087506460) (lf 8707691955289546227748) (lf 121506572181645)) (node (lf 1564861) (lf 94568603549726) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 698136016963354636) (lf 778315) (lf 778315)) (node (lf 8121147449) (lf 675614716265152520) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 7231862344203410636812) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1135019267223158860) (lf 9003056039848619868208) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 7896026214343152943150) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1130531059885998102) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3342661) (lf 9002758783581515202574) (lf 1171471)) (node (lf 26941189365777) (lf 900818886352863248) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772246155) (lf 9298077847537477845046) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 1107982275759226928) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30238650327047) (lf 3195253) (lf 8781388851895389683734) (lf 30238650327047)) (node (lf 135802102669491) (lf 8264925057125391384604) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 8265105231896812109908) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434528969722038816768052) (lf 1130533264412213352) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843357) (lf 954857689941966892) (lf 1098968476817162276) (lf 1843357)) (node (lf 1548349) (lf 7822320294045380313118) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 882790748511567884) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 8560036922513145774088) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 8560081960708442816524) (lf 13355786375)) (node (lf 130303739125901) (lf 14362632278) (lf 8707908139066776682552) (lf 130303739125901)) (node (lf 14430052551) (lf 7822338317239982850094) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 90170356006948) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3260753) (lf 8560181040999756775438) (lf 26939175854093)) (node (lf 12148170899) (lf 954868679756480528) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 109964048269376) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1130537659237564472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145171) (lf 3441021) (lf 82469278318614) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 105563585773596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 698134917183275016) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513076) (lf 6124949611188743929864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1026919682631049378) (lf 13087653934) (lf 8707655927592038826022) (lf 1026919682631049378)) (node (lf 12685058205) (lf 138549069316126) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 1130538755796418572) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 828737104132898824) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1044909887320686600) (lf 1204359)) (node (lf 7046750245) (lf 918839888039215168) (lf 9003056034351061729318) (lf 7046750245)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 698140415546802196) (lf 6510338137) (lf 6510338137))) (node (node (lf 9597722763) (lf 3408175) (lf 1107962482066653196) (lf 9597722763)) (node (lf 25841409253391) (lf 1116978477548142608) (lf 1062958370958999622) (lf 25841409253391)) (node (lf 57729796874309) (lf 105565196386356) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 137999850012710) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3318163) (lf 8781388850795878055956) (lf 1220629)) (node (lf 134702322573461) (lf 1135023662652096528) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978770662473870) (lf 7822338331533634011208) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040927409) (lf 108862053744710) (lf 16040927409) (lf 16040927409))) (node (node (lf 1269907) (lf 1335312) (lf 792723699739787300) (lf 1269907)) (node (lf 136902151184565) (lf 9298167905236374257692) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882121) (lf 137997836746760) (lf 66526426882121) (lf 66526426882121)) (node (lf 1117028513516142806) (lf 8559928836122088685576) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 6493920523659648335884) (lf 4630618117)) (node (lf 7046897673) (lf 963880277192015907) (lf 891809489148756016) (lf 7046897673)) (node (lf 1663171) (lf 9150548925446248644652) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1130537656821645332) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3375425) (lf 738668410120208398) (lf 112710479093899)) (node (lf 105015105872015) (lf 1135001672419213328) (lf 1108015258624950352) (lf 105015105872015)) (node (lf 127556839325892) (lf 9298276004821570879540) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835899593) (lf 1130512369932877872) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12147990677) (lf 3244397) (lf 1062930883168370708) (lf 12147990677)) (node (lf 34638441930775) (lf 86871887822876) (lf 34638441930775) (lf 34638441930775)) (node (lf 16309182611) (lf 138551887888456) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 138005084799056) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960965571011592206) (lf 1008893184392323102) (lf 882795692287361060) (lf 10551960965571011592206)) (node (lf 2056381) (lf 7084360459103108497438) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 698140415009931276) (lf 1827037) (lf 1827037)) (node (lf 8121131113) (lf 7231862342004387381256) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1543577607) (lf 3227927) (lf 8560027917512914272268) (lf 1543577607)) (node (lf 59926672416781) (lf 13691805772) (lf 8560172056890246201400) (lf 59926672416781)) (node (lf 125907840311429) (lf 7527136368864564609070) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603766799) (lf 3260743) (lf 792711605111881742) (lf 25840603766799)) (node (lf 4362477613) (lf 1116991671687872528) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 116560447045686) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484331) (lf 891813891691561016) (lf 16980484331) (lf 16980484331))) (node (node (lf 10256777044238822162438) (lf 3211639) (lf 6789194535126662774806) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 7084360458003596869660) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1130537662458789992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 1116987273641484332) (lf 1071946878650351652) (lf 319523)) (node (lf 8389140541) (lf 8265060166213724373022) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 85221547048972) (lf 6510321749) (lf 6510321749)) (node (lf 136905708437688) (lf 6789194527430081380360) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 7305739392490930634764) (lf 11208417415)) (node (lf 103915728511117) (lf 15033720928) (lf 891820484265033796) (lf 103915728511117)) (node (lf 15503909063) (lf 8265096203806836424750) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 1044925283906158628) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 3424597) (lf 1098956382189256718) (lf 44533509398543)) (node (lf 8929043885775664726162) (lf 12885426192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990904631520952460) (lf 112163071557696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 138001863278660) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 1098960780235833366) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 109961632350236) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 698139315229851656) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040562678857908) (lf 7305541231908302716936) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1368103) (lf 918833290969448500) (lf 828753596270444582) (lf 1368103)) (node (lf 16980091037) (lf 9150368781461153497132) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 747682759824424974) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054572732) (lf 7305793433487435923464) (lf 1139548161054572732) (lf 1139548161054572732)))))))
set_option maxRecDepth 524288 in
private def p41106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x253c38353818d3e50c425b91bf086600e49c05431887a1214441937d8a824df2a17c35f042950b62b99428a8570e6c10a54138e42504aa13d42705364752a14c18522a11e9e2198039089a4fcc2a387a723ae0c9c88c54278a2642f414c871f233d50962c39150a847063c88c537d8a8a15248df937d223150864268874a83f094c1ea541d89a61b429c4d389119d1e360da814e8f131e343198788a83700e49f95419835a053a3d3c039089a4fcc2a091d70ce21e9aa0bc6710ef550563508820a827108c8cf47a58ada1e92a08c6c723a9503e21a86950ae211caa06c2b526b9502e02a8194a7ff502c7e0807527fe4632a05c22b011a463404191c90d1610d403f915100b6473c2b9847311c2247c49c87cb0d65502626786d0a80f063c8d8540584fe09c41ea54038866063c8e791190ae6151c239844d28034c7446d53ff8452064c8d853fd8b9613f29d9d3b311994fee14080cf09b213ec8df803908954fe6009801d0cba474c3308281237e13ec06753f7a6f224c29fac64f0ee94fce219866927031514226446f886a11ba2c8c43d09724e022c7c58f0b9216429f8c5350b194fbe39a867d0cb14fb60c69118a7d7151c22653e9a7ba4f9e9ef815e919310ec46453e5809a4f8e0d693a8a7c310d4239815d27bf0ce446f53dd8d2a15dc2394837923e20da1bac6a900ee12121b9c37307820dd29edc5350acd4f6633887d90d854f5e032809900214f564b1884286732534430433586720ee419a53d38c2a11dc2c4531b81064c6a9e8c16d0c2e16329e7c1410bfe15929e6c63b0f0a24b44b7895ea797303464e83e9180530361ef83d907b630329e4c1e1009e07d23bfc4cd0a2d1de63bf86410ef14f1e13493c592f222664a98898a7871d343a78d06a783147428a80a701e54efe12382a8a77b1a040fe45598ab2176a9ddc09f01954ee639a8776a76f1cd433e8776a76b105c1b65271a4e24edc9da92b0a76f49c493653b58f924af29d9c96d11b24e62938d271256e1f1c93552718fa21f1493853b1813e03ca9d7c09f019d1e9e39a877a8f471e8c32487a6842f078c355821689e3104c27853ad887617cc2fa8468915f25ac45753ab851a0a5412680cca753027c06653a78342066c06653a58a6e1d029d1c8db274325bc4ab539f83ca0934017539d804219629cdc699273310d42385397886a01bc2394959929a25629cac2f507a94e4e0f186a70cb14e463098516a71f1a9c03a8212a71b01c49b94f89820a041c7c4538ba7162b843a58adaa7171d343a78b1ea71325bc418538791b225b441753858f5e3d0a9c1c24b058923fe4b588fea703012c233537f8cb21fb439d85daa6fb0154233531783ba4c5c0f6537b8866112a236c43508d94de64b688d8a6ef171c2ec84fe8e6f1fb439b53758866198424f844a8e6f1cdc2ed53738496029407953718ee61ffa06ac16d0c2e072a068c0d1002a03529b7c52502154db62fd845109fd1dbe360872c8b671dbc3af865889e3092c17382ca89d713ac2d984f0a6d715f441388769003180440053698fd61ffc40087350cee19629b3c1e1009219fc19281faa6cb015423148178022205c40a53638ce6118242bd345106920860f1835d0429156e41088568aaf155c2ad85daa6c3186c0ed535f8d4208529aec1e30d42084a9adc2fd07a94d662fd8502a6af0bd41b7481d903a24442d54b87957a2e1c05b8b4ca6ab10ec0f08057005d4d4e3398722a6a319e427b8460a69f19e427b8468a61f17ec2ed400180120004987534d92de214a4a2c96d1289256e410895aa6971a0402b8464a693247c46a400b8a8e0024000800aa61f04bc98785aa90ff25bc43f48838ada16aa412c82511052166489812b104a2162054c1a101514d1e15882ad07a94c9e993844c801716ac005890d12de02d4429812aa68b25344885343861a32ca99bc1e3266d4d062fa933f899a13fa99bc2150d421ab42624873a66e21ca99ec6ab04294cee0f18216a67303c4165533792fe248299ac14b027600ba999c137028a00ba998c24b05954cbe2fd8562a65b078c3568216a6571bd428053298bea13fa41ec8d112c620f2993c12f264b234c991c94d10a924fe4b1893ea6431cd43ba530fa61e214a4c0c96313014c7e3f58800a63b25bc467531b8d5a0852484c93f12c62342483c84d124522564ba8894904f209c48348b19212249c4585319a6162f540ea8b3ea6170744985531791aa247c440531587de4bea005c00b00021124989c5ab2623233c987c96f12194c36453896b10d54c2e0e68b76a613233c4b7893292ef229c4b58976a60f092c16353058c7a1e82981d2e112f54c0635187a0a5ff0f2416752fd83ca079c1ea52fb84960a4297cc4d10bb54bde1dd82c6a5eb1fac1fe86fd100520a6414884b021521a6460884d92ea21a2415c82b10994bce46088a592ea2292978c43f0882176a977c5990a661542976c5330af94bae17a92e984960fd41ea492b832e17c40d348c98cfa119a442c96d110920b641688c89027204c495863a9143254c450489d92fe227208bc117005d4b9e29a856492e725d44b952e5917e4b8e4bf887290f7249c43d52e1905621ba96fc197016606a496ec10b25b721a44ba8848957b4b6c61780b515794b6e05980b916254b660cc860d0812070296bc6d1079e176a96ac4d30a29) (ReplayFast.packedGroup 6 0x1a4c103833b074a0c040c78189223245440898547025d5026217869f27620bbc0e4940506ae500e39e87a0a7f7253c04580892392463434c84350446467c11391b103be063c0c491cf223245440898573280611cc8df88db11be01444b7894d125a233c40a88610022057c04b833b06924fec8ec91d30d3a51124a8c11302bd253e04580891cf239dc0f186a10426085414b841712a2467ca0682ad23aa1e3c21e9447237e10cc8e7940923b21a3c4a7836307aa09fc0d880d10e4213648e9844b0d8e50cc46a494fa3b21a3c219833b1cf239dc8a88575282e0d541ea827f0362034426c844b0f6a23544a78788a82f45448ec8575067646c41b887bd05ea0bf4a1688d5119e247c4b78967121a1e2c2d58731282d50b621993f3089a505e8eb8541282d5026219940d23aa1a840f18213055a085473c8e772896515c8e9827f03621b1c06884d90896235448f89410db61fcc8eb86710e6a502432c478fa81a475435081e304260a5c8e4878f283a1a44a1649518d42078c10a833b011208e407d91b1217a20841af809f22a24764a3391c9087a473c4a88575119a25b442d815f0222044ca1b802ea8cf1a840f182130586475434782970f1e519ca16d42d23a551b608080f5233e42f4a35c2b326b9254604f869f087a473c4a891bf00a212dc01784850a2214f42c654698c96193401754678d2a4e62a32c43d0cde014425b946389f61192a30c57f0bb5516630a85daa8a700d4a1154418a96475aa1bc04d2231254601c84330202416c225844d09b2151c4a89118a83b50348ea93e38d224e624a8c04d01f64f8c85e4471919e112c22684d90a8e44640c2c1ad009a0332001d1d108e20614001945323a5000e4a881850cca475c3ec91b1044e4634350941d000647224a8c1850fa651648eb866523a506164a8918d0446467c0c29435a88e46fc390866723a50616a1a8951231a089c8d88185239109ce1578273014a095a0c2d1d900c218b431491cf281e15c447088d9123e25b44b3882f286e47640308349030a4542a1bd1cf0f6a1e2aa1ac951231a089c8d8865b0c521a74a2586c323a6199433391d7237e1cd425b91cf239251043d049518cb618a431581e30d42084c10a86c3052e0ceca1b91d9286a46c4410915100be51848df86670072474c38d895123a9518625b91cf28b64722a1ad435239d50de35081e3042a512c1af91d32362199ca1b945fa88e46faa2ec063281d515e1b2836907a95156386872888e34744238945528a7515c8d8945303c61a84a15542980be50a2a2dc695287151663eb91b128af08e4a28545588e2512c8ec94550d3e511c8df87210072467c8e787b50472088c8d8918d1042078c10a91510676017c2ba808f0f1220e445e8968a8ab11c48e4878f0d42514e8c6822328a31c848cf544d92de24b431d494f923e259a3c7d44b23b21a5403184350e361c848ea919f0472088c8d8918d1042078c10a821322a20cec14b93dd0aee238448f894f12ce1c1431b878ea8971a74390919f0472088c8d8918d06be1e960f1821488e3474c23887a50f561afc8ec944d231a089c8d887d9239e475c39887f3289600e42a293f30eaa256e4ad88d4a89f25b44ae544d88e21e9435f869f23a6078c10a941d073646c2a0ec69f03c6084c14b91d90472467ca0682b323aa42f402e941d289746fc25b8b0aa83b1a3c363803912a3023c41c88bd12a21c1235fc69f087a39e43eb91b1044e08e48c6919f03c60854109940d0f321e4c15684850d7e507432c47a588e21e948ec91cf0f6a2cba3d2d447237e00e48e787a5231a018411391b110861e9aa24c831011d1e9634f81e3042a1e9410954478d3e12dca1dc6730d8550d68ec87bd165d1e968e78e791cee0d7c1b583652362454411c805f233e4d1c3d286730ce246fc8eb942980724fcc421d389011d1e968d88239233e454402f91cf0d3e021c36182eb096e46fc3e7803915f6023c0ca838710622b7c4b7832b119e4fcc8eb4471a3a6472421a87a50f5611c434286a10d361a748c691d523b2077c11386c723621f648e791d70ae21cc49e644718f56018c8e7800323621f5c3ec943b23b2475c8c68695281e15c439887f311b623844b7891f12ae259c3aa878b0a920d24a1491188007018c21a8227047246348cf81e30426503414b82b323aa42f4348847111b223744b68963105e210c047800301cd50b636394348f4b47248e99437236250ec8c687a50c9218f434d869d23aa1b1c8ec869903be018c21a91cf281e236c46c896f12da24b4417863b011e1cc401c803523ae46fc88c855f064e1dea3d2d1d3239e50ec8c68223233e1a6403187a523b2503c2b888e1123e253c4b3871f23aa1ed4363878904021c123d2d43b231a1a64a2081df00c610d43d2808f006a4464a16847311b625bc4969445a8221e82a21c673237d1e9621a8831107225bc45e892d11c650443d28472a8830cec031943922a20d848ec940f11b225b44178185811e00d40c29118a873018c21a8573287211caa1fc8db273550f602681ad014209c406554118e5e18ec38f9410a877018c21a81e30d42208410a915106760d7c8ec93dd0aee50e646c88df12da25344178861011e00140af5437a392018c21a8227047246348cf81e30d42084ca06829723aa1b1c3488471286b2384a19c91f2863)) (q (ReplayFast.packedGroup 6 0x1a5421a806d27ba238448f89670f160cec1a48afba31a078c9af456b830e2bea2b3c5670b8215aa9fdc95b0ead2bee8e4915115f6473c2b991b1097a46fc03687ab282646341a093faa8272bec8e49151239e15cc25e91bf0d7201b43d581e3042a0cec9fdd3ed27af044c2a3815f0b56219445e891295f745448e48afb231a4e068d883410d3201b421a8b07a39e15cc23988df129a21840af811327d92bee35081e3042a45448e491cf0ae62c0c57ac7990b1d20560c98fc0889747440018fc10326112a3dbc18b22a1038e34c806f03be10d404c829927ae208c40f8815117a247c4b788e311162104239820702b2038a3c3c43b08cd112e8d8844b0cb61e1c25e91bf0cce19a48e991d70f6e4634110945092bb039c9ea88dc8f6f473c8d881e30d4208541098721082e504c3e78afb08620fcc0c383b907da4ee41b84787a3621b0c34e91d90f6e2c1a225c6bf0f0e416c8d891c9086a01b44ae918d0d320d0456b84bd239e46fc2b9803f08e6236c4b788cf08961394110945123a52b5e8d88095160e2b9c023838b071a2b5c57a82f507da0cba99bd3b5082e0f2416249618cb2094c38782ca8f0f46c48e48435008a25848c68095097a473c8df878722a2060c88c80410a8e1134652c8cf12de01bca1f478780de10d41a0878692c31afc4aed1c9239e1a840f18215067616148df843500da1e1e2b9808b27d91c161868ca48d7f061c8a8462d8ce21b0a2c2c6a104e312f4a1d408b8082151c089844d02be2334044c96d10b5000e8e88003011609c404485850fb2475c332866923a646fca32905b020251422c2c08b0d3e09c432d862d0c5218ac04386c3288e46fc8e7866723a6512c38d872123b247548cf822305b61ed48c68705266e252419d896312c21e1a044d1b1270246c49fd87ab01161a7c21e82711cf239dc0448227047246348cf81e30d7e51aca06935d26360ac48e7895d0b0a45424aec33b23b218b431481510aea0dc43c582f505f625744b4896d117a242c43285ab02be15040899119009a50629fdc08b04e208e4a1a919e8c5f17442c4408b8c5e1eac8e48063239e022c3eb87d923b2505c8eb5381a702416a045d1b10c5e4724031808b044e08e48c693fb233d4e06a36878f844e4632385c43b00a2518a317c70b231a089c8d891c900c6473c31791d9281e15c40c7818911be44648a8894d02260d24430815e8c5f018c138862f0c52512c8e9866523ae1cd40c491510ae611cc46f894d10c206248a8869d031e44643d081130676057a385d1c90e16467c031878e8e17018c11c822301f646c48c690bd03c61a8410a835f28ce4762138c2710f56022c38591cf0fb2475c044941d23921f5c8ec869f284a467ca15918d06ee1a5c2ba8349270150ae34f81e31042503410a915123aa0cec2ba868f27015096111918d03c650aaa0ec7d723b21f648eb91cf0f56505ea07857111b225b448585ab0a92508a385c08b011209c473c8e772362089c11c918d233e078c350946d26ba5034a35821520b60ac49fd91c9087a1c2c2c2c363268e50140d880d10d8212142c29409899a146a385d1b10472467c113918d281a4754138808901164fec8e486bf23b21a3c35081e3042a4d7415891cf087a0cec14b87ab22a20dc42ba82fd2702475c33886590d8a1e244b2894d12961c2a9c0c7310f16257c4ae896f12da233c48593808d7f1c8435f53fb8d42078c10a833b0f56507446d88e111b225bc48f896d119e259c48591cf27f647642b88788a7f71eac3e9836b23ae45449f98573237e1b0435d85ab08764df29c0d38127e6510a993c343068250948ec4377831245421adc8cf0a8e25bc48685ae84e30224045827120b6040407a946d233e42f48c681df044e46c4217835b288e46fc8e7843306ee0cec9fd91d90d2e4c9c14b8207110e25bc4678721089613948e9532788661c848e984e50896242499353fb844e46c40ef944b0f4e474c46a84e5123e25044459327052e0ae4103869323a94c9e177871f04b247544a7c6c70db90d6e138905b0202467ca36918d044e46c421781df011602248e4869910aa0d6c8ec91c90312473c2c7857108e31ed46b5435b844e46c4a25847106b5215621a83a50602063c0c491cf223245442b9811308e6236c4b7881510a60044056812888e30a5c34c843503be0cec1b0820722a2223445e88e308e615cc8e7435b8d3a10bc177835b074a0ddc1fa818f237e0a4c21d83c903ca093c9f7833686b71a6421a833b06c245440c791cf223215cc08993e708e509c60458089129e463411382232362467c9fd835b239e46348ec8697288e46fc21981df085e0ddc19d8271217a11c414b8207110e25bc467844d0a8e508a238d1d90e3e47541508c8b0f6a473a1bbc433074a0c040c78189239e44648a881130a8e4c9a138c09f231a476434b9447237e10cc0ef833b04e20a5c103888712de11c48e742718d3e10f473c8e7727620bbc0e281c90a16144c390827f04e20ddc97e86d105fa0bd432c86710d7a329c8eb87fd1a7a1d3469f435ba7f6511c8df84330d3e253c8c68223233e089c8d8808b0112512c8e991cf0f4e2354469891f129a24bc44588552812504485e435786ae0d6ca02541183be1c7c8ea869305425044103833b0f4150268e79447237e077c73c8e77085e502414b82b923aa) (q (ReplayFast.packedGroup 6 0x467c390871f23a64754363878912961c0a9a1c129031a473c3d3843d0006121c57d91d10fa6475c9be869f025201dc24287990afe46c42c2918d264e39dc025859108ca39e62fd85649cef475c8d89119066a159c1868c8e95f71e9c8e8869f0006121c36181292362473c73b91d70f9247443398afa9cef1e9c8e8869f0006121c3164d3b8e0e18dc3c541298b0a04a2667d3cf03b516168e887a70d3e10f4001848703c6020c242856d0b0a084c10a833b0f32476414b87ab0e2a475434787890e12252e4b2894d129516163d38003090e474434f91b1199e1614361867123ae473c3e48afb831a2bea46ad1cf0f4e474446a8002999f47443d38fc10006473c46ac4a528bd002e347800a8f4f47448e4843511aa016c73c87ab1cee3f04039807522a2463434c87a723621f5c3ec91cf23b2475c2b98349199d1e9e46a8e771f8201d48c6807322a20d048e4869903be01c485e805b086a47448e785731a76467c38f91d505421e9a667c7310f16333c4b24e7991aa016c8e4843523a239dc7e0807300ea01c48a8918d217a077c34c8e790d361a748ea91d9054215dc1a487a69cf3000c8e88e771f82472413891bf0916473a69dc8d500ea34ea73bd1c9000612648e7493d92de24f23d3c7a7040d34ee110918c9a5b13342ed451d8dc2140a28cc5190b96147267ac6690a961d5a667c94d11be11d2583c0e7107f25b441f494992c62522580c25f0cce13944a748d5a392000c24391cf0932122c7e088b5a37e221e02580948f4f223445e88e308e913d604b80e682c325fc45a83b480171b1c3c5895f12d225bc45e892d10ca18ec006815e80074744001805b0016020c040807700fa46348a88fc1217a077c27a87a70f561f5c3ec91cf23b2475c1a486970aea1cc43c5896512d2253445e8889106a2194103815f02c2001406f808e8f4f13d403e90bd00ee3f0404091510106463434f805b239e088c8cf9447237e2c0423e87a723b211c62ba84708f4f10cc39091d30cce1e9c46a88cf12de247c443892f28212c0673c86c327b219bc8eb91d30f821fcc2a28d3b1a5a17f43fd44f580ee020c094d18d09ea3f02005c00323a2002c0c981289223044c46cc547008204ba094d1d10252000a42ac5490b55214e309862686ef1cd43cf4129a39224448c686991f82002c09487ab0fae1f648e791d923ae51742b8873111c2247c4b3878b06920dda094c00b031224448c6800b00b6004c8a8808511b23f048e48699086a473c2b9847311be253443088db12de214c0ef8e79031e446401a811302be088c19d8349233e47642178855074a416c1808721025204bc0d185410a922c049dd93a923ae09fc400932091b33f048e48699086a473c2b9847311b225b44179453011d2c063398671288246fa488c00b00b601fc03d90bd22a23f048e491cf0ae6244407d919f0e3e1c840c791d523a6446434893e30d8e044c47093e1123e037ca184911a2a23f048e78573284615ae01a856a801747240058075231a1a648d8807322a20d0421a805b160d15ae2b5808e90b70c342a5812e8f1f18a49cc456b907222f4471846e80173f04005807f231a13d611391b080173f048d8800b0ad606542608227231a3f04009801d00f642f407d80f5233e416c38f81ad019a13d428c46bf8aee0d149f4456ba2a246c402d802123923f048e78227231a15ac11c919e8ad715cc35084350e421c7c8e991d50d221b1ca1c847306762384108891f052e50c2225c3f9065d002e7e091b12392002c0ca878f239245448e7857300b60084009801d0d4201ec85e80fb01ea467c82d943d035a0334065827f0502112c2b591d90b1e51741a288df19962534104886118e2037c0b0456ba3a61a8473c8e770fa6515c40091d704221fcc15a84f1199e0e0467a444ba3a639e436187cf0ce220048eb87f31a75002e8a8805b0046089c8c686a1239e002c36187ab0896475c3e991d9068a516a225c573086a4df42d5890d1222242c4b7894d12da255c46f883510b611cc04786290c6600143ab837d02bd002e3398671237e50a48eb4003a3a2000c7e0844b0ad6064c0c3869f087a12ec242856d22a2473c8d880950d7e012c0238045237e446482d8b0100161eac36186710e0915ae0018fc123a2064c0c3856a95f7473c8df91190a8e46c48eb83350ace4d0a2b5d1b1239215ac8a886bf239e15cc03684bd237e2c049f646bf86760d0457d456b8ad61afa382d1192362475c19a87c90e0915ae8d8806d012a00640258047237e44642b587ab2702473c8c685730d42085419d93d68ad702540239119009646fc00c806d086a473c2b9856b231a0d04580c7cf27ad15ae35082150d860cec32d808a8897000c7e091d10896064c34f843d097612142b591b102e22b5c580918ca6bf1c7c28d4ad783c64c6a2b5c56b0d3e12ec0c6843d090a46c456b918d0f6e2c069938ae695af10f42429119239e18540f1931b0f32163429a80951602012c2a391be8f6f1e641b9456b8ad61edc0c591b08f6f1a7c21e84bb090a15ac2c391d9239e1ef4a2386c3237e19c48eb85451a5a060c9ed456b832646c48a884bb0ad646341a08ad68ad746c434f843d097612142c286c3237e19c48eb91cf0f921514696818d27b5112e0018fc123a2472422587ab0ad61f5c3ec91cf23b2475c2b887310f6e) (ReplayFast.packedGroup 6 0x21f2438c8cb10e1213e465884e917b249c4764823917a208a423c8bd108d20e645e8838903f247c40f48e1923e2382431c91f10c523ae4a988ea91cb254c472488f92a6223a425c9531095229e4b588a6917325d445c481b92ea206a474c97511d11cce4bf8732917725fc45d48ab92fe22aa48dc94d130524664a6896491eb258c47a483b92de20ea408c96d10211cce4aa87328c7724bc31d45bd923a16f248bc9190b79245648d85bc917724542de48b9922e16f21dac8bb076922de45c83b4903722dc1da40119036004240cc819002120464088010903f207c0084823904600428ebc06927c50dd621e8374a3ab1264a2e51d383c24ef28e8c7ed2749473e037939a81ab067406a48018fd620028e4c43b26c946fe21d9350a36310ec9a7519f88764d8a410c07f104104760cf811c8e831fb43a0425783ca095a109c1e3042508460f182108373066c0dc41fd83c207f20fdc1e103f507de0f081f683f307840fc420f83c6083a231c43b08c511a621d84688da31fbc36847ff8fd61ffa3fec7eb0ff91fee3f587fa890b10f424242ff83ce0bfa0fac1e103e9072e0ce81ca90071fac401446588761192230c43b08c1219603f886488cf1aa4233518d80fe5052139c1e504e5454603d946aa233020c99650bd88764d2a82dc60125e9290e034806f216522261e483c306dd04a60b1802e800704a40c380028dab0c7c1ea429580ea078c159821280074544001806d239204a436a86ad00ca42f444491b100ea078c82d82130566467a147c28f07760a5245ac5c30a35000e00191ce8d7f01d404a400380061b54094807511121afc24384a31169239e38a87268dab222436a48cf81c2056a382c4a311cd1b568c68003045246c235fc00323621b548e791512362000c3e881290d7e01dc21e81e30d5a474498d821306760ad415988cf090a15b430a851b0ba2134c2c687990f36290c32c865b031a4464382808b0cfa46fa467d1d10d7e04a48d884b9237e000c33081e30d7e1ab4094807704260ad48ea8687239e1f4435988cf126547468d880030476467a467c96f119e39dc9f6505b8476000a7e0c7150e5539de02088e695f70094065470b8cf21c2a534c41725d521be43783b5124e22ea10ac07503c64e3c35382bd058208524b4c0750015223645e888c8d7f04a40c686be842b08544abc35507a91afe35f8889832604a2430c4cd0a051afe00191b10daa472400191b1239e125c88c868b086a04a40f180751112454408985730d7e11cc8ec88df0d562534430895106760852444c187025121960f1836b26791afe21a86be8f13205c46d456b8ba2164a094c0031f8208fc8d8856b00c604a48e4456b91123f04001823f236208ac8c6856b0106002c8ec91cf0f72003c8a8857503c64c6c19d895110ca22f44b4878892970a5c073456b80063f0411f91b1031215aa4a3c1e306be1aac108456ba2a215ac444d11900063f0411f94068f4f18643aac4cd0a291a5e0f1821504260d549a3456b80063f048e4822b231a078c11f91b10d2e467c3d3807b0ad647641af86ab111208422b5c0031f8208ac8c6807b217a126c2bb856b01ea1d5482d47a79f82044c00191c9093610d4115918d03c608fc8d88697233e002c8ec93dd0aee237c4a6886102be0cec3d382148017078c005492d924623f64ba88fc91cf10cc33093ea91ab06ec0ed458390d210922aec4350b0515662ae85589123152c226c433089909ce365827291130ad428c481587f20f523d3c20f0d4e0acc28c47558d2e467c00193f927fd1c0e34593988dab08a48c64697800608f47e0400f83c6003a2c2c0eb005d160e2b984728253018409481e3231912d60f1835f263509060f1836b263504a6030805f231a4544007c35d2635002e355942e800704a400591510006062c7e040038f4e000c24391d1087a04a42c187d923ae1f5c8ec873104821a5c8e787ab094a46fc339937d0446467c38f872123aa474c36386650fe61c0c3aa93a1128d002e25a919f025247442c187d723b209041a4869700d61f648eb87310f56473c2ba878b12d222f4432815f001e1c7c39091d523a6199400544b5848201ac09491d10b061f5c8ec869703be0d243ec91d70e621eac8e785750f1625944a68889096a081a2c1c12911aa205228ec301122114462c19460896b1e9ca1391d0896714442ed4467887a02042c38484848304a48e887a70d3e46340f18083042a0e6c3d391d10d3e000c243843d231a020c2428615025220840f1821506be11ac23383790482224446588e7096a163429a93d923ae12cc2a28669086647643d8873104260a5c3618a690e2a19bc8ea91d30d1e1b1c383863b128e25bc4964467825247443d3869f0106078c10a835f0006121c21e84850c2a20848e7858d094a17042e885350a7646fc339846726c61964028851c825347443d3869f087a000c24391b10b0a46340ef812900ee12142b69327239e2bec3d5894b0cb619cc338866f237e475c8e984330a8a39dc8ec873126861a5c3c5895f12de24b446789570c76113c36a8754a68700c404a4e778b0a46348d891d1129619c48eb91cf0ce646fc2a28afb0f4e000c243869f087a04a403b8485264e1e640c68e7692972bec3d591b10b0a46343d391d10d3e000c243843d025201dc24293270ada4d0c8ec86970442)))) (q (q (ReplayFast.packedGroup 6 0x452e04e809b030e121c0018229235e452c8e7857311be4d149efc6230b594ef6388870d123a1f8a9c7c8df268a16b204ec09d2322026c25c9189231e000c243903d031a443a81ec62306b5027604e8e6ba18208a4733c193216d21660d1812a813b064c04e461d919640f22b7c8590b5d027604d84b9277a4e940018487030e02740c691b522aa0d0488e80e1822601042a3938f0866019c0ef890d12164c7440b8089110a11340ad862901c2081a04ec0030136121c25c93a5277a061c03381df045206348a58e671cd610cc88981130082232c2a388cd11a620449919345013a0264488812b0b5e16ac1f185e5035218742b788bb10cd0d6e1ad88caa77b470c11491aca76745341a091aca07b4c6c81e53818a9216ba9b8c7cf23314d962f9856282ab055440b53638bea13f2140c4d909be033c14091dca66f500498dc03f2635348621883b906d92c0e334844c95cf476c2ba91e6958b46842ba91aa91f3186420c81ca82bb05740734847809614b63398464867f1a743eb86c282bb14b442388f8813734840ae809b008a061c19f90ab217e42ec2b9806d031a064c85186bf216e42cc1a0869912a24f7c239433f867e34840ae809b008a061c001818d03261afc5628ae7110e2c0c9c091b2960701a42b9846f1606237c07f83392332461488891bb86822542573c33f1a422b9a638c04127e52b160018ac515cf1c7c28c4ac5a35e453c8c58341233a03fc14c8ae7266e2b12443d14b228e08848a4433f867e01d48dd433f832634840ae8187031a0cfc85b90c1045242ca19fc519067e452c8d791132366461c34c857302262c0c49780df0e2a31c219fc33f00ca4d8c8c59191221e463c2b9868b022611bc58188df0672254419d892f01be1c54443536380ca0d049d28229239a44748e78573267b237c19c8950867f0cfc8aa51bb8136465e0228094a0b3075c30990498a3613346fdc0a30199315617b811c910f31540ac8c7082bb000c0ae81931a42221a4b1c69d0fa60dda443c00312c6146438f888726c9348604d804500ee0252665c1e30d4e1e94017897f85f604722a1c97f236a461c11291988137026c0c3800302ba150c81690b9215642fc2708ccb217615cc690818d2146151c68f8d28999701dc4a98ccb2181347e2fd88198ac6174427f4543831a150c9be8003013605740c38519129a47642b1933f1a3e472c8e0905d22a6446c21a8069007e03e404c84e1022628dc40c4d1f831a4df46fd8d1f0ae62c0c07f80f90e3e414a698c6231a61347e8de90591a3e445a6fdd049229a443468fc4e11307151c68f45438006061c04d815d0a86260c03281930a32465c6fd91cb2382476c82e803f26361a2c9d9519781fe03e482993ef1bfb01d44ba4dfb82ba260c9f585731605260e8249155229e45343458069007e4ecc98d496d91ea23422a1c003013605740c3807706ea25540c6819306e6150c9d2806512da260a51fc22920a1260e8f3919106924fa24b6c96d235a444c8dd9187086619841a4862092db08a48c4910f232e10cc33083450c4315d40454543a2aa452c19fc229228d05764b6807712a64cf48e0849f23b5026e0c393bd205a4d8c0258003217e026c9b890c0813742ac6fd8dfd0096332c85d843500da15cc3458a3f08e6236c46f8339268a260c30e8621031a064c85190b7022600ec4a887d102ba205c19f85ab0136070c2a18d3390fa16f24c1c5ad0b521f142a08982999742ac03b837512aa431c85983490aea1ee46658d3327db0e6c1b953bd80964ef49b8c67308ca1e1c9be9370a7d315d4665488780ea221a9ded3bd009606349f4894d23b2184c3bf846508c619f42b253e9a77a4d8c0c380030a324fac9f4819327de03e49f653efa0be41441149054a7db2c0c58293ed228e15cc8c753eda7da15cc8d9822923b54fb63119152a7d7064c8e691af0452462c9f4c07527c71a9c9f0c7150425206640c88f50a554f7649886b2a7b7157c46453bd80ee221a9d2d1b323b608a48c752dfa5be46ec3dc91b4a737454c9c7c6230b5d4df603b8952a6c74df403b802100964d8c339878708ca17ec21d85190d3609c438d85030ba21b3432c875b031a15929b2d365269612449c0d1a10442463a9bed36312a6012c33984650f0e4dc62fd8519099a1c6c2815365a35e12448d953638006221c03b8962a6a313440544e759ce639d42ed534f89c24dea3c7c78f26f54d2e8c591af044246729a1c0ff01f2414a73bce77235d4cf6254849d23854cb626a851aa64f1a94242531b89c24dd297ac7e50e6a1f8a975d3a10ead4b7e3de87d123cd4b5e3d487350fc947662e485d10a2d431626a802e9cef467411d91cc93071e1c33e90c492c7258c8e5849323b525fe4bf91a3044246424bfc229047646124bac2b512df1a9c109496d92da472c24491c092db127424891bc929b16fc4a6496b8c261dfa4b2d3230021258e254849123992556356848492a71a7c242494d8b86145a071c0f701c524be03693e0924f0f9c96f491f8fde4b5a48ec43b27dd23b63f59370834f065c0d341bd833206f20e1c19903851fde3f387f683db07740f641a9832e06a20d5c197035506960cb81a4888f10cc223444988661122227c433089d07060cc81c0837f06640df420783be081a239c43508e511d621a84749197128c73b487d9196) (q (ReplayFast.packedGroup 6 0x84c14b80e7012e4764665463788d61462310c0e108d6027403a89750a31187617a832e8adf1aac10942ad8d661e2c48c893681c3064c0708e77013a2b5c03a86ad0426105c21e80e105590ac61298658855b027403a818d03c6026c04981870e2a0b2c1e48251005e0474120c5c902b7174428d40e18326056c04d824101c2443a120c09d280e1ab49ff87d10f8a451a0adc09d00ea0634168809b090e09041568a43221e472c42f911b086619843568ad70d0e01040c386b304260cec8a98931052e01940898089128a056c38380d90c722042156c241013a01d44ba81870a32000c07c809d00ea06344ba809b090e12e43568ad704260cec20b82ad23160ac47408e7f22aa447482f91c300ca4f5c022905912922b9a158c09d00ea1ab456b8213082e462c1568297031a25d4168809b090e0ac4330856f00ca455c8868687119d15be19d8075031a25d4243856f0cc20cec03a818d12ea121c00180930c42216434386b312664c74465861d1c42388c82c89488c4319848f5915922421a1c1ad8e670d6515be33084330ade455c310911e8adf1a2433086b3126624c498e8945289e232c383910d0c6e15d43c5428192661aca120c09d0e120a04032856f0482472a2b7c28100ca1c2404e807512ea026c2438003030e45648aa91570d5622341094281813a0b4403a809b090e000c2b78a43221e472c42f86610d5a1a1c3598093031a084c499893122360a5c98e883f00824dd498d80e720ba025c140456f830e1c2404e807512ea026c42291cd1d0239fc8f3915509721ab456b91c304260d941b49347231610b424380030126063488e85470082188c089856f2736068c27081db20b2417a422c1870e12027403a89750a32027403a86ad15ae084c20b918b055a0b44158809b12ea121c001818d108a223442cce851d0e455c88f94570a8e0104465811306b610b4469861b03b64c8c42c4845813a01d44ba91eb0d0e34ea384c09d00ea25d4168809b090e1c244228065030e14648aa8689056219843598933263a232c0c6910c8e130b4403a84871486443c8e5885f0cc21a2435682130d660a5c49889450e1121160c3809d00ea25d428c809d15ae1e0403a86ad0426105c1b882fb052e0cec21e81e30136024c0c6802f012e039c42283391ce2455488e8ae712a139c63c086891a77026c049809d00ea0b440f18487087a1ab456b82b10426198414b841706e20bec017809701ce20fc9ee49678b9e176428b485fa34225d48ef455f8abe11a2158c09d00ea1ab404d84b9090e000c8cd8e711cde25d456b8213238a0cec14b82b1055a1a1c8a780f920ae01140c3818d20b245348c5911500ca217c8e38949a8ae10b40d881da90bf15d44a8885f10c625244b38d3aa29f01d44ba91c5111b0a5c8a7888ca31718640e5514f8d0e23c447a8945126a1c1c31586b28143028412b51478f564b7c1bb91b8a21f472c25d91da8483478412091529ccf1494330893312624c740449375088e00142ca815e96331f443dc919912d246aa497c4e112d9233e4658887a6121aca04ec887013a42d485982211ccd2236311852e907b199c04c803f04be02ec41e937a910f027404d80030326061c0c68543097612f48a78887111a4614887918f231203fc2a385731631223604d8487030e453c0c9809d110e10d40c68543097a12ec34c91cf228e236c46e88df11c623d419c9345111a233c2b9918b125e50049fc518ba2220884889514f813602740c9854309764d2a8a3d19b044246b204ec09d228e064c85b87cf217d451e04e809b090e4e9425d84bd229e462c8c7918900d2061c8a3857308de236c46f934d0672064c0c69187221e24441bf8950a29f026c9d284bd09760274243914f2396470421a8699239e236c46f88e306722234467c06703be064c0c3818d2366454c88d83410226010410388cf102d453e033809b090e46bc8e788dd11be23d419c809b097a121c0018193229e1c84311852909be1f3c8db5401800614bc2ce85a316332c644a691d90ac546be04d84bb0f9e064c8d7492f8d3210d403381df0226010440b80d9125d4e9604e819328024e92a03d1cd0fa246baa00c1930f964ffe3e791b4a7bf137c9ba496d92da14aa521d1cb09724702070c7cd2365027604d8487013a12ec25e80e1216642fc85d90b914861a640c390ab0ae611cc46f934527bd4fe62a385aaa7bf06342d5854721454e6e2d793110891038604d809d097a12ec24380e12316463c8c48069030e451c2b9846f11be4d140c685ab237b151c88740e181360274243800301c246f48e788e3111a237c19c8699086a019c0ef8193030e06349cd91b322a6446c1a080410226081c4678822a737473c46f9345273615cc9ef539ba21a151c9cd53b38a8e11228dec09b090e473c46f833900ce12f48e0914f8326061c0c693b3229a44542b9895081c3026c04e84bb097a46f48e5848701c2000a88bc5f50c4d39ae26684fc81c3061c8a78193031a46bc88b834101c1027604e81932749027604e8e6b21654e3e9a288dea297503c2b8938e813b02748a59191231601a48c5809b090e1a2c9cc937912624fa48c9871d0a31452e0c9914aa7df17dc3fd53eb929a214a8ddc65f0d65452e04e809b090e452c8da91cd239e237c19c8067030e06348aa911d0ae646ea9f4c65d0d65) (ReplayFast.packedGroup 6 0x17485f8d3b03620a5c06580d1012e136495f80fd02ba188c96450bf8d423dac7b4869722a2020c28c428381c640ac861927b050648841158223217d430e071902b047208fc85fd259259a09ec2834283a5a23dac7b4828324b242fc95f4283850609ec0fc93c90c7a18fc18c8697268e0074108825706b20f5285fc0e320563dac7b48107047a4b3433a8e7703f6016c041807b06464abc8859145092a00d485dd1d721574e1c047428386420a0a851c67f03f5416617a841706e140f62df858c9d0f0fd497d4c7182ce0472573c04900ea39da283c67503f113d629a9458842b17ec430415b8a8e1132071c18701c6428402284f5255e01dc0ad89372599056e27a92af01c64284283868d0d0e4884968804502b649647b58f69047608c456b927b23d208541c98283850607d2283c4f5255e4b240ad92590a0e121c25c92990cc22b9c359823b04621f1493d91e926ce4b4a573c933263a2b9a283c4f5255e01dc0719197214113d663880e321420114964846b0b1e13d428386bf244113d60ad92591d0e4b3427a8225244113d627a92be95cf232c57344f59d0e121c8c185732216056c92c80ff0e4e1c4427a4e87890e460c2b9846b2216056c92c92bf01fe146434d8507244213d603a846b0a32084c0c6829709e9141e0ad92590442141a638c0e3214201148c192c902b649640388095090e40f4910806b20b24abc2b9869908e6236c470931d1272088493d8191228a086474391e9259a4d9c25e92d318e24a6282cc15b24b212ec11292cca07b01c407190a1008a027c0f1903d255e10f43568ad7005e084c20b82fb03260dc281ec07101c24b4407190a1008a0254243809f23064b240ad8f6b1ed201b42b9869108e6236c470931d12723a1c96684bd1cee1a8494c91e9042619b4021937b0576136406793a907f60a3248cc573092211ca071c0e322162464038815b24b2025402491e9045a141a48cc0e3221601c40ad925912324abc25d92cd0e4e0894070922092334b248c18919090e11ac03685730b1e40f4966868b1d0e4fdc239503d815612f494c92bf0a0213845874e8782b6496411d823124f647a49b392d30f8a46ea48cc15b24b2041495f40e39232460c0c69145022600ec28380910126121c0ad92591ed63da411691e91d0e4b3425d8e77255e038c9104e8782b608ec92c4e778d4219d4738c7a5042607ec53481f89ccf1a040fd494987860a4248cc19302b6496493d822d23d2012404a807504424882478c06506122c8a0add2bf2592056c478922100ea12a424e92cd12de4a620adc8f1244224646fe815b0a3124be34081f882b723c49108dfd25a201d40c6914502b642840228095097212ec94c92c9259a1a1c33088cb263a24cc4a486b282b723c49108dfd031a451448c910b257e03e40ad84b909764a6496492cd125e232a0adc07512aa18540c3815b0b192c6613d81f891e3061c47892cd23062c6495780770976025402491e90326086c93d4b19831a45149648b191232442c03386990aba15cc46f833912a20d042834e238aba15cc40ec81d11bd1e260898099007610d43c4855c9a7710bc1774ccb809207d258ccb19257d2c8e0208433022625944884b19890e246496484a90922127496692af253201dc4a988470e3e290e30a9408933318542c4495d80ee24de25d809492332b9c0388919253225bc966804b012a12e495792c912ba121c0c3918300da15cc2ae88df0672254419d819324f608a491082b3041d24662838a43090e01c47b58f69133247a40248919259a24dc4ae82292142488414a82b30c7a1ab410781f903f64abc17a827904de0f541b3918300da4e6499b92be92330124521848722a212ec33a922125924abc95f81f90d3209ec85084e112322b9e0c69144923322dc48c88cc948701c404a804923d2064c93d8999846a086c9669151244125be02584bd01292576342868d052a48824a4c7d10a0d24de04f804500e224dc04a91e904f6033c0fc80cb08a6180c7354937846a141a48cd3790aba061c8c148f18452141e0c9927a8a0314042e18506916f01049d9488d96462c9c2ca8b1c90bf1bd43934845a67e13342df851485870b0c29fc6a726750386161896e813b10641b8409b8a7e1cf408e408b8006026c24380e1011642ec25d84b9217e430442290b88117038404e809b090e42fc04590c30d22061c855806d0ae6157446f833900ea06340c990a3216e254419d83450f4a1aac863408ba17e10d403a84870d4e1e9419d818d030e428c855806d0ae6254419c88df0aba18a4345808b218212f485c455d80da157242cc73127e61e2c48c88d2908b06340c990a3216e1f4481e40e18136027407080750d42084c25d87150a3113d6034846f133223748ec93d509ea332a050c2770d9602823c7c411086116ae01f84e10b5518e644c88b68c4322e449145ab8a5623cc478931d26f21e3a070c62101c201a4001846b013a026c24384bf009618e407f93432346468458c868b2732237c9bc934512624fa48d2867909f611a42a081870b5615cc8a4470980d2475c14e895c8c7318e48ed80e1013601a404e87090d4e01d4243818d030e1e9488e9155067615cc99e846e8e1318dc070463981c211ac04d84bf0c6e038404e86a700d2026c243868b273223749ea804b087611ac03a818d030e))) (q (ReplayFast.packedGroup 6 0x51d6321843b28ea097c4ea84e503f239baa3ac1f91b8151ce12e8dc091db17f41fc88ec903b15c440e940ea8e30c940fb546f817206a2a36c6e10dda1962a35c441087a162aa33c6170f3205f42c6546587fe1814a1b931f0eb25172461c8af11851b363f786cd0bb5518e0ba817b005d518629a8562a8bf0944165545d8dd61b7c32c545b8ec21dc432c54598c163442a29c6490c7a1deaa28c5e5287d512e266944109f9213e085884f12515116170808d021d510e35b847b097d510633e91210f0e03140dc426d8ba2172c2c6426784da0ea4133456b8c2a15ac28f543f87ce02cc0d4543d8c1a2f52a1cc5ff0eca50de1ff87fea70f18149c35435827e0cd2a17c3db05aa50baa19cfc723c608ac8c942cd8c9e1df2164c2cd07860b22a18c61502ce1632a17c24704d150b637884fca85705042b1488991120b1aa14d22f23064662a13c8051a7d509633f81f8a8471aac108541d8ea60c52a0cc53d0239505e0238094a82b0fcc98f54138b821632a08c07b041d501e56b8518a80304fc19753ff89aa02a29fbc0ab04c54f8633d81f8a7bb19ec0fb48a390f6228a9edc201054525de4bb8312a7af0ec418953b385e60dfc18953a58cfe19ec401539b8db217b43fb538787fe4c7a241c4830a314e063b387fe903f207c31d537d8dde4dbe3718658a6270ff4989534f85ea0cca9a5c5cb0a054cfe33c8786a67b1744281533b828e159299bc8af10ed4c4e2fb91eaa5bf19f423252d38d4e0842968c07b05954b3629c811ca59308748fa52bf90e2240a957c291051619ec0fd5299827e0cca93dc5350b15496623f8658a44308041a651eb8de64c7a8f4c6a30f3d479e39b877aa3c30f2414651df87860a328ebc8ff0a99473620982caa38f0bcc0b0426b860e09aa8d7d1af09d1470e09381aaa3771a8410851af91d621b28cbc8bd12f5460e33f81f6a0c3014c0fa4f8781721b647c390610466421a8acc67503ed453e0fb81f50c7a004c1095145816e037c16b81c326de431e425887892af105c4ab82cea057151c020931308992c0e33a804903f1215625d937c822f01e408b48158ef61dd417a88148233046417f42c380f60b0a0aec7c510a9038e2a58b02806f00dc0ae80e101c64882070c07b01c1038e0ae80e3205608ac11190c7259913e602884f908c9443e01a84a502b53dae02781f8806f038c815803724423dac11592cca2171a048a74f6b82ba3dac863c71f24b13dae01b922101c6088c8154f6980a6443a41fc01303f51ce639c82fe8f1b01343c64831842629a43d2482f80a619fc19681fa8af324142bc435980a2118a0aac68100ae11a201bd10b02aa49640ae86a706b24b3495f93e1105e49ec8c69183006e038c81580fb00ba004c04192af092a08bc8f48675221e07ec047914506020c94418883302264b4c9a688f5025e14ac2a0854b09b211a494c482f81c608e4815435981c608f4815435584ae0f520aac15d0d4e038c8158f6b1ed20ad41098211003a004c38f92cd047e08dc93d91e906b20d5486383d504de1b3c12b40e5811e20c44179379107e4e6423780e50c6a05528abc64f0c7e1dea8aac32503f5453e02b8786a28f0b44393512180aa4f6a88fc4ed11d62452861c673218512ce28584b2a23b23d4419403781c640ac0188037006a47a48a2910f8cea443619181faa17f19b49bd50ab891e4e62850c66d269d34ee0a38332960f133c368494b85ea0dc2448c7d907491a5e34f84b727b1057696880e3205605740188697259a34ec44890a100a2013c026929923d2451410e822f0cda488492c91512216017495f80fd011e20c498e815b2591224634b92cd0062038c815889124b2088c11c822f0202488493d91e9231a015c8c1929900be023c41988f5257e038c815810109c214aa448c697259a00c400980e320562244910821d23d2015c0299299228a224491080e32056252c08192be9297038c8158061011e20c498e92bf09c222dc964489181c640ac8a8935d22160a5c02e809901ea023c583882e8d2f00c400980e3205608dc8f4805700a6013c94c91452142129c34b90ab255d1a5e33080e32056129c11b91e9047a496411f927b045648847b58f69217e1ab4885869700ba03d413c8321011e07dc418867f263a2244969415da5a20574850894b1a774b24071902b09564afa4a5c0e3205600cc7b58f6921564abc69d910b00ba03d40478831105e20ec41f894b259a08ac11f823d046e488493d925923d2020c3568697218f09e419081f49297038c81580f50132017486391e9043a4884041894b26b9431e071902b006619d40fc825901761364861929909c24afa861c4b708c934ee071902b006642fc9668d3b24b24afc8a8810324420874030822723d2023c93d8675106220d40fd931d268a0c8c192914525a6430c3d592c90c464e02861d44725324fcc96450bf80fa038c815822b047a488492c82b321771ab410950ab81c640ac14192be9a77038c8158f6b1ed2088c117922123d201ec73b42838d22018c019810304ff42ac9cc415da5a2038c8158f6b1ed20a0c8f48237043a08bc1198037259a488492c927b22a21a84885815d04fe1a5c04192af217634ec07e92bea177038c8158495257d34ee02e90ba82bb038c815828323d20874910822f24b208dc966823324f6038c81591512216) (q (ReplayFast.packedGroup 6 0x78c745806f0d320784731819f033a4de42ae940f08e6391c76b856d02fe0d8410d8eb497f7078473181e3043a3a2a580c19f034251a24eac39b086120f641e8eb91b9a3b049bb84e11d823b142e785c70c4e188c6a849438c8e1bfa41ec057009601547318d8d1c4e173c2ea8233043a3ad4745800b231a1a843d28ed71c8e0cec02f8ec50b1a15d44a8833911be475475e8825896e254a34bc3cf077a0a444ea86971d9637344128eb90096363402a8e271d8a015c73182610336173c2ea82370466087441e8ec71d6a3a2c005918d0d423b5c2c68e470f4a15d45a48c35024e0e4c603483d8096363402b8e6300aa171c2ea84570aca08dc119821d1d8e3ad474586a127b1209634b8dcd1d9627542ec819b0b8e175422184e50a0a20941308e6300a6389c76285630a8e2e040598b0c904b171c2ec84430a0a1a5c6e68ecb09ca27541de83cf052220940298e270886171c2ea89431d8920962e385d90886141434b8dcd1d9613944ea83bd079e0a444128059031e363473182331d69209673180471c4e209418481931d6920961de83cb1df91a5e4ea83bd079e0a442ec85c70d2e37b441e85051e1a20946d4804928e63ce455cc10509c22ad24b0c0d712cd209634b83bd079e0a444ea80190036209411e8f54904b08bc74186750bb20f3c1e2822304723aa477786a10426209432c86d101c2258241ec057009651d4741469793aa0ef41e782910bb2171c34b883d1572097c580804b0a0a3a1412f84e5156a0b6c38a8bfa9dfb30140c9832e9d0b3bf4a3f810515692c061de83cf0522275441e8b01157102ee04c80f701752c066d0825f077a0f3c14885d90b9e171c2818d9d09c6189c3118c2c957317642e38d7700960124023850528e651fc6dd8dd70b8e17546f189438ac6151c614483d907a1a5c4a1823d1bd21a6c6f489d50032006c1de83cf05220f14111822f0472371c6e08ab9042619d432789609287088c0708dc6927708bc73f483d8e5a08bc41e491f923e3c6c2558f1e923f125424c8f30907b20f4043947d04be27541de83cf052217640cf85c70baa06849aa80530cea141411c891f28e215a41118e951c4a3ac4272854b1851247e1118e90907b08e434b869b0202097c4ea83bd079e0a44109891f0e1e20f248fc3bd079e0a442ec85c70a06000c2718ab4907b038434d801b033e0ef41e581a126aa014c33a9159272620947028edb066613943ae883d090e1b0a412c3cb0baa002c49d469793aa006400d83bd079e0a442ec85cf078a171c1e585d5123e2c041638825045e08f411c8ab90d2e3a147ac89431de52ae61e585d51b8237a46e989438cea1a8400589428d2f171c2ec89d50b9e175448f83cf078a2c041638825045e08f411c86970a0a0ef4148810128fe097c55a49438cb224eea3887408d2f006400d83cb0baa015c6e08e7f1cd21a84339800b0cb21d049ec8697090e39cc1418002904b0f3c1e28b01058e171c2e785d90baa247c4ea801900360f2c412893b08863ab4118822d1b4a36443508673001619643a086970a2924ee4128d7704be0ef41e782910bb2171c2828d9509ca523455a482593aa0124a3985c70bb2012c28283bd079e0a441e28b01058e52240cd85cf0baa20947568dd7046208b47848edb12d2463478b8e4b1e0616342ba8b49185602d455c4825879e0f1458089d5009251cc2e385d90096141402382c7052e00c41de8291104a37042728ab5020a000a412c22d28fe199c363819b168a1b7449d8941128625149a488250e0e113c0f686850d1e049c3d28e2906be3902a44cdad291208b40c98ef2a91b35dca45c1051b3952266d680491d093ab6756805700963612756cd95009239ba580cb011d5a52246c2947d047a084c3508e7ea9133ab4580947d045e08c410986a11b49521602f89509d5b2c047568dc1046208646f4935d1b8d3ab62e385d913aa012c28283bd079e0a445808ead28e6012ca428e6f09ca2fec14d94891cbd52160258231043252142728f0926ba3a52a42cbfb05b62ad2756ce85046208647564b0193aa01245808dad044608f4756cead26ba3d62580c5c70bb206840cf93550a0a27540248031077a0f3c1488b011aee088c6e382130d4208f46f44b0184be5214272866716022fec4a0829b26924deca448d8909423a72a44c213290f1a8439354859b2a088c74a82130d4208f47845477895e3c0aa3ac22f1b5151cea3a94731bd951d612d825f1d0527561de83cf052217642e394751d963734a3b85031cc609844ea84e31d81520e10e8d8ca8ef0ef41e78291290151d61de83cf052251dca3a85d90b8e52142819482a903067c0d09480a90b371c10c82251b82141c6f45483833e068412f89d528fe138c9aa8e9d0432000aa40c1f903c2190c01749d5833e06844e989d5005d51fea3f84e309be375aa3fcddf09ca3bf2a3ed47d043208bc6c4547d9cbe088c6c2547ba8f608c41128e5ea8f739fc10c8ea4a8ef0ef41e7829128ea067c0d08ea928ee00bc0f0947aa8ef0ef41e7829128ea3aa4a3b947b84323a0aa3bc64303f151d62ec819f0b8e06840f1802f0876190c28294751bda51dc0fc8e82a8ef10ec786825b13aa138479c54758b8e176421d850528ee51d2a3cc2311bd151de2e385d90876141412e89d528ee375c26f8ddea8ef10ec27284e31df9) (ReplayFast.packedGroup 6 0x25846bd807b1b1227b46c649619b1a00f44b08d99010636244b289ed844a36924b2cd8d007a25846cc808301020f1406b83cf058a362414c8ddb03be360c6bb809900b6004c1de8dc70cde315c14581fb0602171c2ea8f69064a36846bf85651b621524089803b13da25940974dc79b1a00f44b08d9901060f3c00983bd0522315e283947c92c311ac4b04b0f961e315c6e380f701f635da6e3cc57161e00f474e8d771b6e01ec1118dc688eb1a6423a4e9d961e040462b948a9bb736241108d9098af2c3c01e807500e2064c62b80f71c0a08846ff4c579ba608846e34b0f807a0f3c2e783c50baa37345878e0301ea3634039807500ee391c1628ebd1d8a162c2b9819317933a2c72383c50796067475a836d06822f2406f8c56961f01c46c681031d81290621e85cf0b8e17540c681870326158c714858b1c923b6c76f8ee70a8e22de2b98a64815f064c218403d961e4f8c74e80af161e078c01e819f034222dc79a8a41087a00bc0248ab98462000a45bc0af161e078c2ec819f0b9e068445b80491bb522de01e80af161e3a7445b85d90b8e078c6df84ff079e0ef41458f5915723c241188e6e9bb700bc650c43d0a2922de12c8ca1116e3d02650c049290122de0f18dbf194222dc24f8de904b639fa45bc1e31b7e32840cf81a1116e376c21e802f00623d64082825b09c239fc4b693749eb351e46e04e9d8bb202bc58786970b9e19bc35087a51d3a14527a0cddf04b6000a650cca11bad3a761e283cb10aa12ec3618e4f873605c43cc8370961f0f3c1e281a1033a2c3c72782c701e5393e58781a1033a28f26edc5d90b9e171c2ea8ddb04b639d26dfc19f034210ec025802e961f00f458786970bb2173ca3d871b0a3536b638a82c69943096c7374b0f815e17640cf85cf03420784024802f087a145c05781a1033e0784024802f087a17642e7819d161d301e0f08049005d2de61e783c5034206740798513058d2c3e07987150a2928f638a80f2916f11ac52046638e363db44b18f6e815f00f434b8663116e02bc091c5d90b9e1c6c28a40af8bb2067c0cd85c7034237a46d28f351e4600cc6038495086a018c5878ca104b639fc0f0935509fe130c7848b79146e28f4057802f00a638d4a24931d102e048c2244ca19bd2369479a8f23180e2c3c0318495006617640cf819b0b8e06841178e7f03c24d5427f84c31e122de46128a3d005e014c0f78e351942049c047938908912c3e0cf81a109c23d6478448b78cc600f40cf81a1161e36947ac803d0cc62c3c79a8da5180e37a40d0819f087a22dc0f1802f00623c2425084e11b5a447472a4dad801e42826cac7590e812c3e0d0819f087a22dc0f1802f006200f42ec85cf0b8e17546d684ff1d3a003c005858d12a62c3c6038dbf1e62393c6ca8f409b7f173c2ea858d1b7e3c0c78b8d951c9536fe2e785d50b1a36fc6f184e1162d36fe2438dbf1bea3974270911d80be14ac88e808e9b7f2c5c2708dbf1b2b15d45924b0f8b9e17542c685d90b8e13fc6bb8d9d1b2a360ca468da11b6a13842ba8b0ea3ab08e46e94e9d8b9e06741de819b078a171c313843103b536b634b866f0342067c45b803d079e0ef49aa84b7051625546d68f1f0b9e1754007833f0b1936b60d0819f087a078c01784431aee3674756810504b62b0245bc8b71b1236746bb91d50d2e00f42ec83cf033e0f142e385d503420884a3e8d9126aa3da427f8d951afe158c6d084e10a8e1c6c1638dad053631da45bd1d5007a067c0d08c07044608e4a3e8dc71d3a3a449aa80331ed24fcc74a8e251d42138445b88d7031220e4722805f011d4fce74e84a11d294dde3ac87fea3ab198c01e8da504463a92850c2391dd53d669aa893a9c63038ca0d8e309e3f08bc11c8e688cc7198c78f8d9d0952368278fc4af095a3cc278dc4a728ed198e01e823d0cc53bf632786fe980f041c0808dde8cc7198c6d04a418bb2173c28a4709813203dc3844663807a067c0d08663148236549aa8bfb84623612520c23d0079198e01e87cb047a08ec3308d771b2200fc11882251b0a362433188cb27e635fc4178db08cc7002c6da8689110d00f601e8ec70cc63ad4520823f1b19290601e8ec70cc63ad45fd81e114812fee01e8ec71d8a198c75a8c0717f61f440cf81a1005e10ec21e8eb91d7a19840c681871c4e391c2b9902a97f70124520c2351cc5198e77e803d1d8e3b143318c070312391c0cf81a103262fec017843b087a3af4262857314812fee5fd8ec69dfb00f476386630312067c2e781a128d600bc5fdc1e103c6398c10f8e8a8cc73b1401e8ec70b9e17545fd8e8b00163b5c77e8e470b1a198c243849712aa3af2331c5750f72198c0c98d8c8cc7198c0cf81a1046e398c9aa80531d72389c887931127f13bf60cf85cf0baa0674742c35d02fe003c2c44c0789523b025fdc21f0456398c0248d8c960308dc73146638cc2198c75c80571cc529ce031806100be3af4745800f1c8d20f62bb8a72807b37342ec819f0b8e068441e803d005e10ec75c8ec109fe13847628ec10b9e171c313862314a500f601e8ec484e31d943ff403d907a2fec6c6803d126e3af201ec03d09223b0201ecbfb1b1a37340f08e63007a078c745883d0d2e19bc60388cd04363ad41388eb921423b02138cb010b8e175413884bd0fb21e1c0c88564980f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1451c808312cd22de0cf85cf0baa067403f88651d09198e15a88b70abb198c2ae8a028cc736443318da4916f0ad46f686bf002625d445b46bf8d7e36946c482291b21256e5098d851b12086c6c848b78b9e176451c851a8e0b22dc3828da49103256c67a46bf8d7e2202509ca130466089c72f4a139d2208747344a039dd608dc734455d847e157245bc8b71d4a087473f48b7845608dc72f48819dd608ac74847059b12087c6c246bf847e089c7524663846a08fc6c2455d9b4a08cc73f455b8cf60a1c0fc42b5830e06342ad855d03261c1433184bd09761afc03a82b50336068401e8e39274d1e2671385471d711afe2e785d50b16064c1e283cb06da280c35f82210682086c44088b70ae602443c448b78bb2173c2e385d51d7a3a0c73a48819d8a3a0c73d4789833e06845098a15005d1afe2ea85c70ac6067c0d08e251d423a643c48e948cc7064c2ae87050bb2173c1e283cb0baa1afc04a836d00e201dc2c58a0311023a8474c857314c637fc33783cf077a0f141e582c51d1608b472f81fb03f20ccc1438743161e2bac5658345053a198a440ca030b9e17542c5819307960f141b683cf04420d0453282c5116e2204701857317922baa532c5d90b9e298e38f851e94073914110821b1c8e3a0c72148b79d8a088475048819d32088475e470591021afc3828e9091033b9c7148e49033e173c2e385d5034212f425d85631db6162c76f87898a8e15cc5328a63012200ba382ce4900d6077c7738e290b9e175404a807100ee38142c58edf0ae61a64382870b1dc6374c24887888e0b3b9c71485c70baa158c76d8547091634a22aec013008a1c8401e455b832622dc024855b0aba3bac73f821b1d4915762ae82350452397a2aece69043e3a422adc0450092012c018855b110239247148ee70026011401e8dfd1de61a1c0258edb00621c1425188cd26f215747548ede9103004c022803d0092021c11a8e431c423ab43308e7b0fa2128c81585731d5239ca2adc3bd07960cbc72a8e351dd639fc6f4811306123c243368e350336171c2ea85631e8a23642a3855b15b62d8c44080b303d922de0c9819f077a171c1e585d5034222dc71a8eeb1cde3a0c1978e7f04360c2475281e300ea36fc0178f090ac63d142a38a029cdf064c7758e6f1d8e088475248b7832622dc7378ecb1d1608a475a4ecb847608947484e6f833e06840f180751b7e00bc21e8a41897e025245bc193033e068474188b7046a087c74881e300ea36fc520802e916f17640cf85cf0b8e17540d08e431c4239a41148e5f03c601d46df802f0ac639bc21e946b1cf6151c45b8e749d5337f42ec85cf21760acc28d4e83809237b271cc6f5019537b613e93e081cb039479c481d8f7a207256cc67f22a92abe55780b915b1260e1e783bd0336068406680d1009e0a3215ac5d90b9e4544a06851e81cb17642e789830a2e03946f68e3900a20ad46d4c0770972025215ac2b51b5139660cf81a103c6020c0174da99306259a15acda913060ad474185d90b9e08bc10e8ecb1d52020c70b4e398b8e176427e8983056a3a0c0728ded079e0ef42e78697274e0a3400980451b5208747548e1792ea146a4c1ce391c2e3b2c15a8e831cb201c46d4807b130539662ec85cf0342067407982b90a2938e60728ded1c2e3b2c34b81a1033a01f417480f29c2f0ad40728ded079e0ef41688937851a1a5e2ec819b0b8e068406880cb00a213f215ac0e51bda17640cf85c70342013c34b89370bb2173c28b80e51bda013c0cd81a1056a3b2c13d80ca856b01c46d482b504463aa2603c0d70a2d24de03b8da9056a3aa40728ded180e09ec1118eca856b17642e7893700f60ad2603c04f0bb2066c2e381a101a624bc27e493781ca37b40d0804f0b8e17640cf8697a6aa13f49d340e58156039470b89371d5201ec51c8696926f24dc6d4822704463bbc765842f13d928e6159807b12ea3db24c1c21d1d5124de0728e170bb2171c05585030b9e01c47b7869705720acc7548515087a3c9c78684e114723a0c10f8f551e96127449b8f4b1e4e3c342e385d5008e38e460385631305301e25d821f1ea928e60cf81a1180d039651c85d90b8e02ac28180e51b52173c06b85171e4e3c3427080f9090e12ec7aa896d263528e62ec85c70156140c0728da90b9e035c28b8f271e1a138403b8697087a146c72c8ea9033e068451c802f00923a0c10f93e2947328e438f849f1ea93c9e03b804b1b7e12e432284649cb303946d480d70bb202ac2e780750d2e37f428d40e581ae176405585cf223a039401e82b58106145a072c0d70bb2173c28d911d006603e404c935f056a01744ba8ddb00fe3c9c72c843501c94f8e38f8f54a71345540fd83230ac94d7e2558f4aa23b3aa406b85d90b9e4474111935f1d954c26243808ea23b3aa41158f549edf06840ce807101e53db62ec85cf1bb614527acc6b326124c6a7a0c21f00053a765958e0d95fe202c5974ddf9d8e126c75e4ddb810642ea55ec8c108492a7e55e8a9e9b8f371c6ed80f501f236726edcd7701fa377a6e3cd7b1b6e040c7064d998336315e0ce81da93db066c2e785c7033a189c0ed496592ca3a2c11e8ea492cb088c1158ec692c308e47484123807a004c1e783bd12c235ec03d896502460a4462b8d8c8247259401e89611af601f40914965807a) (q (ReplayFast.packedGroup 6 0x10946c88c47048e09a450980ab174204fc1fb81b89b232a0c53f86e30cb21e5c6c84dcd8d820e843f2875d0ed61f8c3608db50e4536fe0e68bf29b6b2a0c53f8db18d461c3432c4d89833a515c44149718d820e8417287e50eda357c2f4875d0ed61d0c3f183df150629fc6bb87230da61fdc4b8897912f625f4971889925c220b42128d891ace1e646c8c38119cd36263698d89188e284c5d0813f07ee06e405581cd04ce2fcc0f4860f065e070417a815919cd362653f8a831aee0ba43954d858c2a146a6c1c24b051935fe23b858e9aef1c3c38986589aaf103c8a245ab891216aa698c6131275247e209891e86b7128c1ad4a158cfa2852471c60b11c534b634393e89a5314f4a184cf58a6a50aa48cc3f725310a0e24a82828fd301b448c47338fd21cca539c3e714e52fee309911690b30fe442c485787d6215a5e4c5f510c12de602190be96c719fca384b01894a506a071c04101c52bae1f4939a95b719d40fd4a038c32280a2afc67d0abd24be02b892e95971814a1b4847897a211a4aac08312a929ee02b91d294eb4f5c1314a738bde51ba532c5ef0b0651ba531d0bd0e160a2a0a5c14b037129863c9879728d928e61ed82e30849285623086032881284e2f5943e907717bc41d4a03883603c40e549ed8eda15924b3cde71bc6176a47cc17d11f125969b581c092c3070c4acd0c7021924ee28d85c30c4d247e17592f70861238e2ca92ec916f1db499d488382d610641b648598ece1ff242bc5f1035120ce419851a908701542ac933e8dfb1bf44004841828206e241dc0b5035120ce9d8807d0a2913de20282d5048e10941da833d05450d4e27984f70bb50d461a983ad06a1157e02a855e90231aac3d2478990aa185425d86730b22211c2fd85351a591c162fd84cd09e91b163628705047a08ac8644705a1c6088c86946c59f223e4c1128f9e8cc73e4410c8f8e8ab742d4864821d1f25016e0cf81a100b50d8623c8d3884ff061c2c6415b80e2145a091c6f50199039e03e8b788177008c9ce405b83c2013c017403381ca056c02d80bb12ca039c238803d0106016c05d80e708e200f44b2807b0065039e0738b011d8d039e11e893a806702ec2ec85cf0066147a05dc05b056a048c6c68da508e22fea019c6c900b60f2c2ea89650d4e09fc4108361047a08bc7918e131caa39fc21a806301f619ec238803d1bd2008c009803301324e4c0fd81f906460c9412c8e350e82044c4a3829701ce21049ea883b102e237441980bb0c6a42ac04784d91e12121c85e436180b609fc6ef8ebd1d8e29cc11b868b1cc64e6423888e3161e373441c8033011d09fe13f823f047a3ad213fd0a11d8d016e38d836108e20ad4091855b00b63b3c11c8ef280b70ad41b084710246156c01e8663010609fc48f805a84ff3af411c8ede80b71a4415a836108e2048c2ad86c5006600f402d8b0f04fd1b168ea8dcc8ab7156c362866f06c211c401e801303f6173c2ea87d7067e27b41c887a308fa162a2adc55b0d8b0d84238871b007a02042ec85cf00f2147a2adc361056a11c4091855b0d42198c337803d002607ec1ce89ec8ab70d84238803d0026141c33781fb004607841e585d50ab60c943a0936e8cc7198c4b08e8a8cc7088c1138eb48ab70f2c2ea836108e200f400985070cde008c15a81e10dc619643a0882f032911c6027855a86c30ad41b086631b1a36141168d91231a1c1438d86c51b6a360c2e785d50b1a11c46d04705856a08b46c88d830b9e171c2ea87d70b1a36846da85751b3a189c3118d668cc70ad41b085cf0baa198c7318f1f231a390c38287d70b1a39ec74485751cf6173c2e386c10006189c2558d308e0b463472185cf0baa1c6c3628e890b1a11c473d4663846608bc75a871b0cc61b161e783c5128e4b4400546638b9e1c6c767918d1c8e077435081e30cde0f2c2ea8ed70e0a198c3478ebd0b263b4c3a084350aee1cc433587ad279a29ec36286588e0b173c3318ed7231a391c2e385d5087a020c72c803d1d8a1634028804d1d821e242ba86230c4e15846ab46639dae463472385cf0baa1f64762858d08e10d86a3e8e8b2906398a0adc0e50e42056a0aec0571bd9056e07282b5033e0674331870503d219ec6f6827d00a651c4009803100ae07dc180815d10223ab46d28da11afe36c433084a302b6151c3e288d326464d144ac891119ea360c3988db506c2220c0bf48119086204442b81891ca9215e11581891c89210e7a2822b1d4120464088e351eba3c243348858902308ac78d8e251d62215c74a415d81ca1c1433d827d03ee0c0433194711bda015c02985670062004c02781e9056a173c2ea88b71472002c2c68811108605747098e111bf2386c7048f1b10af215ca0d48439caa392c70f8e531cba396c3dc8661221e151c39893fa82bb01740ae8f451e06378c7a78f1b01ea210c718415d82ba15d47b08f171c82198442cd10f10af4c94488415d94ea215c720815d1be9215e02e8567033a215c71a8e3d1c5a36ec78d86890f72506c2a288590866026446b8be502a6208a42bc15d1bd237c46eb8f1b0f72506c398888082bb017407a809916463c247898f1b02ba215c04748118b9e17542c680311d5a36846bf8d771b0635ec6da84331222151c089809900ca15d44288a6110211c1615a85d90b9e1c1451c8e17056a) (ReplayFast.packedGroup 6 0x39d41e083c905ee161428c8ad7059d04b6098800502592af61218eeb111e0b941ef882b19ce2134202838115793bce30c87151de514162e085d10a093bce0789408911f1fc4180834d0486223c4038f0305ca3bca781c13f03360fd417a841714d224641978a7f150635c43f687ef0cfe37b2779c3f5027e231c1748d391aa2339c2918381244d223e1728243100e3bcc1fa82f514fe2a0c6b8833d111e076a779c3df1742339c1c08ef3080a160a779c2e910ae20ec0558d510dea3a1a777c16d14053bae73d81da9da7139492d49598b7e4d2a121c3df04860bd44ac8e39100e32246238d71080e091c7758867112620ac6c883f7027e3b4c6a84eeb99124b8c44e8eeb17e61064441816b03fe0a8c06b918a92b3090c17a87f106020fd4777813f1232231c197867f03c20b94403834d1506322469c8d511ae2101c0468523111e2fcc06f89591dd53bbe64483f504860bd41ef87f10602101c403834d14fe2a0c5d08d71067a223c5f98eeb10ea213449588571076047c0558d51065e0ccc37a81ef0eda1e1c2804eeb81be3ab40de8d6702a21e64754c3731bb62bd2447c19d083205ac1b88de309ef1fbc12783d4867b0fd40f8876b0661090e1ef87f10fce0c0471382431c72201c1a68c8919ce311c6b88247067a0fdc09f81cd17e6037c1a388931b22354430181b9015650bc13186d303d250d43b6944a868f0664971889d068e058219ecc47048e0f7c3f3882b1742219c42692e1032e3aa444e88c1076a13dc36c842501ae037c6a8833d17e6133415286190e02146a415cc471be22e82121ce2707be1fc418083f5069a32246738d3905ba090c5d0813f118e354429181cd17e6037c1c0808d084a20ac08642439912339c71383df0486223c74cc0df17e5223e64482dd19ce389c1ef83810402090c21280d71182213430c8857107603e46a8877f223247fa121c2dd070208040468425117e2304462889d109a223c155883b04861c046a886b11d3104a60b481289dcf11dc2634ee380e2025227bc3df0fce219c42692e1113a230427b48c78192231a76fcb3b01be2d5a75cc0ab1d713b5e3b586bb0fc93b4e197860303d24fdc0dc4829905221e2767cbb31be22cea765cbfd1be22d5a0b1c163259939a60768e689d8f0e042124e959156227410083811d293b1629a93ce9d7b103c0e14eb987ee04fc463458581de161275ac19f05ee4ba2758d0db282247b2756c0df081e25ea754c0b31be23a96a178ea1913221b274cc6f50e453a5691083b105453a460f793a89d171cc43d788809d1301fc1094e858eea0cca484c9090db939fe09c8149005d39ee0b58a029ceb0fdc48c813f03720cbc06294249ce711442804e6f8da219625ddc40708122eea734c0e9005d397e12283d49cbb08041c091ec9cb70f241dd83cf0561396617c8740910322040714e5586620ccc02981f89ca7134c3684e4b8302072a1a3c2a3068e06f2724d2e30385231e30181b8905720ac4634e4785de1ca2722c5d10a29390e1638e2d05951a5e2e385d90d2e140a720c05109910ac697e82b107a938f62048405179538e616e82e317f938d602785069c4f101c7134e3180f6002a716c07b0f4938a6360872a9c4f101462c4e25887610f425f4e21971e20ec6a14bef990a037c5f743379bd20cda650c43f194136d61fa8db49c3f4b942124e17a42e3d0495e4e1380a211a239dc73b0cb1380e03a820e9bbf114427e4dcd814a095a6dfc4510acd36d6146831986320f526c8c6d91bbd36261278b0692f7183c0e149718812070a210c3fb01920a421a6ccbd084235cc68b88071ae21b041d0834d0fca35cc2e285c71b12311c17186d307be25c44bc897b12fa2264970882d1be22e8430183f71aa202dc1348267075e07a451c83811c06339a6c4c6c11c261f9437786d30d820f7c3ae897112fa20b417284251b221f8a1a6cd731a2e201c6b883a10d820d343f286c10ed61d746e682ef0e590d366b98d17100e35c41d086c10fca35cc68b83df084217142e38e1305ca201c6b883a1069a2e846da842507ea1b045418a7f0ed60e0467382f50fc6378c1278d8903b536d636085dd0b8629fc460884d035220ec0558d5126561c8c9de87e4869b35c436086031aa20d3462386d9016e1f9436083df0ed61d744b88dcd12f2322444c942e869b0b946b885c70b8a170c1ef8e131c2e109445f889d11561b043f287e30ed61d743c08dcd191236d46738201069a0ec415180df1b7d36d65418a7f1bc636d470dc24f0da1385e36085c3150629fc3f287e30ed60e046738de3049e1c343684e13880e10146448a6919cd384638a851a884335cc68b84211c13201c6b84b19809e2c62702c1590c1e0702701c2f5280137fe0a385669bf320ec6a84df5815621826f8c5f1287d37b632c8de304160dba6f4c3c905251d1e3a3944c884310846b94de783d2099a6f1c7930f2e19626efc0b704d136c66d887229baf1c343888658813b0bd404e4dcd950629fc6bb872292e31d0c3b687f70bd2357a210c6c11a2e0f7c5418a7f12e20ebc2038421080a322467383950fca1f8c3a1876d0ed61d743cb8d5f1aee19642f487230dc61b843698c471aa21fdc05b93c692e31b0468b83df07421f943f187430eda1dac3ae8d5f0bd20b944b88c891b9a1b4c3fb897912f625f444c92e1105a))) (q (ReplayFast.packedGroup 6 0x50063c189658a66183c4b253f7a7ee076a9ead3b100264ea2964d3d523464b247f453fb81ae042a9ead3d5045608dc8c253f9927e24d2008c01121894fde0c09398a7e70f2418e828ca7c703d47ef53e185ca0b6c63253d7882610c28efd1df08614f567dd821f1f9900461ce83f50022104c17384308023074400840db87ea1dc437c87fc80230bb400883f50862104467340118676036c008821125a61a849e6c6f30e49036e00881d507ea1bcc400843107820f0c146829103de4ea4644833b0402036a9e3c0bd015120462c7807510210d361f5883a80230044815834d0826345a9d3c239047a088c901536f84423f42008d02b0022345a871c4db0a9924ae1f5892a9b631b043f24bef88f214625eccdb10fc529f635a87e280230d34213834d082200449b7821125a61a8439549bf85b6438a008c34d0822004467341538dea1ca2008c34d082a4dbc0a9801108220f0406d8c8882af14ec3c8875d1cb103769be8e530cb1036e16d90c917de47b406f80db01ba26fc0ab939d011a08fc9d38bd882af0cf48f683f50602061c0c6915b065e0ccc89191f3068a07bc3b68b2323f647bc3e984690dea1cb20a9c201191100461a6841526de10446b9902b01ae32245f98a8114fa080416d8eb1070a35c4407891b03aa2e84008939d011a08fc9d38d388023021c0c391d322b602b4058815702a600429dec4cd221d4e9e36091f4a6df10a41a6c34d21894dae1fa813f118d0d361ce834ca5cb17542e7858a869b0d34173936a9a170bd41b6434da0564dbc1a6839d1a150d3681593a718ca4dbc9728301069a33c4046819307264e7466353a7873a4dba9cec2db04023f329cdc97d0fed3fae7f787f31fd5048e091828aa6df40ac9b78d16a73339a48c5536fa5ca4dae1fa84309f273e4c818810321bd4d7e9a38d930476369a9a5c5bf0b86147a9a3cd8f1d6e08fc764533b8f0648c299ccf931ef203e47f250e39f263ac411f90e2a6573f3486480f520c94c968648f93044e436a97bd37327620a42857d0db215e0d048644bef81be2fbc5e58201070a47b2887c4772163185428a4d0b872631944a3820f2822331c03f83a11a263d846858783221e2f4c06f815921614bb6046834d19e1391630a8e44a5d30d3434e93d89eab02347aa52e585da4312968c6ab00f6084a94cc11f065d47560388095002a03ca8e9c85725b6042218dc31b07a945564558866a28b3e8c3f98fa0a23b061c1b850c5a056345a0b4c6191cd2072c28d81692189443e107941100fe462a863c045051542fe03c9372a177035c38a82caa15701d42b750a180ea1e9229fc0750a7d40ae20f81309edf0ba41258f4b88363d2a7b6c79902fa0dc27aed2d31eb90326064860310c13d567aa8fd69ed747642c54f61a8464464107807f0b1d3d7688c94110a313d567e984a91fa938f617a833d14d21fb471e4f4f8212089c1514f4b8e2a4ce2793c7210fc93c6e1fc8f089c7b0bd453484170fde37b21d4c3a9084937e630a89549bd31db40a383349bcf1a8c3d44b4b87ea37a4197413182623c6c3b38e3d1596311c17183db07f21d9c1d08ba101662d2c67382f506660cc461b81e910da226413386d30ff92d2e1d08767188e2e846f388c105c610141c08b4a9bcf02cc17183db07f2213444a8df9186e379a71ec13106c23c6a62bc6c1098d16e63b38aca86c31bcc42c413186c20bd462b8393027e0fdc19781311ae618140dc8471270d0d8662b813106c216e2241c47909810e0e38c802f0b0a120a1b0c13f07ee35cc3028acb1e124e1c0dc81cd0ec21dc437980ab1c7a29fc5418ce71ae22fcc6238d511aee51741c182e3147222fc46292e310963c9c06b85191e720d827a0c2531ca53ce629194449e4f06f40e1810b02a2056430485231ace34e423b8f270ba2162a793c1bd038605643048d6708ee1452722ce450b1516e67138c57026207347938e3919ce35c46448c4717e60e0c2dc4f279ae63c5e37993869e1b11dc26045b987b6091c51c88bf068f4b8c06f83470b72070a61bc11f028e069c0d285eb016630da2c1c583107537e630085fd1e19379e40183350da6379a62bc1311e3e37e417a83931e2e315c6b98d711742311c1fc8f0901660b8c06881db033a220c9a3838d20dd3c8e04681089e3f1fac6b94f1785ca3c5c78d83f91e1235c45d08c89188e35441ee8407071a299278bcdf905ea0fd478d87eb0de61ff43b087711e2d3c6e0988d7298af315c5344f1783b606740b5888308320f541b886ab049e02ec1094df999ce04c42028df91ae60fe47848d711742311c6a8838307ba0b8c5324df9880a0fd46b88ba11bf20e0c1ee884d11823c4e17284249697109451c83dd16953c361ee8e211076284c6164f098de22002781c3dd107537e66b98ba10de620041ee8df89ceb06245014df58dea17ec6fa413182620e847044bd998e6037c5ec4abd82fe0652447c4770a31090e0b7847d0b1d04c655e813f07ee223c3f88301069a04c417a8919065e1d0c33f8d39188e090c7b581b88487180c73a8d5111d625e457541318486223c55e87f106020d340e68e3d0e2a34e462382e319ce2a0c53f813f07ee0f7c1c0808d084a230446288e9109639d40dc80ab021e148c0988d509ceb180c2ff8d511abe1b6405b82cf8a4611142754131827e0fdc30181b9018a) (q (ReplayFast.packedGroup 6 0x21c44be85f107d2289c51480a50e861dac3ae87f70da635dc3944ded85ea1dac3ae8dec82f31fbca0f417382f205cc01750ada14a004409882e118394296052902b87da4f5a7c9c2c928be08240174f8785960b1435387a49edb0fe49c04f239c1235ca767d3391f2603d407e90729d971d1440940a5814a0e748624e9983fe0db2737c67b0661397e28d851909a64962529c4191ed9293e5278a53005d05363b685ff029938e6197867f0665029605290c49c13382468b4e2191d223f427485bb0a9921ee266851b0e1a42ba327ce390c9e3192052c1d5014905360a692e6876b21ec1da4dcd866219ec72a4c37816e1b64133480f8d821c8a052c0a51741193e16e82d718390d1e72f8c36814b0d1c1fc80a511da1ff478486d31912193c1f380b305ae091c407881f9d4209a21a3cba120560d1a102c6d30429080e1028203103d30de1f38331066607a408f8c369a47091c1314c37871e0692415c86109fa01449dd4347832e029400883471a2a319460e87e707d237c405982d7048e219c436889904c607a419a8143026a20ac19883b7144e28a49fb482b85e20bd40b0840b198d0d1e1f68c8903a20294008831f0c9e0f9c16b824710560bd41a3482b81660f9c0088331066607a41c78c36868f35cc1a3882a814b02948624bdfa762004c9dd4bd989be2de255ec5fb09f927061f48aeb278a36424dfcddb0a311afe30c9408814b0744052864f19121dc43b087730ece0fb40088f090d7e2e84784831f048e0b5c3f583e70166203c433886d113a212c44c826904c61b4c98f85bf0b86171c97e8abd138226fc06b8dd70a352af606f89bf8546087408446bf81a20b5c20889bf173a2db45c280b70d7d26fe208831f048e0b5c1f3880f068f219c5f9834719cd203e1f38a131c411afe1c2842920dd15f63c185330b3205642be464f8022311a1c7cea104c50d560c0832e863b08d48fa427390e24e6a052c1d1063a0fb405282f508220cbc139818105ea342c968837084e70e3c052841119123a6418e83ed05ea0cbc17a8011283606340c08d0b06e2078c6ed86ab04e50c7e2078bf284e73b2c7c985190e1a1c7c48e84c7101d02961c7831d0022506c1f689bf1d9e50446448ce70816080435f831f028e06344ad90a5014a0d54139864f0e3e246c263808d1a71193e1aa8d370a2a1dd42e6864f1b9a0f52139cecb01ae315c1399121101f203c73743558bae029c2698354901f1c742808f22814b01f407980a507aa372474f81031b1509ce06b8c57224239bc28a88450b9a18241ea824504e6203c0e188a30545203e5d98b3b1f0e2f7a35fc31d07da0cbc17b82f903ce004476780d71912339ca0d840b040250444df838f101e10c45ec90cd01e600a405386bf0a26348a35fcce701ae3b2c55e8e6f0402035c69b8d39011a3ddc48d90ad0d861a7c35f4abda21e2af2866c07903293c8e5d08d511f0e311a69bc6770ce21c8a691c7010e3a1c7c6eb82ab123619f444f808d097e14044268b7b1a460d3469b4e6f9a6e39bc79146bf8a2a102c30481c30d7e21d25ecc0d728363b2c0438bd9021139be62280b3173d2f665d080b3188d203e18e83ed065e0bdc17c83c903ce3b3c4df841f0ed610c4407819500f205fc07986150052029c5ec87e30f2a161c32c870d25a92f66390871f0d6a39ba48dcfcf1f7208d47eb480f8f56004406b941b1d96021c038810d01e6005401480a7012a121c36087e317b21c7488787a90c8e1bfc26c852911ee246c40750ad976602cc59d4ecf871e0c74008941b065a32246738ecf0422083c350942300fe380c31e81950c92051c3f187749d9f080476790c9219642cc8178f91070a08d40c390d3215a1c841a290d521b209843e98c42937f0c74008941b07da0f0419789bf282232246738429031a4296100939d230a08cc8f649bf863a0fb41e0832f071e00441968c89214a07fc10886a11c0610a44df50a588520634992438f83a2004418e83ed071e429417a832f0286032c00e81811a1615bc1b850af8a361c4432c946d0cfa13f2852c31d065a0044055941b1912339c7658109215e005400980f3214942be0558011283632246738ecb02124eec065801d214b083c767c201219608cc8594ecb9ae6212435fc84d10550e3e008831d28360fb41e08411065e050c9dd80cb003a083c196841119ce10a40c090ae865b3a64644431d83a2433c33f801103f2005400980f3065a0124027932b063a24bc0f4941b07da1d0c7658ecf071e1afc10986490c8e1dd412b88b307aa17542e385629167174c2e285628d7f0044685836f02e21cd43cf89630c8e095c35f88b31c0e0f52459c6bf219a38041ea438f883e0e3c109935d0f2e1f8a1c7c7ab06760c041b787d3071e43ac85490e506b643a21c7c38f11664c7485290cd8452089c7cf50a5a14a433486988cb21a1433e33f801103f2005400980f30092013c49781e90e86083ca0d90cf1d9750943698ecaa19f3b3c6738201219d3b2e6438b5717fa3b2c059886d1132099a76fc1031f293b3e76f80df17e23b3c5d983eb10da02cc123889904c5433e81790cf02063e42995c411082a083c0798429264b506c995932516ae2ff4059906f044e3de2992d41b265608045e580df264950966438bfd1d9621c44be8aeb0a0231e2a0dc2db05c22ff2a06c53d0b15) (ReplayFast.packedGroup 6 0x13f2a95c0b5166554a623280190cb131c632286530dfd0bde17b8c70928718f44a155278bc617942f08b88aa4b005400980f299db14946764b938bc617942ef8b929da73b4c9375523909a29caa90d29b2562126c80a462f8c5e1452a8fc67908c1384e33c8e12969f0f741ed83df169d46d603b9191809202527e2c87303810c8605b80b316710c66190831892373f148da9191043e08dc48d51b59f8a08fc114891aa3233ef411591869f8b3f148c8821b0466246a8c8d203043a3fe27e2d1b52322089c7e2551d828604d473451f5a3ea547410f82371fa954767e1822b231d47d68ed901f043a486219bc3f500a2015419b4fe99fd247b48fa823f1f993fa6a8e8fe904523f7aa8ec22b044e48aaa8bd5171a1a168c680551b826a050c2c2457f8afe12ca929c16d0b15486e33a833e968701e403d8d0a956302d45a14aad955a2ac25fcc5271a492b0e07d80ff20292ac65588bf905c22b0a14ec29d0532486a556c2e515592ee6150925281931bd40644aa78b861452086c08d02192a9655282e517712a9655282d9154d2ee616d8bb8aa3341d413091a099e7546468285a119e531b6293852518d954662d385a319dd48862059220aa2f16742ca8d048a3f174428f5515811a4e72742c3330e6a38e47424aad85b20b7c5564ab185b60b4c55853f78eb64fdaa89c6550c861dea31cc5fd0c7154462048bf2854b0b4c12382a4aa1f24bc9ee93c90a0154362e3948b0065542e2fe85b30ffd54263a7949aaa0f1d0c3ff550585e652f26aec67f0eed32c66588d5d197532c63a68cb099eb17fc67a5107aa0a1f0c3e79106aa0b43a43e090ec817752c405d8658aa07428c0fd867b0ff954060c992c8a5e307ec00f82ff8c820bfa89bc025003e03ca39dd2f10e76176a875c3870716344a05dc0bb005203ca865d125226e087c88950b7a19642dc10f90eaa9ff144c25f54fd85fe0f52a7dc6f90ec61ff2a7cc1eb233153de1858309225d53d68328f79045641daa79d1a10f96468aa78c397086153be39e82fe869f10341a754ed8bfa4c7a8e1c3e30bd6470aa75c19703322ceaa74c5fd0ac1539e2e093d2a9cb19dc3be48238eda34ea182c19710460c140d548c787f6231aa71c151276953860c081b8a9bf104c17394ae829717fc1fd80c30295537623f858ea9b7087c80b54d981be2582a6bc7432935535630b93f099631d2c65854d3a3064f743fe54d187e6275620889d4a99f0bcca4d54cd87e609c2a65c3d907b63022a60c7912981532629d85daa98f1e4429d8588a98b3f9c7f484971fc5530e3c8879526f953063ca946ca6ff1aa49bf54bf881a339aa5ec24707c2206a210c6f5084152ee1f287f6860f225440d830704c952e639b877ca6ef0ff49bb54b786f6387aa5ac3fd07a9526e1f1949b284952cea108eaca963009c01080f29d330ec41788e99054535763a78d5ca38f102c8e3541d8e020a9a986c3e3284a4c34a0e473f8e7e14f417f54af874610c2a56c6f327c61ff2a55c2f3062522d62df88b4a5af4b5c3f154a9804a005c06654a78da61d0c3fb54a58fd617f429a84b30b154bce179837b25e5528e42694248dfb0ff437e54a190d25092a4fc16b231552763cc87e284e317f4138549b824e0c52a4cc0450199525e3789434a92b1bc43fd5493880a339aa44c601291152463078d66a91f1d943ef548d8e6a1e82a45c6d32829522637b87630ff5520e34f865895f7180437888609057180437884cd105518e63b287fa860b0c24182863904c51e360268afb0f19208e1f08822a9031cd4a2987a0a8ff0dec673547d880a28e2411c86710da058444c830387620c0c131412582420494411547b84120b12a3cc363058951de12592fb28eb0a34a39c04f15b551c617e946f8eb64742a35c04903f50aae3699434854f0aac1d782a69d531e640b88ea8a8d319d4147545f8da61402a2bc7210fc5512e85785d126d951260b8861527e1510637a8214a83b049ca0e54378ce21df2a1ac7150e5150c63508e2ca85f1da43f2542587c617ac09381a69c0b10347024e6780ae399a99bc86b114e0c421a7c1590c1e0d3c99b81c0a7af0bac9eb52f3884a4bcc189541f8ce21ddaa0dd41b19220e1c663541b86fa0e0464c5407816a09ca18ad30d06294fde3b4865884e717c41f5827310ad4f8e148828d278b013c851539b804e00640665381809e0134197533999ce35c43c18d66a65742047fa80f521cd4c9683793e321b543161ed82688023004486252ed8666014c19852e98052006c065477387f21dcc2fe8802814b035c5f74011814a104c00883f905d60e7421852598d821322890c34700920cba5bcc48716f1443e4348a38a1b31c54a0450d588f6131a867c40508493dae33a86710669004686280a505d60042098c47701e318547b54011a19e03c4008830102620e840c98c1d05c2344c9768fe70f821f2c3da8fef1fd24ba47f850cf873a03c2866d407059142be228932e81e3431407883f727ae0292856c25127fd42960f281e3058d3e4e2c28f929c97134c27a4e09a45a4664130906e94534cdc1a54347865e38e40fc40f1a14a04c468a8e09214a04c40088c1d16e602cc05281db083642b451480f11c960d1c1dd8f4a9c9702941e48f4a868f06741a383330b9a392a078c0f1014928a685280110262307468a8b731be2)))) (q (q (ReplayFast.packedGroup 6 0x1962b0dcf6708e237caaf4c13f01a100fe01f95e8ac331c6cab0561789be13846dece3b08e236f2712c6c11c4958560c88e3e9c6b19fc71a56138cfe20bcb08c32511661df2b07c88701c500062b880011039246648c80d0a39f473c785560d8fda1aac1af87a0abeb576434588e1127257928e7c0e3119a4de4afa86ab239e3a9aafac7ed0f3e1e842b6835f272e3a9aaf3c1911c6557963df86b2a21b014c88655e38f561ebc71a8f50a3233bc411f8daa9e431ecc3d68f5e9c6b1fb43f5882f11661dd24f6c4872bea46444f690bd2bc527b68c895f5090e27b488595e289ff175c2e284ff08e213f24f6c9ed1e42014c0a38ada93db3c8433a848713da1b0c34d95e508e238d413d8728abcb175c2e295e5125e13fa4f6d1912bea27b473395e293db17142e989ecabcb175c2e286f50a053c8679091912bea369c79284992bc93c868c895f52bce126c79055e7abce366a8c8d19100e21734afa85d70a2d582eb0190bca323121c8c855fd87a20efc0fa81fb0cf60a42afac4872bfa46d4afa5609abf60784340957d2c0f3a9cb02c2231d91580e2eb85c502ba573428155fdac0657ecafe8f0b03c21a04abe8ea7090e442c85e8e672c0a581c7af5605864a5812b03c5d30e8639e41919605844e3bb2b01d5fd095a12bc1158f0703c21a04abe8e9e9ea74dfc7a947bb8f561eec3d78edd2be23c52afad5fb2bea369ab00c2291b2557fe6c582251b1d57f6afe84432bc157f6afd8f37093a3d22afdc1e10cea520aafcc03927bd55f63f787ed087a55f23a3c93d0e8e1b6aafbc48d01c5368e3e28da2abe31fb43f595f0abeb367c2548da2abe73c543e28f06abe30c946ae54838fde1fb421e9482abdf013c13d93aeabdb1fbc2eb83d30b9a171478c8efb087a4dfaaf5c2291d5557a6272937aabcf125c6d14f21895e3c82af2cf490936368aaf1d5e31b463c842478f06abc7578c6cb84991df5578e24584a51b355786af08f07093e3ccaaf0c4a309523bfa77cc7cd0f663be2aefce9f00de3c72aeec7ef0fda078421d86810cb1576e332854509be111aaecc6610cbe3c52aebc25d20b9575603a9190ab6719f4ad948ef91de21c453955d3873e4f5aae8c7d3277151e61e49478a61f133498753178cda4c5a9e2c3252789573e1a089f8ab9b09ec49753978d324e5a912c48b2449572e9178545244557268dc91ad0a8a46caae3ccd10f3234d27fecff30a8a3ff2a50d4a10849571610d8fd2ab873f842458fe2ab8317442e185609ff717243134fc7ab823f1c7fd821b1fb15706ae08233044e464aae0d1b7043a4812adfc5fb0ac14c5e98b844eab7b01d410955bb92aa1e6456b51df87de477aadcd0210fe6408aadbc9070c494ff62fa93fd0c4d56d61f987fcab6717cc97355b1874636c2ad7c92b2842070269dc2f5072634eaad6c6f10c7156ae1f98f08ab53179455155a783d6000aad2c6e5160d235630d88d4ab470f8c0d3557980f64d72a7dd5790a3120fe108820f0c7a20fa0fbc1f503ee004c31e87a48afb183c2be53cd85da4f32a15c5ff285530861ee8c20a15b0ff4a7d4163826e058a7a0c0eb21591c5e38b8f40ab430f3c01986d3077a0a4253ac3e114e929961f38a64ab3f2e0c2ca8b80ab3b1854317559b880e101462e4bb9a006127c80f429d853a4344882829b21c10a7614e8bb923e556661f381a895eb05c457a4de9876e0dc2610c3e718410bde1d08de8826b04d417b55979fca08748f8536fa6de47f41118ff2a6df08e49b755959fc247bc1139222ab2718343058becab23173428b558f8cfa11a2ac6c60d15553af606f8ebcab17312c1a68b50ab133b3c07d80f701fe3e02ac3c41d07a956162e685d70a35560e30a858a9ee7041c0828f728a3f172428f558181021212abfc01d0026032aabec6ad0cb155ee0288464aaf336142424e1389f6384aabbc8650b1155d611b821d2425095612a86d0aae72b0cab981071f3907c63b581f0866f0cdc23141f183e21a0a06ec659049e0372ab9cac321f55566aab90032ab2407aab8c63d090955be16b8c22aadb0b741718c00aad733dc2d08d08a93f1064a4f5569804a005c0675567843208bc7e9555b83c2556a748c3f5051a3a4414855658c0a200aab1c98705a626229a3d2c906323b246c7822b1d1d3fe67fc9346aac317342eb851498430fac61051e1819a07bc8f09380aaa754bcaa9555f894e4a123b9c6f30ee54d7e2f289269ff34d7c11c823d1dd93fa67fc8fe8aabb0f740d45557aaae4a3424792a2aab707941465559891a4032aabc49b094e49faaaac5e10bbe33e2aa9d2291fce08cc8d055518cf61bfaaa7cb170a422c2aaa6caa703710bde29e82f6aa9717842ef8b0caa934b84539554782e2342aaa2c25d04b6425aaa1d0bd08c2472433e8334aa833f9411391f0a7eb19dc9fa86feaa7f19c433a8330aa7b04147c1553b8ce61e1a683c5e30bbe341aa9cc3dd07b62d32a9bcb7719fe02d457f4beb95822b4416a8afe97cf17942f085df17010cde02b833697cb2f9c2ce85a317c92f9e5f3859517d554d67bd8fdf020a3fd29f9c3f527e554ce1f382df14c94e9e9d3859d0b4635629d3cd6b0b2a358a553c5bf154d3fe69d38ff9044a08ec7e74ff9a74e3f5c1108ff8aa63180427e4efd8c823bf2a97d52f1faa08647e1552f845e088c8c7552d8c06) (q (ReplayFast.packedGroup 6 0x220638091468f9b1a1434d869d0d423cac7978e9b0d8e1cc40ef88128f171f143e88ef68eeb3b747748ef7119620bc71547038fda1facb09463ba63a1f144998d2c8b571ac47fc4569847a3afa01fc06903c213fc78e95fb1e6e00fc79d867b04fa55f476182251d3d00fe2d58eff00d23c74afd8f370cc227b4369863b1e7e15a43818f3d1a5a24cc98e803f1bc21c2613d87268e0701a478e95fb1e6e1c243818ee48e1301a478e95fb1e6e18ec79f85691dfe19844f687091d3e2b5c007833b06be39447a187310d121acc498944f0f1615d4799470980d23c7431d8f3f1dfe1c24afd8f37045606446cf4709abf63cdc34685690cc227b4b078e2e8c7701a478e95fb1e6e1fb43f581e10cfe20bcabe96111d3e08a477245ab80d23c74afd8f3709fe0efc1e681e10b56378436b8f3b0c763cfc33f882f16c6460cabe91211d3e08ac6cf4703847608fc1148ec31b3e37f474f46d78fde1facaa8463b9dfe13943f987431dfe17143f585d31e6615842a28d468b5701a478e95fb1e6e3bfc4f6804f279207e4180867f1e7e15a42d58323050238ba2d5c4ff0c750a0633080e311024c7431982808ad31f14799406993da11ac27f88dd00d21c0c79b868b0cc21c2479f87cd0eea15a46f093c90c760c8c71795f7263a24cc2d58ec3047a08946cf8e9f0d6625a49c245ab88d6175c2e685aa8c77013c0fc93c9077e0f34af48e388ad313fc46e80690e063cdc23587091e7e1f343ba8f3b0cc21a2c21a89ed0bae173401f931d126615a483083231dca08a43e38e9f1a5a587c79e45698cc200fc98e89332692139479f85c50fd6174c71785690a9630a45248d470dae18ec3a286b28f9b27b4238867b04fa3b0c11e823b044a367c7728e9f009225a488695fd1e863a2c717477584b2237403487031e6e19844f68f3b0eea3cf436387cd1bc2139441ec909007d1f360348f3b0e063cdc3ba8f3d08d613fc46e87091e7e27b413d8ec3047a08ec1128d9f1dca3a7c4b48f430f5e34b4499931d01c60644717477580d21c0c79b846b0bae1734b0f8e9f045608a46cf81931dc91c2633089ed0bae173433f87751d8609f458c8f3b1bc2139401f88d1127e1f3412c894f1e7a587c74f822b04521c223e6c67f03f22d8c0248ee5047e367a3bac23d04761c266cf93671dc91c0e03488dd13da19d4381882f0eea38ba381c06913da13fc33a87030e363cf413e8ec308e237843848e0f0fde11ac3f685cd0ba6078479f88e10d4201ec3d28659003607ec3e68e31231a0e547a18e510b261eb441e47cd9d860efc1e38ee50862108c3e187cd143923860348f3f09fe1c0c38d8f3d04fa3b0c46e89ed07a20f1c2e285d31d3e0b1c14d82211dca3da471785690a9631bc4f7961c8e0711acab080691e7619d43f783d10fda0efc1e381e10d36196400d85070e3e3b0c14887031dca10c42118a348f9b1b04515470380d223742e287eb0ba63da49e28e2f0ad23cfc2a587f314d901a646e84ff0fde1fb40f095d900d219d434d86590e361c0c26f8a5e8e071c7c76688e101c23aac11182211b56064c778406991ba01a426f84e10e063d5c2388dea8e071c0caec88dd00d21384703470391ba01a426f84e109fe27b413e8f571bde2c64af7867f1c323d9cafa870280d3576427f80690f9a11c413e8deb180e38046dc4e0788d6175c2e685171c0311ac0708e01009e381c747823d2c42362a703c04f08d608ac11296211b1d38066e882251b911f3603495d909fe11ac2eb85cd0e5a587c3e68c071c0257bc6e4822b2c4635e2700ce01045608a46be81931c0d301e23585d70b9a301a3e6c46b0bae17346f585ab809e09ec9d7851680d3576446e846b13da175c2e685ab2c3e01a47ab8ea70cce329401f40698b9a175c23595d92c3e237403489ed26363c84466931d26f224cc3d589ed0fda1f349cb856d1c3a47a477c4e1d8f9a08ac3d588dd0cc21a2c23589ed2be23874b1195e51b6538763df8e1c8b57237403495d909fe27b433d827d0b563c847648f591c2a03847534f5991ba13fc2e285d3044608846d38eed26ce44347af85691c6e152c6a44f218d1619847ac45ab89fe09f433d95d92b221f342d5822b2c0916ae3e685ab044a3c846d347cd8f563a9c3df87cd1d6657c47494f218f5627b411282211dda4d9c8868f5f1e4238dc8e78f628b573b247478d8f04521efc75b93671da901a603480f90b55564623585d70b9a587a745c3011d15237623588dd1e165644b0c8f0eab235644aecc46b2ac1564647086d311ba3c2c33a87ef07a21fb41df81e10d36196400d81f92b221c7c148559191ba3c2c33a80e11d2e2c6475d82230442365c0c98edc91c311ac2eb959091bb3bfc27f89ed0d165894705870311ba238447a89392bb23aec13e8f0f27d21eac3dd8f192c52376458c867f1e2a1f1c76e96272c1a365cb15c22b1d2d58a627180f90a5509f63f787eb0cf609f437f562793da3a0c9b38f0f1e2a1efc9f455d993da08ec11e82251dba365c74b936700ea002caec8f190f761acab12c6b108d6588c6cb822b1d2e0384ab05623809258860388a408e0701a4381561f81c2145a459c69b2ac11dd645987ed0fd61dd43be87ab0fa61f641808f331e863b942a3800092cf3d342388966a7274e4cab040379eae258c01b561d8fde1fb40f086750d6e) (ReplayFast.packedGroup 6 0x1aba11ec0072c060554b0581f90d020784abe84b91b1601a4b008da683f31b4c00395dd010e08f4b0586b703f108f600395dd047a57ec13dc6a50e4d08f600395dd1166001c340843b0fda07846eb872683f311e426340e3a21a39e2034c0070d02015c2e285d3271100fe88685648017021c1e883d3078e3fe411e9346800f002c0718ddb01061b6c0f0800b01c655f432d80692bf6001c01f89ed03f23c2c764803909be4dec083896c83f3078400580e32afa19fc32d8ad700d257ec0038087007e27b40fc95f9263a24cc11e8ed51ff20d7c76c86890f5e1aca0fcc007047a3aea071c007001657ec0719607045608f4747415b84463a9a071c069001657ec003803f13da038c78580390cce137c9bd88d111ea14ac00595fb000e00fc27f80fd02063854af78dea81c7001cb15803f00d2001c27f84df045608fc7498703054101a60038087001657ec264800b2bf6001c27f85d700d209f47ab822b1d56376c356808312ea0acca7d406980d2002cafd800703c23b24766822b0cf655f47474069801657ec21e800709fe1fb40f0823d04463d5c75386d70d5a4df2005c00709fe01a40058f2501c63ca413e856881c701a477d800b1e4a198401f8007010e130c21984ff13da175c2e687eb09be57e46928a37119a4c7411f822b12663b8474d87032c3e3cb479586c70d0e3b2c696400b800e01a477d8039007e13fc4f681e10cea002c794866709be4dec468893f02b609644a780e31e55056e0348efb007e002c79484df000e00e44f6866726f6233433a84330fde1fb40f091590a0e006c32c86a10f9a3a6c7968227064a3b82003c03f09fe01a40f080070cea57ec77d800b1e52137cab080e38fde1fb434d8a5f0cb1002e03495fb1df619d401f84ff13da1fbc3f681e108e237742708a5f0cb21adc693400780d2001c6cd80491482175c2e6815a800f13fc0f080070016038c6d5867b04fa55f4aff4191844a362a071c0e3055a3d940c88ecd044a0c8a0c8c0e305360ab42238def03c21fb43f7843d1eca1a9432c867f1ece07e43308077009200fc27f89ed12ea09ec75581f501a20644180813f0502585a223c0e305360ab47b281f90cc200fc98d931d126627b4359868d064718c475542ad887a13fc3f787ed03c219ec13e957d0cb21a9476882251d5d0a6e21e87ef0fda07847878f110cf61a9432c40e389fe07840718f0f0cf609f4abe8ebb044a3a5a071c687007e27b433081f90d6624cc98e931b0536232c071961b105e36f214dc5d70b9a17142e9896681c727b4343803f0cc207e43598933263a038c2a28447031a585a0fcc43d09fe1fb40f087ab1c6a07e43e287b91ece3dc436b86a926f907e621e87ef0bae0f4c2e685c503c23d347a8867b0f5e3d4a005c007087a00fc27f87ef07a21fb41e381e11eae3c2c238867b04fa37acabe86591d92138475386a5020a3d6c163829b158d001e21e803f13da1fbc3f681e1000e07e40058f0b1eb61a9432c867f1ebe3d24aed88d32646061c0c681931cae38dc776830d1221002e1918f1100163a5c0c982291db9002e0f087ed0fde10f435286590cfe57cc7838f150cba01dc4f68ad71bfa0cec31d800f0016393478c86890e6215d4156463b9d7608ec76e432380ee0c8c6ed863b0db725d415995848c770c8c36987270c631c546ed432386463abc0c982291de90c8e01f84df0cba10f427f87ef0fda078435286590cfe0644150ceb30b8a1fac2e9856111ba3a8a0c8c68d045207843f687ef087a1a9432c867f007e27b40c89375263a24cc35987cb0f7e3d420c8c9ed0082064498e82a112661acc3e296150f1506464f684470542151471f81910ee90a86af38ee883f3001c369843d007e27b43f787ed03c2369c6d78d970d4a137c32c867f1b66368c0fc8d7905424fa44998935263a23d40718d810c62362c1128d8f04f64f2419196008c63020c4ba80e11b1e35f407f852a8543369c3468d8b010625d439641f989be197498d88d1263a24fc49986b30c621a3436e8d8b04be020c4ba8d8e800f00fc4f686c7000e369c6cb865d0d0e137c0fc8d8f054235e498d88cd11a24c7449f88f512661b6c9f496291afa18ec6c582b31bb518ee6cb843303be08a44098d930e8a1c0c6d942a18e0213fcaf7958483f31c043699146800f20f4343865d007e1b1c27f89ed03f219fc38480071e2a57cc6968933126224f44a282a11c1657bc6ec84e30fe61b6a150c707052e0a846ed8e96800f27b40fc867f107a1a1c003863b12664fa40c9878a8c7727b401f80070c76137c32e804909fe0f3449e931d129e4c6c46582591be638fc0fa8191123118ee31d95da800f174c2e28561007e137c21986870cba1b1c27f89ed0fd63d4400384471492351c466931d102624cc3a293e8800f137c21986870cba1b1c4f6854b1c66064477487c71a5a24cc98e8747000e4f7a384c7010da61c9a0fcc83d00921c0436981f90e1201240fc82590cba00fc03489ed03c22204af68dd90f76138c69693f9129d220602481f904b2173421e81e10b8a1fbc2eb83d326fe1a1c32e803f13da137c4a78941127a4d24499931b27d237dc3dc95e2907b012401f86c70da627b4785866709be220476488e103f22c6412c883d1bd5238633f8f5f007e3c2c26f84ff0b8a1fac2e98f490ac223762a287f31a8d))) (q (ReplayFast.packedGroup 6 0x123425f8a46805b297c4d18525003600a41418a350de6279c06782e3016e41ca011c56914be268c292801b0052008c14188e1270e216431c89b7019a28340168a71016a22ce0939042804715a452f89a30a4a006c01481d5136e033405a802313ce0bb498a88b320e5008e21d856914be149484590970db22a44a0a85fd14e21114523802305c241ca011c43d0046006c21d871f1482130a346c3ed0d19238651a880b1515237617081eb20a522ce4d182db13ed15a62b488b315163894467c0e3148d0a0e1418a9091972a2c459c8051521221e000828c910320a40e143cd85ce0f323e3c3ed0f8d095e12b94fc90e7165442fd5b72849213e206815912c920f6312883791d6249240ec3fd0f161bcca7695129027213c31247cd90e618923e3c39f08611f1620794d88f77000473847af8de24e1a3c7c5eb0e9e4bba3c5c3fd0de61ff23bac3fd23d51d1e20384248ad318042b44745a84a1c6695f85508883230451c402d805a006c21d8441029e1d94a74470983825084a1247038bfa1b7637994148db721b444c81eb04c51b5e3798d828d4b0ffc0dc468d87221e3a344c6011ed90d3e179837f0f060d3a340d1a9232a088c7e4465f8ef62b2a32ec61724a5196e2fe85628c770bd41c8863188220db22e6ce25148d16ae3b68dfe8ad310fc21d942c8a5717dc429451785ce4c5211ec43d087e184c28b823d004600a40e98a3c8a0f1df43f244ff8462086490c44478c22162a1e6c4132705038e00d802301c6121c04a436b8bee0c9630886268647096c84e42ada46e123c91f42a1aaae126425784a525010a6e245849720090a0e4048a3484f70fbc9eb40e381c609ea140c043262d09ee21e843b04f6400c8068489202909ee21e843b04f61254250927e84f710f421d9285091e4a6a11ec6131941038e071843d087606440fccfff092240020c8c49d0916402a071c4a501c5060e1c9954682b70ba4743414787da574a097c0b5235d04b69b7959481c710f421d84ab093249f2047c0451c8101a639a836b0f5100ee98d849f110d00de34484a30cc21ee4467400b8ac64b7c2b24007891232945ec4001800e00040718ee5001615040aa96031d860a0411d8f36801700040718ee51e66001caee89ed00163cdcafd869d0d4200da005c00101c63b9479980072bba27b40058f3d0d4a1a9c35180379e3a577c40e8f42801700040718ee5001608ec761400b8002002c4178e2f00d2001c7338301125e09644f695cd02ba378479d803b0cba34b44998939127a4d3441b894f025a04bc05a80090226023c72881871b3d002e00080e31dca01a479980072bba399c18089ed1e7e197c01b8f3d028e34b411d800b1e75051e00089ed000e577473383011e6601a479f865f077e038c1e683330d621a1449993a10eae1cc47a186a90d563c7474f8e23044a39447618183098e582a071c06900023ccc0038e6706025774340892f13da17142e98325221a3cfc2b28e2f02aa1524b0182811e6e197c42f80378d4a1a9c3518f1d2bbe00dc7a1406980023ccc00395dd1cce038c77283251e7e1f143d8806881c71ef43e880699e861a7479b403f8f2a1622005c15d1d8500060038001007e002caee814700d2582c25c956080d301a4356956080d301a40714147807e00040c880072bba1a9c034814702ba038a0a3ceab04523bc201fc1470016001c34085c50ba64d9c01f4147800e1a0400585912ac2001c340843b0fda07846eb40e39d6e08a47474069844a08ec74940378e62503c9d187568003002c0c880070d0224bc2e285d3000212f47ab803726ce44342b286f502a900de0058007000212f40c88f5702ba3b2414d868108761fbc3f68eed04424e4c753400180160a6c0c880072bba399c49789ed217a442cb05806900021bd47944001828e150418083bf0b9a0f342e9833301c61a742c486f5006e3bc471d80011e99038e7768ec91c6e3d241108ea70d563d8c000c7bd000101a6003910b217a002c34085d326ce038a005c191000e056c11e800b00d257ecb04815d1ead01a600395dd1e523c940ae86a11d7e088c74d400b847a001c0ad819100163ca40ae8568801707e4003806903c2001c340957d0d62002c11ec00702b6064434081e11b56366c0ae827a83f3056c003868103c207e411e8d9b04f757ecabe95ff1b4d08f60fc815b000e08f4b048ebf04723b8211ec5ab03f3056c0c880070d0207840ae8f291de257ecabe95eb1ead056e0c880072bba056c0ae8dab03f23bc48c882271eae1a8475541f9800e01a6b01806902a9056e23587ef000e10ec3f686812726064400395dd03f208f40ad8ecd1d9211c434d8dd105063b420adc0072bba07e411e827b0d36056a13dc19104463aac75784710506372211ec46b1166369a005c00b1ccd07e635880071cce002caff4191800e57742eb85cd0da607e411e82810542369c6c7827b0a2a1a9c0c842a1800e24bc36983d1077e08f414882a10536001caee8e6700ae10ec2eb85cd079a174c0f085170e3201c404f80f326aa5474094811c8543558414dc007097246d2140c0070502577211ec0072bba08f4140d5fb116509f63b687e4847b001c49782e9047a580c0aa960b2bba0f1c1e68069098e09f4355911d1c0509f600386d32bba09f4351872284fb001c11e95dd0d0210ec3f681e11bae) (q (ReplayFast.packedGroup 6 0x10ac4cd425d931a09741f889e1145a0b144ee43f183c6078401642c5900a07644ed425d931a262416281e303c200b41f883ed14460974516c6c10032008404a499b87aa066c511803c84bb191432b81e10eee266c5428dbd04ba28b482a4dbd8da607845168e08950b0784130825f233228b63f987c31509266e4cd826104be46a2511c019004e032a4cdd06304ba41e24c6c2c5131210ac4f183f10032009c4cd80cb1319266e0f181e104c2097c6de498d83c607844c5825d05060884828498b83c607848328f79043a414a4c4c1e503ce28b41ea42c783c60784aa942c580664bf416282c68d031a0451191f9043a3fba318d18f044a476a163c3ed0856262c16381e1130e061c0f5863103b2000c4c6899b06fa188c8d942c787da10ac4c581e103c600b40f28fc70e360b1c4c3898903d60b4c6decfbb0506089c8c24a5785063f7c10e91ec858b00cc97e89cb058926be0f181e1000641ac840904d14ae410a162cdbd07e2006401380cb03c60784162842b135e36b68299065043641ba4d7c1e303c215a40818fdf1f76086c7e642c5885631c400c8021012a0fc401380cb07da19140f181e50cae06340e8944b0efa56c416289af1b5a52c2162c1e303ca078406b8dd1058a26e26e8cdd1000653dc9134dd1a68603e4a7b906e935f006401380cb2062441c4d74dbd83c607848d291f70856086c9164a578612573a516c0190042009c0cd80cb0079105620a83f325f9288e11782191fb5048e1f7801903ca078401382ed0246556a4cec99d03ae00ac00c814f134f17cc429499d83b2282429589a7145a26740eb81d31362270c20482e514460f646de4a23918221347818bfb14ad269e4d38a3105ca267a4d3ca090a56191400c8657004e37444c781d7134e184c88b8627019a287c2f980b50efa288c3a98127208d37464cf8dd103ae26ca6e8cdd7081237426ebc1d3138d37465fd8dd1069a296a6e8ca0907ca370642688c11b7b0e1c212463183c6079c3184315862a24aa6ddc409138d26a6179930c934b269405b89a89b73006401380cb0dfa4e6a6d9cdbb06123702507c37d070e283a3dbc1710f6d1b5e17486d693d3066c3f583ff25f926e64dc80df13d10db61db836c93970b840f181e505ca0b6c4e889cb082636b24d7c9af016627726d7c37b299d36ae76795891ee63e6c08090369b4702dc05a8b509b372b5c01142a180222c1214dc2a12ab2064414d8ffe9b2f007400980cc9b1f185423b877e9b071664a004d818b5642f417b4d7d85ea0e4c1994d778fce17a445c4d2da84206f2692c605026606e22aac5a5088a179c2aa4ca58ce24c82650c53d02ea1632183c307297531be3068ebc980f02cc40f945097b311dcac1492d8b2a14cc312892d0aa11d1612580bd01d64ffa38cc719034d0a162f581270e8909d613a828507a92d8e1a2834123f50d0e8b2834322b52d0e0498091005d006e04f804d00352c661fe9377215a4c7c3738658958f1a8c98f86c912312a461259307076e0a32545c7370aae1df2541c10925b606a2538c50114f6000a536c6c10fb529a6299860b0af529863068fc50c49045e0288e1308d219f4401401b8036045a52fc01b2a51037600d80dc9493006ca8e4a478036546a520c01b2a1528f600d8e7e946f006c9fb4173803605ca094c01b025128d600d94c09457006ca614a1d80363e4a506c01b1bd921ee00d887a82d3006c0b449f78036397a4f7c01b1bad27b600d93988b0b006c2c249e7803639a21c1c01b07050ac600d82b0936f006c72d49a3803638f24bac01b14c125b600d937c92cf006c6bb49618036378a4a7c01b28c5252600d93329283006ca32493f8036517249ec01b28d924e600d945a9267006c99a493180364e7a2d9c01b0b65246600d93688cb3006c32c402f803600ba488c54b1a8d16460258077097212142c889098e0a1192470c39526ad233e0258462908b000446788451cd9233e000823504523982465c7ed0b8a1fac2e987770ef219f42b14845846a087c749481d9dd20c2c7a8479f8d42428232ac0630932452a328c001045608dc730464b8c7a1e7a321c7eb2a1a0f522e6c01b082e092c17a8a691d6a0684ad09381005e2d0ca3d456b88fe15aa2a1c3c907760cba21ec1eb04cd016e00d805b007910ee67f880b1aa50e461c8843b2126137c846443b89c613949424391a5664274270928e863b248406b8e48847b0e4c82c40e383161f8a00dc0e3003608f454185cd11c100ee330803a83f7104418e4029810e2582011c41305ce4c1a00dc02305da0fbc014843b03aa1bccad5801b103a0e748f08390803710ecad580230de6075417683ef0c86006c1b081fb275510ee467823d150638944654391929210c218ec391129500b62a1802d045a08c410c9202805b00b410d831c815f1b043f14023804610ec057843d03aa4ba442240af815e233a21fc26104b6492a057c90907e610ec21e84c1004619443258643087e195428a85190c3202ec20982eb015d242621e80230ca2192c321843f0caa1bfc28a85190c3202ec1758728910f0f4444345698006559cacb4023804608f45414283a30e46641118fbc805b47b410f922a804715a452f801b0052268c011871d005a24240d180b5019a0a0a484c1d5136d0a0e2b480230e36297c4d18525087a10ec847908b212a) (ReplayFast.packedGroup 6 0x8744ff4987934e191400c89870d8236643828d90930f269c6cc82d10e0a26164c28c710e4526163b29439000e1f944c789851326261c1bc8dbb14c90ac607380ef01d60bac4d38eef0fc20ac451b87ef1b66076a158c0e701de03ac17589a71dde0ac21e8c92f00a6159a158cd8303b5039e38a87e10c2a2674073853505920ac456b8d8124f50ac61648799082e4fc4165882114b60eec1e783d105611f8629a8615007f11fc01f40e781de03ac4ce89a71dde1c5430a80e70f3236b46dc8db30fc2247c0ed47e1934e0e8c0ed40e781de03ac4ce89a71dde1c5429a861527e21624a248d8101ce36e46d981891b1236e472183c907760ac6129946f056228dc35d87e09b730f1c1e88e429b6714d430a819b0bfe360c49984f50966158c2698589007e24726d6c53515ae00fc716499d9dde1c5485283c5078e104c3828e2903c20bdc4ce8645003236462328cf503b5362620981da9b0f355441d8ba49b0717fc49992e69b032b5cabb4d578c02200a364c72b0d921cb23ddc075009219fc3dd4b0385f6506250eca1d160619d40f088550d3e12ec361815701b9342e3c982fd06e132862fe87650c721bac36f87ff0fb60ee435a91d10cb12d8e29b930e95cf1aeca174a8d85d24bea543c3ff2ac92a16089834502bd29de3cc944893bb1db46d88d80887f10fc839478d87b227720dac1b50f19276e20b89da93af0e544eb43a788160e9a163c5cb058d29a62fd8dde940b16545344275800209d24c4c40d1311207640e8a048f1f049c3c740698d5601a20c8c4a50321296e1e09478949f1274aed4a2d800239da192c5f306491ede1cd87b6944f185c6504a238ce257424dbc3c3136d287e0008ae6943b19d4a354887877e221a50bc6e91b11283e0008d86941b00047404a05800239f24ffc0011cd927ee0008e6493f300046e2430587ce0c12101c1df040527de1d68e9893d31854a5249dd880a4bca4edd0a51439275e20b8a0c93a718544fb43a785b23a5219bd51f066d03764f780dc86070e9c18143838c9a0e0a4e8c3e91b21273e05b8f3893470e544d1431980020c62411c3a1104527361cd949c936f0f444db49b985fa1d024d7c53517b126b630a90d8931705044634421849610824aec2d7105116ae17b892f0b55220e3f594b485070a0c10c822f1f9d1b5e20494b71c09190e1fe86d68a130dec53241e5816a20a2003c00707fa07940f086f305264e1c6dc441585ba20a2163c5d10a121622003c019004e001c06780cb03623c22003cafb000d00aea5881e11ba636dc6d989b8800f1fac163800700560fcc20a842925fa0baca588dc6805700ac163852b0fd60bbc32181db033a106c97e83f9134a296c17785251cea078c0f388830cbe4202321c2c7000e078c0f0898a8057001c16382d10a56078c00c802100560784013801113b6293c50280b70c8625744c5c25d031e246c390938692bb289c4d68a7310da22641f081eb070e098c1d78a648c8707940f383f30852190a352c60d1aad112e1f1883a800f0b1c0c6825d134a064c0c6844b030e1fac00383f30852543497e400783c6006401081e703c20bbc9da865f20ce415410f90850e4225744b79087135e41fc003907c8cbf283c4fd838113f10b1e06989d3058e06340c9865f04ba269232fc1e303c236b2225c1e703c2112a163c0d313a60b1c302865e858f034c4e982c70d4a197e4d2898a858f14ac32f818f0302034c4e9864503c600640f0898b005a0b1c4d2813f028211a44e680b7143e27fc1c394f8939b034c0f189db13a2275c4e689cf070e168cae583430fa627724e9c2e505c2274232fc0d30a56078c0f3865f03b6063c441465f83c627a420b813f031e05040c083730cbe274c3e98aca93a7034c55681e303c24b2232fc6450cae197a4d2c9d3134928261c6953293e754040164415833a1fac20a49b3815620a663780df1051266e1cd8ea89257504c313432f9336078c495899d07421edc308911727360cbc4d98a1707022822197c1e303ca079c0f083f5065e0a4c145818d0e42246a4e9c0b3016a274a4f1d4b31be1271e2998284925724ac1bc89b307ba078c0f38a77133e278c0e98dbb138e183c5fd8a5b1076219c9718ead0382538c4f949e38702285a495c99b136626741d081e703c2074c6dd8a8d14ee271c3078a23125605440e095af10ea047c426832f133e0fd46f889e2944707844ce83a1151a29dc0e989c70c1e36ec0f38a1702b22824ad783f5253124ae0f0899d0742078c0f38d0b276a0edc4f9832f023e24ac43392e31d5a267a504ca8d142e278c4cf89cb880a443c6f8499b951a201c543498d85aa10924c4c1591b052006300949487e3202454643558c22445a12ec6050d49034e12e80d30826272cab1425d81a609741aa83b703ce07841cf8331065e06041f881e306861f4c016435587e20974069841308220edc326865703ce07843d089e313e60b4c400839d06a920060f1839d068720044c4834322bd26261a48b6323d920069188b6322c910ae079851887e3034c2088a1684bb034c20984111412278c50b89f303c60784169820103d64612069c1d904ba034c162c2c514fd034e06987eb15190b164028a8684bb0e8c06983bf0861034e00c81e50042079c013825d07e627a41ea8033007a1b4c40080d284bb09740f2802103ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e1c56581cf2b561b7436989c914ba27940cc860d134217842198439086e149405b857b223e157c7824819901626d421a845d086610e421b8a8f146629bc9c38acb0bbe56ac369874314ba153448088eb09ce14944d0445d922a20145444435886a26d422e8a8f00562a04310c1d5101228ca09cc53d02ea04e462a45798c1a34cc637445d88ba4e1c3788a5c88bb13640158433087210dc9c3943915960d1c369805508ba1d0c537854d120223ac2738a810a4229e4a218a44886b26d448a843514ba10d44d0860b0af214942f0857b028201542198439086e18947828f010c4115ee2f08433086e15ec12e4579951e075448a88190c1615e43f388091442149421c8437039a18944dd8921033222ea2dec781015f0e8c05745798056178c2f68a5088bb00ac22e8a670bce294222ec5df0bc2292a21ac7af122a182c21a81d508ba15e42de8819901226422dec199086e10e42f187e71172248c0ea88090c4a149c40c8a1a8af324540ea8609145d117622e81d50af2245221ac915086a11740ea8579839a20244dd445d839a271221ac915151e066430587e70bc6117421a815102b21e042bc880903aa289441e89fc8af3066421b84390fce178c2de887d03aa20244c88a1118de15e248ac02b1501239617180ca907b1f9c2198439086e17a43a989168c1320245474117862207ac4f2405587fe181408b825d00aa157c2348679150d15ee055883d09d10d4610083508af308f44f5402b805628c221ac439086a15e2258c1d11391117621c84350af504be26684f50a6a06840cf812f02de120493d412f8b66009c22e856281eb1d64326402b825e2fec01586091476265452688530bba17dc2fc85f314b226ac525859701ea074c4de40f5832e0f7c3f38433087210d421b84090c1e28ac48a88bb1172239443388750962215c07a81c2825f1844015911714b900ae3048a45005626d409789a08af3275c2bc412f8a4604ba523c46308c2004cab84a418bee189a51ec74f050928de36987228c1318240e989c8920b0bd4529457b93ae24142bd4a3591d613ba097c433086e3c0c2f7812e8c1314ac547860903ae1f9c0cc8439086e26844da85f11176219c1a68bfb14b918260eb8a310812182430789a1136a29e423b885317f617044a68a5d0b16035c1a681511a5928c60ec8a329457066421c84370b7a21f443881c301f206a2507c4d10b65245e8eb8916941b0fb49ca45918d5216424a5cf23129627e6404880b1ae9252e79189f91a3918c617a83951c7219144a544ff89fe18c24ffc011165127e64028d1a93e3092c1dc82fb051a2a34027802693df2fe46a749ed8496279e17493e293c3102c10082db0545275e21b84391171206622885fb028250ac00c88190a7214dc16280bf12ce120a372c6e5005d274e03e8952887f551421f49c3996232e46ad87531add26c610d822d23e1269602584bd0ce6211c382878693471bd428b49278bde249a4cfc6f30e5126762ba857122d10a861508ca293270944054498f931e3fdc10e91b2931f086c1138fc2930f463c1199200930b0f0497f49758c261d524b6d16922de15c48b64007800e328200dc0070035259e0038b4292c3001c563495b800e2c622e6c0070b99253e003948281bb001c06e473b800e1cea4a4c007149125060038a46927f001c520493d800e28f249cc007146d05ce00381728253001c0944933800e28d248ec0071455246600389d690f7001c43d4169800e05a238ec00713a51b5e00389ee8cc7001c4f64585800e161232fc00713cd196600389a28caf001c4ba4653800e25b2326c00712cd191600389608bb3001c4a745b3800e25221a3c00712810cbe003893e858b001c49e42b5800e24e2158c007126508be003891c83cf001c2d94123800e2462017c0070cb1009e003802e803329a42e890ae800f001c00c802681a7198c111822f2165006600c812301a5078e110822d1f71048e0ea812283c350cc0f0921d043a409a0f0c237043e3f62065c3d90dad02ee1c39532804302e47528a72803300641758a3100320bac003832f004100ae2fc8852803300641768007004f00841978a3080430ac453f401985de075400c802701960bbc2168429085e267c00386530c9a19140f180210cae079c0f0871d25fa06742ec895b056a02ec32f8095031a26141628db1068e1df40158a6913491c761778019004e032c214842d130e10bc4cf898f0e3a56140e894b0931f078c43089a51b9227e410d8dd4930f17142e392fc930b0764177465f93e227844d889c30166037c6db432f83ae0cba328c5f30c4d001e003899e87e3106c44142b187e228c2073c7e10c2a1c5477789a701ce0bac15890d90ca21b0435d87210a36146438b84d50902076c4c7865714be33d2328c5350c2a197c2c4848101ce1c54158865121b20ba417582d11dde1f844c3819b0bfe13d426a84d3130a263e51b8d82930f0bac4d381da8cbf039c175865f134e3bbc29a87d5199d21163ea8ec48cbf1c5407382b10c2a436417487e30f222b9c3f287650e4631c44e946518e2a5612158c0e705d20bac4d38eef0e2a1f8415980ef056e0ac44c3865f131e283432888450326283a4c7c98f1d4e08dc42281931b15263e10d821d043e3bb40c98da68cbf0064360809503ce076c0a68e4f1d8a197c9ec8e931b26) (q (ReplayFast.packedGroup 6 0xb22133c78b0e861dd42fe8f6f1466352c5cd8d6b1ab2149405a8f0306c221b465b884b1b5e042c3738ce0824b13ac133844303d20162052c1bd164a344440581cd270e1b4c3028775141e1c546a58c412b2604945f68d6b0a4a0b8c05b9439068e35644408837014a34d241bc5e10b421114312883709d5283e3028775144100667398a69003255fc5074a3b8b4630d2518c7590dad24ee06180268dcf035ca4f413b8a7204ea22ec6f90dce00ba0decd6d1462076422e81bd05a228c451d86130e2a214c714893b0e5629264e98aa694772c940de8a339a220b746414a31964a06f451882e1188128c66b38a33146206f459282db190527f61f181a883cb14940f241bd837a35b2481c9071e0506f648181d9037a11764fe8d10837b240c0de8d1117f60f7c5928d4b03ae2e6c05a8f03109a23040e98125084a214c38a8d3106f22a9c06b80ef08ba277c8e9872b0a46021c17482b31a6a1324497891a837b240c6888a3b13fa06f45924a458dea25620dec1d313920f7c5fd8d4b016a3c0c433884d25c623046418bed084a037c1bc89df23a606f4291808702a234d40ca86c11b62157c2644a3b9206075c5cd4a3781562562519c9151acd26cea2385189207359c40489b31a22359c51881d512062c94519852705d634d451ac7151c5128ce48182eb08262c9451783bb1736310405990bb13bd28c61f78903145f0e8c9eb4a2585ce0e7481549b3944a34444d989031acd26ce6b383a3164a07444d98a2f19062fb4620827918dd28be0ea8b9a93670fbc37a82ed11de10c469a8c8317da0f0c29389b3052125263a195b08c630fd40ce82f502d61064a4f84f7129218c2515cebd04f35084a28426f84de09e41ea4a259a2207440ea8b251ace352c2928bed1736320c05a80df13bd28865f68c831a961a946204a1b943602dc05a8b48943730ac0598b82943302d44ef4a118cae1cb2505c40519c1281e3f6935a824b10245f6402b80560492101c02b04052806015944c902f00ac40b4173849a05ca4fec8071ad527d637a943491df0bb447749f18e561ad4721443387de10ca2f4c5e90ea652ea4e8c2d7048e27424f2c75d0ed61b5a4efd2dd10ad276604780cf275e4cb2210c2e9084127262038c82938b13549e349bd85e648824ddc77924a926ae3808a3693434554910499785da1f1a48ac8091a21240e4028d6a91df1bd43b7483d8ca627c231fc6050db9187e100838105b247b22bdca73024e0bcc0f5837d266d15e637986190fd6067482d860115f61334a9887370cfa155c06386d701ba1e1c23c87a689cf528c49144b18f161bcc06d87610dae037435b872288bb1b044a944398d761c8a21bc65315190f460fa918307a104ee09d90ae88670bb44ea41cf8cfa118208bc6b5065d00ae08b8a890866117425881cf2b56297401595b5282a17f42738a6f1356282c3b086d68867073c22e95ab0866297401595b5282a1d0c2fe84e708720bb43944433822e2a22015c02b122a179421984370da61bcc4de44e78af2245221cc02b122a1794219843914ba29bc4f2854d257e29ca258c1cf0c7a18fc258845d07e624fa258c9150962139c2bcc5a314dd139e48a84b10c4618fc31e81cf022e00ac2f28433086e11741f9893f14d615e4ada86d30df21bdc4ef84e714a915e601589150bca1d0c15a8903140d12c622e863f0c7a073c1f984b1127e0ad4537857b14151176547811708b913be35e872c89631bacada41cf822e20f448a4117822e073c54787e7005624542f28197087210dc1d189a109de27946f884b110cd13be01589150bca065c21c843703a209ec4e4857913e912c625888ba839f045ca66861f10d623fc27781cf13d6282a0e7ca6f005624542f2857b039e16843a195b11489187e08b94cd0056187cad58a4b14e627641b08a010896265a30fc02b284a282c42c8f6d0c02297453986f313c912c630684b0822f045c51944e791de139a304c9390fba1aeca38802e87670bf46ca4117922a00ac1ee88090bca065c21c8437138a26ec30489eb141615eca1281270c3e1684433886b148a22ec45388ff0d820ecc0e789cd0e8628643c5837b022d27ae0ab88590ece0e8419789d78f2a1f7a304c6091229271648a8609138a13ba2bdc91500565094093886b11fe15ea277c915005610e45378a790b2a27ac4f284ef14ba18043788f6d13ae1fea4f5c02b08721e2c1b089d78e860a1450544ef805624542f28433086e02e4539886d10d623ac47f84ef0af61b4c09388591415271648a8809005617942198437151e17f431c95ad0eea1b4c52e89bd93ca02e45398a3510d926ee5378a8f000f18e400386eb0dbe26d63ca8791005d05a63f5819d099a522457d86010de23c242ed84fd076e14ec29e80510dae05a24d5c02b087228f2481c1cf120621c4a12499585e60dfca8449918df2200a0e7c02b086610e40938552825f17ec097402b8056073c540487d92e62baa0e7c1cf136918862289258839f21f431081cf151e29bc2d085a30b2a29145448a7908ee245e3d786c100aa12fa062c18104b902fe05f80c5004d2406240958290fb188443e9439151d21f60ea883d9512202c519481988f20b12229d4c7097e114c36b457b886610e42ef854e886b0d1c3ca8a7c839f00ac5408435151226d421a845d101620642ff8a8f1466) (ReplayFast.packedGroup 6 0x332417980e30e8a0ba438a837d03e2030c52f8bdd28ee1c920f8c2e904960f94546828b0da607a40e3c9772975038e0608bd50c2a50f46358c6f25c62484312956b08ee1b044ad8c57097e1c4438692d301c605541178e1682f7052406081cd02f614d4a338f6f27a21e044d0417b9ede327c5bb899b1a3a342466482f306fa4c32085c4af09464002060c61b01823c5c08581da829b32bc5e28c531b662daa085c6af0183042c40480c7019234fc293808d05ca4d8477980c1191a05ec6758f5d070208047e9819323fd0306661838701922e941ee8ef3191a101c21288c1018205b4426870d1a5a33b2085c8090216330c0a4c3a11b21042e404810b17ee18346aa85e10a4a0f640a48ba51b0e02d4433884d082a4b8c4918c8d029a4b6431280e702a235946bf85a11a7d0526404810b17ee20246aa85e10a4a05340a48d650a6a052c9e986fa829b0f643cc891d0f2a1e4467580dd06f61aec09c8c8d05d2239a0a4c4090c1a20240a68ceb038e3234125874505d21c5420b814905960c7431241c787b205d61c38138829b0f64204837b027232343a2814914c20544694858f16e2120464e41498b4234fc6948ac6827310246d6410b901235547b78c8d05ba101c0858cc302722e941ee8f03109a230421283791b2104e60ab814d027205243ca81f11b6e0cdc32f8a53038e04c20a4c139029a052432f8a53038e05d419b856a829305340ab83f50c2e030c0a481b90b8236e46db847f0b2607149a54db783e236dc06e4db98e221b5c0f88db788b20cda085c8091ede323420382dd1aaa14941ec81cd174a361c05a886d109a212c460810b084a035c1bd88f919d536b616e8dac9b670b740f24dad9c3e31ba6d3cb771a3a54dc42b415b8c9a056a507c907069907be77781da82b70ba412583f502b60a3474887251b2e07bc5074d998e561ca435a86529b2b0b645684d938c2a037436b847f0ea9364676b81571b221e5406e4d918fbe1f8c3b586b501b9362e59785a716153626354869d098d0cde230867d066d360e23b8e449ad710145e64d5981ae03526a5c53528cd34ce2f185e516e934b6a6a8b9b8f2a2e6a68ccd09193e50945bb4ced99863594a128ba499c333046b1942517451be61fe85c10a761ffc37c931e87e3092c1f84ccf833a05b44f44cb7809e4ea2596ccff193e112c5bb4a17a7162cb201fc6150eea42b43c585c10eb200fc06e40e381c6163a060c6f50c2a502450b872301da1aec4da80c08d5f3dbc30a8775215a1e2c2e0875901ba1b5c3ca86b508fe1abc2c9807f02fa083a658c0e70c2a11dc360895b298e12fc22a86d6934333fc64f8b77199231ac22582f306fa2682229c3df07ba2e92063c61508ee1b0422993bc81831bd40b68d2916e2030406388608acb17f426984d503ce16cc2b24b2d965a2c72060c65f0181328e22c84c493230ff43b1899089a30dec4d44185830a0652060c4d10182009a64ec3fb004e24ec64e4ca187f624ec4988c9d827a06e2569c38707022b4a111cff523fe088c9134c9b92761704a704a55a3b2164a062c16f02ce24ec0624a5394a6198a4adc47714a924f649e8c9b1a321d4c682493da78632743a58c96920b18143ca895a839719243d2417b872a24120bac1cb02f60fec0ba94e70371072e513861707f6072c2c7826d16e20f0c23e893b037202a449e46fb8df633d2641cb2f0b462c825b8c5c120792cb6596875315bd1bee96f8ec48dd31bec374802e89a32dc401342b189a20ac2638cadb1cce1312631c2e505b631aa4e2c53b26010c6e000831a8bb302a413684d7136905d60a4817482f702f42ec417582f605d44e24c558cbe14f425995829857149c2928d2697f311fc3ca858e97bb1bbc48e858d0a76194c3be86b50fb52f4629d858c88bb1e4422e429380020a4a366c6cd142d2e6e29a8939136a116cadf4b7192624d422ecc0c30bb12d0e2938cec9653011c12e4b198a761d0228fc51f2b052b1e23b896718ad08f60b8823c951f14ec9e94a898a4a105252fc16f14bd24ee05e893a8b7716ec27446f98df21dea543c6f315192a0623b8af494d7177c5354a7f85f6220a2b5c15703e21e54388856a83e3194c06e86bb03e129e612582e9051529be2ef85e117b929ae2f08d4894cf0e1491048b78a6a17ec45b4a5f82ce009a52ecb2f100a2cc252dcbf5100a2fda52cc93107a929569e0816f1c89294e32f817b138b176449889c494a32bfc526c8091661292e3c587750faa504a510c1bd014a0fcc379878b14422a349eb93c50c8528ce1768a2d882253c2510ca0b037a280c37e8b251736352c5f68c8305b60792505c1d10149280e0ea80a493db424c92380f721f502960de852b0149272636b872290f70ff4138482587fa1bcc133c9ed0f1502966b380a5037a3c241de83d70c021bc43fd87af0dfa2c944308e6b015655fc02893bb024a186413387150a322094391426790f62e6c5f68c830bca099caae487b96e22f4463185e50352099ea108c6e824b133439b887a814b02940ed8b25014a099c50d80d11a22202c0de8d4b173631046b585251e060b8c493886d01ae212c44c88eb021e021c4e48f41140606040948e7b024a282c67086d314ca0dec42c8cb6939327246418a6500421b4c42c8cb706f6527c67042679a22202c05281bd164a099c0ed4a0f945a))) (q (ReplayFast.packedGroup 6 0x266c7b0435d9bb6251c1ae858e8d4f53bc52c44278fde392a13bd0bd14c60a320a9c0c102a60b9c36683ef04ee0f345168023898a09ec0c483ef05ce28b42c78e31084e008a1e6c27b08260b9c12583ef09e20f3435388210dd228945168f8715ae163c00f94ef25ca0f5213bc0c102a60b9c6e3827b0826092c1f78277144a28b40c4856b098a560a13bc153018209ec17386cd07de13c41e68a2d15ae109a0a9c15304ee261c37a872d0d7a375c06083ef1b2614ec0e88bd900f24bda0a9c0c11bae366c4c382770dfa1b3437a81530e221cb407086c30cea15a42938dd9a84e34f26ebc2771b1e03046ec89871bae09da6ecc98704ee1b3437a861502a61c443bf872d0d86376c33a85690c4655cc87080fd1fcd375e37a861503261dfc8da91de95b30844969948684ef03040ea83ef130e28b40e882770d9a18547b0895b1bae4f54a928d9b15b2549c52d8dd91856378a6ebc277130e1b346eb4de3900a34fc64685a70f99376669e808d1bb12b661f786f30f160a4414783c315b210c26eac6dd0f164f349a586711ba9378605a89fc9bbf354c6ba834d174537760b789009bb3322c9ce8ce89baf1cac39485190cde11dc6eac47f0d853386670858e938b139414042c394be2f6213bc27701820fbc289898703a254941618d9b00e24e349d892f70b6a1c6c25f8469030e26ba161c0c104ee261c0e895250a260fbc16184c71e1a1c6c35e846925ee05bc4d742c381821b3413b898703a20b0c34d86c31b7a07549ea42c381821b3413b898707de28b41618513138937464028d5284ef09dc34d89871b8e1b3406083ef0c2a374421881d507860f1c38d91df052219d402786d7019a14ec26a85db16061b0a6e8c27701820fbc4c38a2d073a3d8438d8dd1032651cc0c48131185615a213bc0c107de261c51682769ba7168c3e64277930e0304388827707de1cb4329853b032610c40c383c301e204c448091b5218e025213bc7111ec2261c13b49c59fd2109e0c4858f138a560a13bc6150182371c1f7872d1b56194c13b8fe90a761fb4213818907aa1cf42c64db5910e0fbc6da84309ba336ac1478187143a03c26e4c181030e016452f483d841220f402d83d499db082c676451785ce092c1f785169b8f00cc58789838da6260a41ec2fd041620f26e2c7eb0bfa13d232dc5350cb536f63379468823b0f2408e89309b7703ec87f4db98a760d4a6dbc641260936ce873922701f63fd26d6d249202e03ec87e4d9b83a24752676c79d06e5338629d87a081530934054412f8c2a04ba65bc195120216ca127c3c9049e0dc43cd802e810b11f40424b0388ee2532563c93b035a05de0bb8b028d9b03041f794df0d99145e28b8cb7051913fe27f91a123e6087c92746cd81820fbc4c389d51b363d8435a86bb19da10c41e183c10d9a074430a814901ba1e4429d8b190b1a4f8c0c386f519c236aca398ac69b3703044c38ced0fc61f9497a891d0f2a477c33f80dc90bf51d4148482f8fca3fa40168093214504b60968d9b0a8a151c42f882f2b963fbc11391f89b373f9c914822723e5217e7d4912d044e448a111c2232a8208e442f4d9197ba1f9268cd015212604049234cf387aa15aca77858c99db0e8c0604ce1a7aa549495746e98fda1ba4443445d8ffa11743ef4bdd897e25dc2634b2d936a24e43ef4ac78e6e188c4c7c003131e3fd410e91fe931f08ccae2498785da030239bc737131e261a529ca53158e1cdc596821b1fa215147ed4b2d9f9215147df4ac78466089c8ca918f0a8a4622529d5c914a6263c10e8ffc94a7481c900854523f926864d08a530e6e2b1c10d8fa70a8e3f42563cfbf0a8e3e92529c233044e463c8de918893432684529898f043a3fcc2a38faa94a7480452991249343268488942678baa099a529c54723f926868d98547235925de025958e91cf000c47382350436484a473d26d043e47fa2b0c5d50ad513162898d9a88f7430c2b0418b88f61f8c262818b0b1d1f3630687cd18dd141e97a850690bf08847e9473f888a2f6a39bc98f1fa908967f28fd3044a405a366c1d501811abe9d8867b80f21976240858e8b6b0a4433d828a8b271cdca1b456b8ba61cfc1ea431d804e24ec05442858bc6178463d42678a761cfc27b802e83e326d4a7784f68183186c0608e9d018200fc52840c18c3603040f886fd129507c613381f10eea036c3c587610dae037423f8aa684cf099c0f887750bfa17043c587430de64e1c060861b0876149414284770cba076a142ccf316ee342464f8cf7050a16d4071426783e21bcc1fe8267101607c43ba85fd0f161d0c3799387018210ec5d18d6319c2330464585251b5e02d443682dd082a33a44258bf527f623e2117c3e507c62dd20f8c0c102f7186c4a540c1807e0302071c5e50b42217a060c0e30192031c0608cf70a4e07c40a48d1d02f6327a0f8c0c719ee023429381f101ce50f45ea8c6b18c61f120f8c5fb0a6a18540ce87050d9a367c0c38d2c82f72ddc2f88d191a1255ac4268753050a248c2da862481c70524060817b19fe178429280e3287a2cb45ea8867109a4b8c4918c6f0c4a31ac174871501ce38a4ab540e3833605ec0f880e3029632c437d41f18c2a1e6457a8171073627341368b7108fe1f7c35d873701b9038e0608c9f1a3a34243a983fb0c2a33fc2f0817b0a4a) (q (ReplayFast.packedGroup 6 0x32bc2928e4a9a77107c1d081cd0ece3db447688590c021b4c6e689eb014a182c5ca8b8b1a7636c429280b7106e2dfa6e6c1cd1eda180442c86d311da1d9c1d082dd083e27ac052860b149a34ee6198c3d1b6214944968837184d2936123898690472e9462594511661027604e876d9012323204ecded149a373440481cd07ea28843058023083e37bc2f283dd05f235942ca809d1aaa0c6c6c3409d8dea202404e876b0eba279471780dc813b0e8404e8db119d63d7469f82010702149c8ff42f987421db44118d3b0fbe1f9417c86b50f5137365268dcd1bdb20246614dcd85ba107c6f688091bfe37340e6841f1bfe20246aa80b70a4a091c6f682dd080e37bc6c38a65071e21b4726c84b1c9708cc0874dcd848e0e840e68def016651444c3886d109a1b4c42588991246098c0f482f71aca392c0de860b0b2a260c2938d3f0d8237346d84e4b8742055c7258ed70a4e1b5c9fd871c9bdb0f7c6f64e4b818e34fa724c40908b939069ee91590e4938fe8a78fe894e3000c9ee8a70845708ac8594a2985e60804702815914510c1e1f287e712e60c1a71ec39b032938e671c8fc923ca08ac8ca4bb982162ee271dc017002605fa71cce39043e08dc7ed4e39a43e08748144e079c0e38e411a821b243938e68f182292325381e93b91b7043e4812085ce070216388a703c49d095212ac8024dc1a02e548424b900a97732ee480a4a25976607ac5e147db944a1f6a166c677059a1bfa533d1b9240e087c93c49d78d4600ba1b6c5fd0ee90bee1dc836c826f0bec09b92cc915b091c135c3e704d5206e40d88ad14cd1c662f582f50c3a0cc408f87430e3122c63da91aa9147228c9df478f883e43ac1c68cb880a70ffc30293a500a51d4644e82a48e930b6422e457d873618e4703948e84930ff4124445d87ba37021a8c783070a05642be88b106a10d2e8e192bf0f1d09264eb845c84071e040a8896482430fac3f382f302421d24186875110360d2c12482029c6f51fc65e4e358a66166451e44cb899613a242fc6b50ca6217a4a1ce4312861ad43924161848e05826ccc2e90e2a3662719c2e51d8d0e9e1d388bf1c611bbe35d86ef0e5938c620382d91d8d38be35a8722888310f41c38895088138aea8f919f0e5937066e094249b6b092c20982ed07de1b74379878b0b8e36d49f14e159c2a21d21c7c0b9071e29ca712c5ef01720c145324e23a50e4ac4252901694ff092c20b8a7e9c3b488c91384e120dd386605a80d713bd37364f287229a47303c629898d87b6101c4c64ca58a4a1f324edc2d31a4513de38a89da867b0fe43b38859072a0bd46e6431b8a4a56da0f3c3f30bfa50543ff86eb0dbe1d7c65281e6813b0fd40ce8419072a0bd49a792ed066213dc19e831b0c8a027248ac9151a1d385e2588cf69c2b21344b9833282e72a6c5398ab6813b05cc04e4e0f87620c42705c3032979381e37586df0c8919663f1837106de1ad474445cd8cb20f4c2e64e0188122f8a6ffcc231012312a6fbc7e1127137ce170843c9bdf2ddc4048ba489af135c6114a8b8e262a2a1e2c001078937b61ed8c4a9bd72f544048bf68b9b0e542e64de397ea202c5ea4dd796ee202c5d14dd58e2a4332152c40b04020a92581ca730a4256da4b0cc8b100a3232382c477081e070c0e080d702a2146458189610e09371e5a886a51545366e42b8a73189509ae53980b9103d05861f486d90fce29cc05c886710da09cc0b0889904d50cce1f595af10ae047c0558333294e0a426c9cceb100a33a26b5cc49100a312a692ccc1100a330a559cba3100a2e92437c19710de50fa518c5210a4a2aca4cfc78b215a28c44cf4b098a4214945844cb18a42038a652c6d71515301ea9394cd17cd2d8e76b86d6969f02dca9547c787e61d9c42c83610f8e0e7c1e08dcc965305f40bb866295171adc3954931976e29cc59f492d9b462a8c05c8ac0924f30acaa7431d92620c7237cc5350df1216e17189268ab7010442d435d8c1624b2069c0d30ab50ca61ae8f6086370ca418d4a0d88222832543c7ed16c508be1ec822e94c710246b54a5987fa2a1a412c361104928860118a2087671e4c1d94a558fa63292512c67d151526a61ff8d24925b177c496498787ce301a2e6c3f50b99260e2f28624928f1dcc5b048e98e221e5423f959c907b101c2048bbc9043101c56847058c2a295215ac3f9056a1ffa0f8c79903e11ba61fc87710ff915ae36b88b489db1784424884b11d2249427685b70c49135e4058c48898b55bc63543cd82ae1dac017425589ae0952029c1fd00a6013c12e42e7808a2ca20a4c6151b8a479a060cb4f045e4f2a01fcc210351008e06083ef007e0b9c2098431144a28b41d181890292008c1e6414988260b9c12583ef029215ac20982e704962404ac184c51f0d0f16125883c82a74bc47c341498066260cad0403f829200fc06083ef03a20bb4a5783c110460f1c1e284330746054c65887050d9a2b445718af32a9e0df410091fe8293030401f870302a6297201fc0c105da0fbc0e8803f073a10c40ea83c302921bf436e86f30f160d8406d85bf1d221d8436b895b1ba905260a98a5d029200fe06083ef05da28b437486dd0f1600fca408821078652b2410c43103122dc2374c0c107de0bb4516815303aa2b8c374837d15e51ba65988af316422b8c4d48aa28d9b) (ReplayFast.packedGroup 6 0x206640c89828e7f17ecadf95c109fa14dc1624705892a4a8a2d5c5c1267905e60bc89188b4745dc2bb929a834f0f9c2f281a689d333842c543778d560dda0bdca21072a05ec201809d037a0754ad58b252b262fb475e8875109a13a4a288c4089d32d243528b82872b05ec1ca809d080613a401185a303aa16ac56080230c1a3af443a884d125a366c6e345ab89d2168c0118c21073a3b5c2d581570c1a1a9455180b916622c8430a86d70db2256c2dbc5211615168e27483ed03aa23b44f580230bc2371c2d18ac1189230f42928dd28b4718342f084d90d4a29cc6418867109a4b8c49186250e0a249a274c02309d2075459f8bf715562edc16b8cb289d327ac47681d50046178459f8aab17ea24b44988bb717d2149416b8a4d10da21342d186d311d6248c30a95b50dd218943b086d70b6e256c39f84e8872b0e540bd8403013a008c51981d514572e2c3068b17145630ca519c023073a0754ad58a33184318345598d6b14562972402cd65100a358a602c6d716c52ffe26686150eaa20cc23f82c510c12e364998722872b05ec04e8394960f1ad438f8721160e00ba1cac39517c6008c1ce81d514673b5c45b81570c2a031c51986d72a4a2f7c3aa878708fe0b142804395872a2f8a5b1c7290e561ad41624395ab56296a0bdc0a502f6100c04e839516c627ac6f5802314a21a946ff4b6393d6245667f88091aa9136e2988bd8872b0e540bd84030876008c26b86a51c190e5604e839510162fd21cac09d17a905ee0bd83950d12136c4048d6c89b71a2448a439582f60e5440588091e3635a21cac17b1a1a201478d8d0e82f7136c2018f1b0c3605ec0ab8b63101228846ff8b8d01ae290c38086d7072a3b5a5c6c40f0c1a070c43c88a113362d546754b6382f628845b18f1b1bfe103c30681c310f222844cd8b5519912d8e06b8a3296ab091c16993da959f0b1439148fd8a4e1f320bdcf1b02f520de62485a318791db604f802689b7027478d8dea8807314c47e83a1013a1db41f6883706c210cc1768997004628840ea83c10786100cac982f909b632345de8c5d16ba38140ac8e14906f20dc2d58c80906f300441b8bbd159e18342f18ad11be22134438892312fa2d645aa8c7496b316845c64b5587d6178cad886c10e861dac3ae87f70da62722567c1d516b920de5de8837191928ce1d0815716c6290a41bca330c1a21643b394cd0d121b4cad88836946707545ad85b916b92836206815914c11db63b6880918d51db647e8a0d06c21db2506ca0d11da1db2506c8fd013a28345de876d0c1a0e841fc87670ffe216430086d31b622d7441bcc01190231f463a80b90a43148441b4a0d91fa16e43b6c76d18d123f604e88b9177a258447e88ed1916168c64048fd83aa18341f688ed2b56136c63e8a0d159e1494312892112464b8c42688fc941b136c3068b5d15a214943128923109a29cc6008a331442317420681591312298463b8525159123f647e8a331442381462d48b99916202c63544db8bca177c5aa43ab909a139426d81a9075622e24fcc39302e21e741b986ad0b1d0cf63b68c6a85ef0d8419e409d85ee02740e88c6a91fb2d64a288bfe9033241ca2842f785ee02740e88c9e8f5316744fc4773816a02cc6024631805a332c7f4431b8d9e283217bc09d05ee074418d454d8f062bca18dce0d2616179430d8d1b0636008c51094590b3a252c37e87730f1610ec68487430a4a14cc312892311fa15342228e1686374c2c30d8c23098a2934369894b07f23c243fe931f0dd210ec3b086d70a4a4d7c06b88b485ef074404e930b0bca068c57f82f700460fd41b08a2128b20be468485950c6233fc18d8da68c6318c466483a11eba080461088188cc736243d442f7a6162bfc1d085e5184613141f3824728a202cc526886d109a1b4c44c892304c607a417b8d090cc6216405294591a3a165431286d90a4e33fc40cc81919ed30862939210903320646d84663874204d40b6815713d62fe46108dff1dae00bc123945101660b5c36b886d149a226436982631ca607a41e185430286198a691c5950b3a2e42677c5950b3633ba659c6d9149931b616b8a4c971b149c31248198d821d744f287a710321c8a55ec52728892a1e266875114d250243aa89d30e4d27e62ca8cb2931b0fd417c47518e22133454386d7058a116c55e44b18b3a168c5c64395883e252c1bc8395131a33ac3a888be813b12c404e880b191512c604e84b11207202c66044b1813a107c30d8e9d13f2027463680231442182c20f83f91e12073447684b11bae10ec9d38c2b1206260a636c9f9013a107c1fc8f09039a202ca9c88ed05ba101c26b8dd718da10ec12380b310da14941c78e4d14c931b66b18ba3142631224fcc9f9013b02746368d2306c22b8a691cc6d013a28841b08dcd0bca182c43d86fd196a32bc2ca85252b6e3c0a636cc6d15a231b404e8ae3039a2a8c34488590da62b040108b1698db02746918c53039a2d7420f89eb014a182c3b383a10d1236c4476885918da1b4c6008c7d18ea320405988369a47027469d8d231b9b07345b54d23813a34ec20f8dcd014a182c2f282dd181e5144526884d0da6230449186391a4632d41bc85950c4a149c2928ca7195e1b04a4492f5139137361ee82dd0c2e303c1239451016621b4426884b113223040b482631a46)))) (q (q (ReplayFast.packedGroup 6 0x17f4a0a87ff0da61bac3af824101a22c5c5518ac11a1a2bcc1f18a73048e1b5c43391c712b6362c6f241fd83aa0fcc23d83d303fa28b41768aa306962c8223dc3f30e0617f4a45824107a72cbc1a78af2848328b41688b17154622b456041fd961a2a620a2d58d026e186c3d795ab0de2200474e8aab0c721d0c3b1875902ca2c845518771284a029443392e30386035c36b8a42826f398472f8ad11556103cac68aa32b520f4c09b81bd14421f8497188ab0382070c0a880d703fa09040a28b210b4204c45854241828a18942738b2083fb04c4493414594ba266c579861515a220749f8413794a229741d18301026e188c2ca859b16422c2c05786c115ce4bd436b872b05da0f4447392d1137d04de5688aab14f615b456883d314a22974ad48aa31556103cac6843301a229f431287e125c607040e1815101ae249c05795b1026e1d0c3b88b20826f04dc52e8a5108220e8c685843307c60c0457386450dae1fbc26982410a36146445a85cf0ac6047c0a295a303fa21c44be859112c611ea2c8c51914a229741d187e50e461d0c36986cb0fee376c9ff89ef12ce246a2b1c1950b22158a3f0d5a91546219c3f04a7d954656a4491884d0fc334344fe43d395462b44555840f2b1a297452883a307a6188c53e81bd1336185457987e116425094384886702a24b8c45581c301ae20743ef8b710b1a1754092481d8f0239423f0c12f0fc21fbc49c881c94fb2a8c53e8bdf964237a45984a7d94a22974ad48aa315a22aac207958d08b629ee5148af288b717ec1d184cd082210cc304886109fa02ac5ef957f08b627f443392e30382054468586d70a321c8c34f801929f51826370865714fa18221e9cad11556103cac68a5d14f6347c0de80c70c2a2c2c2d08b210bf604bc1e987ed0ea22ffa68fca5114ba0e8c26695a915460c04439859b16422c2c310936d11de02bc360801901224f2432b820f11cd29ee5288a5d07461334ad48aa306021894530892112460544971884d0386568ca1289fd01ae047c59080ab0bf64d6468f8f311e6649ac0ca86f514f613d4184808a9cc307445284e5f83aa2942420c5ff1081396e2ca8818914731bc06f840f11452d2696e89fc90df091c43748738c1621ca1dac19907692d1e5f387cd0b2a567c3528b469437286c4ae8b489c6b0f8c41d8279162750946144b0d962638d45864e5987de0bb4a574e578566246a72ac2e9260d394e1ec83871e2539461be89bc8e8f0f641c387469c9b0f648674e4b8156148270bc2df017607ac1d7838e9a8337bc22e8bec8af70f842bd4c35a84a27f461a80b91a8137a63a987718b2a271a374c3b91bd10fe61c982f507f21ba43b88e6e94530df45144e1583d62eda707c7e7297937b6123838e9607166c5814a29881e28a2599c1eb1665374e2ca8d2e960717945814dcd9a361e0c6644dc79bda327a132c1e92216517c13249dd874227726e2c7e718d6541466448d791ae2d424a3c5e12a4e251c5f346b98a7a0b0a0c5c6b903152d662ef8b589113105c444438f87ce0e3a262d56d09892d562058b5489df1bb4277426f800209ba594c4191651059620481649b7f0fcc9eb43958ada0e5262ac60d292129fe0cf8a7e87e306741f84c4f8806313a0bdc30102f530961fd88c7037217fc0aa828a82a70f240a9414d813a05325a2c19d18a9256e30a895a956b0ff4a56424f8786093a48bd439122d05a630a8168946328c455a852718491dde2f285e11689141622895a313fa047c05587771b7e19dc28247779b7e42bc29b8776887f10fc0014323a2b21f9212fc3232a32097caeb4323a3ba0c8c9284da7a41208a494647098c1a1c226cdc07b18a5363e1c581eb05c229d20c5c795031535f60c7825c9adb0d1c21a818917f12c561f081eb162935a656b92c89a5b383c13140cf819e028c0a44b879486029227dc14119ea13ec12e4b1586fa52aa0b2c40f18d504de0b28136960f18043788f090ff61c8ca44949707761d6458343b585e60ed470248d783d62daa015c02b11ad2c266ee856493df186c58489ef1629115e04984570ace460c02c4a9f970e2a7a282c505265d159629a85651b89133e2fd819d0c2e05b429a858b27e234b43f784cf0a2135960a085ff279e158c3b4957a9a772b042928c329a472a8c2928b8a9a1f3bcc04e4305848e0c12686c92d162d341e8bc92b90ae64a82509d42515c6284c6074ce1920e27f21a5c92d06962cba659c1eb13b531de1708aa298d326dc368495980a2256262dc38526750dde31d81fb06ee3952620c5b903b51f1e42c87670fca1c843e34c3998722e4a13cc2791d592ba6a918ae893b31b0438a8615018e11dc4ec954c856b18149c386df056905e609f83f703360bd420b81791af930e60ea8d06983730f42ca8c40969f30642ca8c1a94772d3c51d8c388fbb24b4619411787f21d9c3ff85c10ffa1f7472c8116987f0fe45ccc39d27ad12c669184b1173108f63cc823c987330fc5a7c5950b3a30e2446c59d11190c865a783211759314e56b87a50d42131a519cad714661e92610c69f0d851b56a9f86c286570cac36a417382e62c325f6cd09101235925c1c527103109f6360827c94d32cfc555943f176d29362ef8a60903f0f9c40f959890232b5c4084a338d56163a498c4cd14d10ae66c782b92779246667b88091a7d) (q (ReplayFast.packedGroup 6 0xa164058cc9132a3422094c6190fd617f498f87fb076e0eec1de93ff231604a40c080590886132c2ab40b18c36252c78483bd0c02200441581250c32378a050c0b1050a0284381863f0f162884190c74306410ed61768e5907862ad2190cb5d0ee23202050c0b1050a02841f980210602534c63e8c010a4a569a142c0b107e602840108301050a0bb438186dd0c7e1e2c55a85dd0e860f0c2188a210c16008c1d181d1064214941da844b09621f3459f43b590ce2134971892318de2f94312432197161dc46a4428583aa02840688285180e02c41f9830129a600840e883a309b60ed4190845b16662cd41be905488b70b6c1f189fd10ce21b4425889908b61494455810f09ce2e9c0468e510b7a2eaa273c24703d60e3a1dac4db050a0e8c05894cd0142008463780df10ea21341da84e714561a945a082db04020df475844e78896139a1dac0210c1a0a141d180b1299a0fcc18094d301420b441da86cd145614943e28087131d139ea288b1289b70a1405881d10142301ca66841f0042266cac983b506424c641f189fd10da213444c892308b6149431284db0b2a32cc5d844db99662eba22dccb317590ed660383b5145614945a38a1a876b31bc43a884d1c6a30d2142c1d50142034405883f30602534c010845b076a074414283211c2a0b6c829428585b60a121dac021014202c41f9830129a6116c168828503a20ed2142cc6f050a21dc5c588af0a4a178435287cd16822d343da8e50876b0b4421783b488b70e5c51681d105a20ed41428b8b0d4a2d42191c285064617845c543b581a20c8470a905507162cf45f08ded17690c8e1428b8b0a4a1a943e6859d16990a160f28a2a8163075405880a112c200840e88bbd16ba0a14510843318ba381443a884d089631f2142c0b116ba258405083a3050a008418080d1180207aca1f80b3076a21ac0de88a71336317458a837d0e860c8c82a43b5816230040f5802105c202841428961060250fc059886d10d621344258899114e248c0908c750d8256c43a1918314ea417c82e823f0c46043a09bc907024102c60e880a1004202c409b82ed144210cc1d181d5076a2f3416d820106fa47b410794111c06365c99243b598de21d44268a292a4e2dbc6f08cd8826f075401080a1076a0b5c09b81bd01a202c41d1899b0d9a116c5e6832104020df4833445b8d4a28aa1dacbb7028b31bc43a884d2b1628aa09bd52707c2091c09b8b3f06421b6ca1f413784f21a945c540b194b631bc43a884d016235aca2881d5156502c61f782ed144228b45148d92814307540e880a12b56008405881bd144204dc5de8b5d0c1a266c6008c5d28a21034433884d25c6248c0e081c302a2035c0638615148631d43868b5919022e6c9f841379336008409b8b3f16de06642078c6f05e621d45d28e0f16a104de4cd8021026e0512120d43f284a30ea0a2c3e30bca065c102886725c631bc5db8bcd17ee091c0a24205a87e509461e413787c617940cb899b026e2edc5348bcd17ee091c43381458fce471a09bc5fb07c617940108c6f10ea21344b989fd2b46208c055811f25ce1d0c10240b181622d7405880a1004217940a28137190221cc3b885270e8656c463a41458bca028401083ef05da396447786f5078631d414881210156338209bc0b1177a02841d180210bca3004a288867109a4b8c4918e050242317463a8609003102c605095ab004202c45c98137167e3ab443a92e3124204840a288ef16fd05164b995ab174a2d445ca8b7f0bd20b5c45186c1135504dead58b93026e051413c8bf71bd22fa20a2cc3d1bd2312a058c0a101622cfc0a2843314522dba0a2c0212b5602c459f8ead25c6248443a840f03322e945a885e305ae091c090830716fe1b4c00c40b1814200842f280b1026f0fbc1768e5911de1bd41e18291015627f4433884d25c6248c6378bdb0243182c293859b0c4902c61f185e5032e56ac0108137176e312c756840f10ea21dc4268973115e27f4ad180ab016202b40a28c1302b20484102c2050fed05165db85e50142182c22d41378c1609e463686d300322f6c2cd8b82814356ac0108ab312c202840e88a5a814317946378875109a50fca128d6b100a28842f2830118de21d442685051bb2166c47e40218142073409b80a1028a07445518ad10c363a7458b8aff104200840528a2113362b045f5850915e5008658b8aa304822c84a12884d124621ac47f81272b52182c2ca85330ee218942a7874309be1e2c0108ac084832a8c30d8e9d10f618e456086d300432c5c0108afe83fb15345974145826e186c3d795ab0de220045518e9d0c721d0c5908771014a05144cd8af2828b36bc57f40a1826e1fac180861b028a07f474e8aab0f562b44120819b068e50e41ff93871e2e015434286490c7a191c35a8b212a961b4c560824708f6107457983b5014a10d46be9569014253f21dac3e102ca16547028159076a21d45308f471e0a22545f5803b04d111ee1cd83d38c8a1f8a1a5c5b7162d09069b081fd83aa05140fe8137299a09045928a2113362c5c5518b21158215ec5794241826e07f4a6681452b1a2c5c5518b21196216544e38949161507f60ea8137028a2b4455581fd164a103cac68241162e2a8c5978c83164232c43848a3d1616054426d4241826e05145688aab03fa2884592819907e6) (ReplayFast.packedGroup 6 0x24542928002817f186c4a58a51017e246429380028143075403dc02100f60f640508a2105d2107c6f785e50c36252c5288809039608546c340a180f6202420f8a51104621344918def0bca186c4a5802101422464090818a814301ec404841f14a237fc411886d113237bc05980a11c2e245203dc07b026e37bc699861b12962944510802105d2079467f844b042b21344918121146a24620f2c02103970ba44fa413780420fbc1748a2103a228bc5168a5b14ba2acc6c985e5069e38146ba8875109a0d344fe8dd10156268a03dc07b0c36252c01081370317039c0de413780f637bc5288dff28a22134491886d113202cc699861b1296008409089190d82028467f8fc105a207ac61b8d1c814300643698df280f701ec05041298bf626b438a9435099a1cac36986ed216200cc4a784b2814306f401080a101ce2aca050c021037a0284a9380d101ce00841808a5d1ad650fc7a0886d109604a429a89af058605bc2d98456825329740598927288a3762050c2eb0e2a50d4266812f0dda1cac4a790b080f7182c01082eb01420344a93812915662a8c5a88ba51a462e2c51783a3016e0eec38a8f41123e473403d85b3026e166c7148b7e826f1894841904512460c3443e4129aa4e0344305802105d602c40948a2f07761c548e680d7027204dc2cd8e29184e0b849af41399c52249a09bc8190c4a312c5078c32825300841808d6b01661c54395915911b902c63058a5d162e2cc46868ac10db209cc3a195b116062c2a050c02105d602c40508ab28163008417580a10162179401082eb1ad650fc059886d10d621344388899114e248c4be81211bb200642288a8b0da61cfc3a194bb1b1e35d2058c02105d62974050ca2f07460eec38a9435123e47343048b6301de072a010c0a10162288401088b9067a3c5c43d83210f1500860588a210c16008409b82dd02521e2c37987750dfa1d0c9c385dd0bfa04e45ca8d230b2a1894494882d0e8d04e616e87711a92149422580b503ca21345a48be91182035c0ba949f19bd04a6010813701622884050812903162fb42ef8595019204e448a418b87f6262c0e68841122a37ac0558a888253008409b82dd080e02846f7818b025235020c5cdef0bca0b741ec8809122a361c29280b503ca21345a48deb1182035c0ba949f19d504a62f28128826f02c451080a1026e1e2c37987750e864e1c2fe813b96ee1dc468441398a4a1f341834137826e068c05080b11442008468e85e3019233fc292813917da16543e693188273032467f852507f6068c42093190156318c41441378c3602840588a210c1600846f78d33045e04dc67f85250896219c42692e3124631bc09086251bd624642ca8bed1296347463187e70d82112c43688eb1096219c05a819713be043c06b8087293e315c2648cc908f244642218455238e0374275829f0eb61fcc90b4137816202846998def144234746f48bed025302c437a8a210142008410a89310156246409b89fc8163028401080b10252300419e81392ada04ec5ae94390f5e4e1c1a38055190231f436980b7031602944cd959b0881062e292860b0b2a14842768c75021e021c241413b825204e4010956d014230042f2943f109a23040ba8c5d067a02c409d857d133631f464080a50a4a05920bac37b1c9905963058e5a827704e40508129067a02c440095ad0e8632046d7877104d2317209cc0a118d604a60588129014205946ff87af2872008409d83d914d634ec0e68bb702721f341bc8435183504ee05081651bfe04a43d780b1287201541a38021027630645a785a10316305209dc7af182e1494aaa87cd039a2ea205fc6c10c42114409d84bf00ee02fc9b682b128950596123802105ae04a4058816502ea1ebc5659387068e1d8c36986df0d6a0d740e6834728722f8c5f480b7218a226c45e82cf17b6116e23c891686bb0f84352813906f611ec66c417582520284183816500420f840ba4165804204a405081650f5e0d740d1931886bb1a9467f4307839a37aa0b2c0a11a3a04a40d180b102ca4c62142c35d014905962f1824700420b5c050819902ca31bc451887525c61c046e283071242266c36980a50242203c48c41258c020492094c02101421314142812918462d441ec84070bca116c6198d3b089602d40f28b49109a2edc06b88c1084a527c1bd8c1288b7028461180b1100256b43a18c3d1b5e1dc4609826993360292094c2850042028426280b106020f84123845b02522ddc6918b8b0bc202dc3528b3f04d22e542588b6f06f651f4460889511ae098a258c99b293e282c06b860b0b2a204a134c3e10c7215f43698b6f04d20dec44a88c128f904a612383e100420284262812888b70a1401080a1098a02c440094890eb2116c25884cb167d12c601080b101421314142845b10021d643a194892b5a12c4265c82b0dae1afa258cbe90ee220ac36b8b8688b720043ac8f090776522437888a30e025694717802e850b008405084c5060237fc0608def048e04a62f2943f01661b6a058c0a11172028426b861b1296008405887af08761a940e68de2824b186441581248163008405084d71bae02cc12382d707c21794a1f886d1132098c0f4886725c631bc475884b130e1b4c058843b01a214945a4810f01ae021c2f2861b1296378ca4f8129050a346c67484070a11))) (q (ReplayFast.packedGroup 6 0x21e445080df081e0e540bd82d7048e09e415181ff03aa2acc17c8b950b2a051c4f08b6e828f104431d820311c102c60e583ed083e006452e8147073e05ec1ca809d0806182c17c8aab081e30e40588ac1132e10cc17683c107862bcc0ea8aa302b2381443a884d12e60ccc59840b1839629740a3825903aa2a8c0bd80b10032072c52e8147013a2aac12c81d515460f9c0bd83ed072a0be459085330b2a107c61c8403081e182c1cf84cd034e38140e181c115e6035c0a887190c7607ec497856f0106195c4a684fc834f0b4c1238b210a66165452e887510f221dc42688951142209c0d39599023e02ac1328af302b22d541528a0501ae1c0431b426587ce096417a8719224224bc92c82648397072c120c1d1045f00645e241cb803234941d181ef0396303c21982ed144209ec0ea840316d631bc2f292e31242048465380af0d82508c41741cb8032072c0ea8b6a839707bc30680191a4a0e8c2f294510166219c42692e3124631bc201841305d628bc1dc83bb0e2a473406b81c3198610346498e4f037a0b84090935f23a6329c09c80870c42072a0f7c01915c5079e63792e3124218343e68983128e1dda0a5c59d0f521c0c60541378ada186c44640bf8bbe2d7459f8b8b0f9a1a942ca8a2116a101ee5738b2c80431c543788601160e20ac73589b30e45006605f807b00420064412813703ce50e43d78acb270e07343a186d3041a35b45189593186630f46138e4b0295079e010807b0032209405f81371582186c38a8b070eee079c69d8b5118663c0c4268923027607bc305860d014a3bbc5db41ef8c3618940f78c1a83cf2094611418b9562305a09bc02100f6006405f813728721ebc9c381cd0da6079c0c5820d1ada0294117959305c60904138852104d22f6a138c2e317d209a6204844084830b8c7008440845f5554a1e8b4319de189449188951be5062e1a380ab0315085656587430f5e50e405580b7029635220f3d3870da61ebca1c8b212b1a079c055834b041b116c1a341e7868e062e12e89a91e8204f41c1414b84ba35f408f8435050904de010807b0032209405f861b026e03440a581e703162e546918b8b016e424c0ed85951dde0292102c61b16fe081409089251096273a0c5c13703ce052c01080bf0c36514442688c1041a0b8c0ba82150a4a062c10242159dd63362106c021017e186c6848cff0a4a0594102c1ef0149079e010807b003202fc30d813b8c721d9413883bb0276076a0c5c1651c2e35220a5c137154602fc57f8e17162d04ee7a58e751e4d04de010807b0032038e40094890eb219345834019817e01ec00c84d714421e2c37987750e864e1c2fe8dd702761dc44058d6280330064071410d9c1a375c40c860b0c1a02947778de281c702fc706843b0a4a096403d830103d6038c029800281c702fc70682e1087614940108dd728a2385c9af886d01ae212c4e78cf7026e3834292810d01c6545a09bc1eb04b20c041e88002821b383440c945901c71c544474019817e383403d87af1bae514443588a710da226442580b310021d0c37883e104b207ac1708a75070e0c0c18b81271a12006455e8cf6817f008403d8db503aa02fc5a880e3004201ec1f98a2f1b6a56ac05f8c330a4a07543bb82eb01a20c04a6981d1016a112c4268923021a31242d3883703ce309a086d05d0c4a183470a40bf81c6008403d8db52b56075406883f30602534c17580be81c7008403d8db52b56075406883f3060236fca69818f072e28bc58b8aa3158202e4071810d0c4622ca086ca7301c621ac453810d163a2bbc2fe9507162904363e08b1515e5038e05c81eb20b902fe46e818b016e2e2a03dc61b017e252c07186c114a201ec01083010e2a3f0439182e927ba37fc0f580030c46149448a8ef30dda0ae43708deb0a0e029423d8189014205648a940e3817e2464086802100f62fb4071819b0c36252c5288301039a37ac3068b5912424b8c09b83fb029628840f2ce050141052e1258715082e3954503885f0416194c396413780421c5405f8a510a4e0c046ff8e412b4d043601080bf00f62fb40718a510a4e0c0416882e91bfe07ac04681cd1bd618345ac89251096043c4e780ab14e22452071ca510a4e37bc071860b0c1a06f47778dea817f02fc010841303aa28bc1d1813707720eec08681bd1c9e052a0c5c0b311b9052e17584130e2a185448f894315ae1d52086c0bf00420bac51a818b029602fc01082eb145e0eec0ea813700f62e4c4938715239a035c08681bf8c1604846e986248317052c305856d017e008417581d1145e0eec1eb841303aa04dc1d1807b0602072c38a94351f82247c5b191cd0da61ad44e980d71c5a1d543c98d0b0b9226e40a8874303ca06fc59f818b0ee2149c5eb41e5972621d4971884d12e624843fb812104822df20e5c6c109de141a0c5cb3f0316309c0b28bd68317182c2cd80e317062eba086c923124a2134425820516a231dc0868b7e829701ec0ea8bdf154502fe03d880514ba008417581d5156604dca128d6b10da02cc1708899055610f2050ccc9101233aa03dc0a100f6008405f8a2105d2052c30d8a351295052e30d83fb108202f40a5842105d2092c0a0894b0bfe0c0448c8d6504ee166c29b85390ace217c64e90a327c613fc1068652817f02846ff81eb06020f4403d8a51017e) (q (ReplayFast.packedGroup 6 0x149408b80210742028478d87671b6230aa050c02301c6149401081170742149c31180291232245436080c704fa36c43f180a517da4bd44f28781159e1e5c42780a08043045c01480191b8e32bc3d786fd0de22004a4480210eb2048636b8e46822f00a400c861b1296052c78d843a81c7008c31180290c36294474e81ef06c21a2417b85b911da2bcc4f583a1014a045c3c08138804706ec014861b0242038c6208022826f166c69740238242038c78d88ed028a00a400c843b0bc204dc26b80230f161bcc3ba80db274e1d849c385c70f9a056c2014137805204840718f1b087623b40a2860d00321a9405b8403026e4e1c15a86d30e2604fc405840905c6358c440852101ae2fbc69e413f824204dc9c386d301c63c6c4768055028a0ad4014843b016e1834684852119ee1adc23c84be81c704840a2860d005200640a5813f104a02c40718137270e50e43698caf196a02dc290820d194d038e00c802902960484071813e828f00645b5413f803200a40a58121028a100c09f814704b23c5c43d8a2103ce165465a41478032100c09f8029029604840a28147082a053410a8c0e8297240c64f413f828a31bc43a884d02421ebc37e8019016251445b541218052006430d894b1b8e04844ee8bed034e052c0de8a2102a2168448c813707ee04fc4ec4151805200646e3861b1296069c0a2814b037a08f4050840d024224545108dff016e17841d0860d103218945308def124a054409f884b032a021c0bc414b834e00a409089150bc200646e3861b12960e843068173029618946ff892105d24b8c2e681e4834f00a409089150bc200646e3861b129605141d0840302f605cc3e64121805200646e3861b129605141d08121034e37fc0118a2126d6263417481731726173450680a0834f051409080290032371c30d894b0742052c0de8157116e2fb476b864d034e168448c86c1171a1f8a0d3c0290032371c30d894b116e2fb42ef8121047a028420683a10c1a20643128a611bde24940a883f70c0604fc42581950372021c055817985c2043a0a5c0290032371c30d894b028a0e84306856d02e620640a58def08120fdc0bc82f901422fb40ac8a4c82e700a400c8dc70c36252c2cd8595123209f45f6414b8ada051401480191b8e186c4a5860d103237bc1fb817905f2028461c8a0c824300a400c8dc70c36252c306840302f60e5463792e31242052c6ff936b131a37bc0908bec829700a400c8dc702f6100c13c895d1d7237ba0a2c0290c36294474e81ef06c21a2417b85b911da2b04aa58af315462c8420689eb014a16540a241478052006464a86a5180504e62068146826f00a446a41218b2a260a014c029026e0e743e380292b56048409b88ed003204e404e8a6f03aa05ec3058403072a2aac5f28be30a4a2cfc0cb88191306248c5db80b50f161bcc17687430d1a2f3456c8be905b608042998e21075647da09bc241024300a4090839d0f8e04da0a3ce0502b221d44b2884d02e50516306862514c2248c0ac8ae8826f00a4ad5812111da04e40ea839d0032100c1ca817b07e604dc0a280db0f161bcc3ba82ed0ec210c41e18e910ad505165f3832305ae30cc51d8ca4826f048409c839d0052075400c840302f623b41f995ab026e051406d878b0de60bb43b0868d08621b5c1e18ad91d220a720a2c121005204e40ea8aa32b562c5c00c8403081e0e540bd860d158229cc43392e31c0a07040a88af3073a0fcc1fc82f506ed04860148145076a04820a2c1ef005256ac00c812104b236d43ba8a210296100c2ee87cd0a4a32ba090c1d5016207bc01495ab003203445b594510166219c9718c6f08060bac17090750c4641ca058c019181d00a620f801903960fb40588029027205ec1ca809d08060e7452d82f9187205144cb843305da0f0c5e681d5167e051c0908bdb015e1b04ad894230eba00b46f382db04021c94143906482430484491884d10ae2fda0a3c0ab016a0a4437a8be2828b00640e58139013a00a40ea8bb7016200640e58139013a00a459f841f07da0e5452d82f91872100c0bd945118da21343698923024205145ed80af0d8256c43ae8de70e45051600c81cb0272100c12380b105ae02740148b3f01660f9ca28886d1132098c0f48c6d0da60fb41ca8a5b073a104417a861d066206343b586590c8a258c3f7855d06561b3c391413987da2e62014c1d5028a072c058841f07da00641ce93d7072a069c17c8c39080631bc971892102f610cc1768139037e02bc36080190806037c207860d28460b6c0148fe88273051c17681a70866072c00c83ed073a4f5c1ca8139124e02bcad8875d1bcd051e0e581a705da10cc058801907da0e749eb840318de4b8c490817b083e0e5417c8c39024221e445080df11de1bd4668872905b60804a0e4145816200640e583ed073a4f5c2018c6f25c624840bd841f072a069c17c8c390242051c43b8827184e02bc3c08145182605644718c3c828b072c0d380b100320fb41ce93d7080631bc971892102f6107c1ca82f9187204840a38c272b621dac36080af08f605143f786570e461a5c18d41a7828e02c400c81cb07da0e749eb840318de21d44b9884d081e0e540bd860d1ad60bb434684310f46364c0ea83c10786056455985e506660b6c62d8d74828f02c400c81cb07da0e749eb840318de) (ReplayFast.packedGroup 6 0x66c357867b26e602140b88189030210740dc85c507aa1ce43ef40858c2a0fec0cd8b710b1a06e42e9853b1336038a000c17307f6004450180910f322474058800104960ba409e400181620044501817301221e640e683fb0336107410b8133000206240c38167127607c40dc86bb0b860c740f9891a8003006405880910022280c0b98799039a107409981cb042e075c062813f123a1e443ca8781010a06b41bc88450fae064c3ea93e101ba06fc00081f317e6054c0658e390fe60782000c0191776231c3c083fb03360474231868300020f541788bf30032054c06583df084a22fc4558c892442339a065c0190196321a0dfc01918ca326468a8bd3198e340c10080df0ea6435a0d6c019016202440088a0302e61e640e6841d0266072c10b81d7027e1e443ca8085032a560c06e86bb283646d419690b682a7006406f8c888163004450184810022280c0b780f0812300445018091027e054c17480b1030e059c49d8daa82a700640eb8011140605cc042809102a604fc0e683fb083a06b40c481870302059c49d81b90b860c7400a941b27c24c943ef83fb1082059c0cd8739142a09bc6e441ad8022280c04880b18c2a02c20a9c1710f6e2bd46fc80b081230044501816f0cb902160b983fb0022280c042824b037e1e6404882e9123a04f65468023051a030c0d6813d02ce506209ec2e90782054a048c24b002611f40488c7105d224741464085839a0044501817307f6066c042813d02e2061c0c08167083a24ec0dc85c3063a06fc2c381f10d76328a09ec011140605cc0e68085037e1e6420e81cb17b104ce1fd819b027a04cc0e085d70d4d072e1fd85c10a7a32842b041bf802206fc50141c1827a04cc18e408582de02443668084816316341368b710a7a02c20dfc24307f64f4c6bf8d29193503160e68011140605cc30280c5120a26442c781bf038212040e1c7451a5232720e0c605132224141fd841d0c2a2fe4133858c837f163c1cd87b701061ab46948ac7049e4ffc64e41a79c3600ba0b9c1d71e2e252a065c019197633941ec83a6817f26bc37d40118032014c0eb8011027d014e0eb805281431efc9624053829a075400c81170272014c0e68bf319ce0b9406540538032069c09c80bf0ada07341cd81172a222fcc30780530842311c1c381eb1ca622fc971897101ae543c001808b01fa3ef2029c019017e04e40298117039a54446a880a1188e0b8c36c8172834f014c3f8894a82f70f942f686d913820ec40e341798e8636c204ec6b508f5014e00c8053027235cc0e68019017e2cac302951117e6027467388e50eea311a04ec0191656027462382e30f5e4e1c6a886d302e702dc220409d8c0a264404e4053839a006478f80bf0ada066c08b81731ae2345c6b98bf3188e0e241ec951107fe014c30782e3069e28e467388bf11824b8c44a897101ae1c540f58003011603e407e82631f7a09144ab4173803202fc1fd824b1ae62b2c37989e6817f075c05f4165900e330205fc019017e0534008811682b700644ff415182963a720a6c0191979052e00c8010828f00640088aa9164e262457640bf839a02fa0a2c8071ac502fe0eb80bf023300645f940bf83ae006464480bf027e04641f28387026d04fe0eb8116821b0064086413b80324ce209cc0191a2d04660eb80190272046405f8c8717761ebc9c38f1718f21b4c5fe80b705c6110209cc0190232075c566411983ae046209bc2dd080e387c7564119817e045c00c8bf3080e3ab497188bf1ca5045e00c8b2a821b07ac60840ef912a382a071c1192b0d02fe00c81d703aa345a058cc9d002a0c72050c3fb03361d1438a82e90496105c5038e5504160f14329828c813b1d14302824b07f6066c20b8a7f140e220c64e864d041203bc4c2402982d64fb2011c3fb12764bea010cae1195a3c0c5b44019805202840588f1b11da0064010809d017e008c3b38859074227ac3698db1014a182c07187dd186630f42908c2681c702fc05080b11e36008c0718767074236c4493802913d6029400c88ed17ce04341028b8a821b182c0b281371031008e05880e3017e008c40580a10032008404e841b11da00a408b8d631bae135c292816510b6356405240bf839a0082011c0a101620064010809d0052308c011802916ee0284058876711da3c6c0718029074227ac6d880a528b22d0c677881880470284058801900420274014802309ad02763c586f307e20ba49f9402381c6045c2928029014202c447680210032043477793a6804302840588f1b11da038c01080290272202c5fa8be317d20d842dc89eb0a4a2edc0118b3e8033028405888ed1e36038c0108019013a05ec305813b10162fd45f18be906c216e42928595017e20645db413b8032027409cc02100522f52058c139039a038c0a280190052052c0508139013a2094058841b0c36051c09f8caf0a4a216c06b80d5014a059409d8cb4828b006409c809d014200a40a58825027e07340a380e301623254292861b1dde04ec0528165192d04fe00c8d0f0273008411740e3814200a430d8e9d03de0d8434485b90ece216447686d316420e844f58db1014a182c686834a8143006401480211bd602746e3861b12962944050891513ba14945f681cd1ede3bbc6f780231bfd028601480190042343c6f5402382ca0292010c02301c6))))) (q (q (q (ReplayFast.packedGroup 6 0x12c4249901e898b000caba94db1fa512c624d84a70952124480744a7895a12ac382449b9b82548425784992539120e4ce926888fb15c42b9918088f3138c26f906920ae086c83e445ba4c249bc270908688af1d4c71c4455a67e118c4648d5688a3101471944418bd6148c22280b50b76154a21dc0510a590ab615695c31fcd0ab615684a5093248ca21bd4c5086e48fc2579240886f126424d924e886b37346884433829609da190c32106fa09ea1e7c2eb03c10ef6436886b1132229c696405b925a02cc5c5403d807a016c1e783bd00661b4c49b4421833e173c2ea81a1004e297c03e858a813b10cc09c409187fa1bcc85687fd0eb20374323809c803302440a8801881230e540a58090883719cc33c872c865714d465b41c7853a071c30f832a83f307e48014415923a2f44329440d8a261caa11ec23d13350a56356829486b71f441ad440384c22712073c95501ce376a00cc0190f1d0ffe00c89c28543006415043fb803219521fcc01928350fde00c94ea87e30064a5f43ed8032524a1f3c01927c10c7e00c831e87bf0064713435b80320d6a1ebc01915d90f1600c8acc878300645fe43b58032321a1d5c0191add0e9e00c8d4e873f00645cf439580322be21c4c0191a990e0e00c8b1086ff0064406437b803216a21bbc0190b590d7600c852e869700642d7433d80323162199c01916d90cc600c8c90865b0064669432b80323332191c019198d0c8600c8ce2863b0064673431b803234aa18bc01916350c1e00c8d4285f3006466d42f18032340a173c01918fd0b5e00c8d5a85ab00646af42cf80322e5a161c0191acd0ae600c8b3a856b00645e542b180322f0a155c01915510a9600c8d14853f006467d429d803233c2149c0191a250a4600c8c08850f0064654428580322b7213ec019193109ee00c8cb884f3006465d427780322aea138c019182109be00c8c4484d300645d94267803230b2132c0191839097600c8c42849f00645b9424380322e82120c01916f508be00c8b84842f00645b2421580322e3a106c0191739082600c8a9c840b0064294420380322c9a0ffc01918f107ee00c8b5683e7006463241f1803232120f7c01917e1079e00c8d5083cb00646b841e1803232220e5c0191609071e00c8c72838713a43888e4483832dd405a8cfc837f08d411491948373487c8f2821b24f106c63bc8b18835f027ca4c41ad8c9a26dc165419b8fda1fbc01741738ae60292014c6450051052600c8d731742339c65e84d11abd050600c8d7119ce0dfc65e412d848e3892085c01903ae2cac0eb8139027e180c09180111406066c0a48019039a075ca88812d027e00445018123000204f40858a390266273435d81408217006406384cd0c06075c460897302a632f46af8d390ea617a436988612a5a06c40288a150f0e1aec085816783261f920a9c0191ae504fe09180111406066c09f85ff02933b142138df6827f075c08b8019027e04b40eb80010292307464c8d0319e2345467d8753016e1b645759197059d052600c813f025a07340eb80111406048c0008c0d2a2204f41718149139a04cc21288c112e6006465e8d731aa2357c3a98aea82930b8c35d814102661094462884b003235444e78d3882831e641cd81711336105c3ef8d0b0ef904fe091801114061b0423b8c570326364209ec019188d04ce00c8e36825b00445018d6d0247075c02a40bf8e36360a02ac94b00aa06240088a031afa4e1c0918cf509f6014405f412395964e1c33b805507fe18140c480111406066ca2991570245042e085812d205212a480d412d895e12ac95e410ba0464b0c25692b6819f2ee408580cf1c46128494640cf895a557a061c0191a2632643a78d0280ab252c0488055031a09741738acb270e19dc00086050022280c0cd87af019d015656593870cee00445018055025a060412e870b19ea514c361938704ba1c2c061412da70e1b7c565867707fe18140088a03033606540a094530247048c13681488187030c0624055a70e1b7c1ff86050022280c02a86b7065e048c547411d9fbe489c081906e80ab4e1c36f87af07fe004450190d5099224fc02a40e381fa436a065c019183a07ac64c40238046006432740c980322892061cbb9021649cc253925c817b0064a6540b1803230741708af8812300643c78d1307163262042cdb301fe041c7ca402380322be455d82d5159900060ea8011140605cc1fd819b00020214011891d05d22a3444381b3018602f452f86150b0a15fca064023810a092c00081d70022280c0b983fb0cf6024406482e9016204fc0658189030e06040b3893b0046210453c85b50372309436985c10b7e17742c4801903d20ba433d824b0e2a11fc06e941b0f4a390c1e087410e86038c172812d1c3a350a071c0191932345466383e505e6071a065c011140619ec5b881c281630fec1cd8171158e105c6768d0b086d02460088a03000219ec04286050385021600081cd02e60fec0088a030336549489b80850f32107448e809102de42fc9d882930d4d024600c8011140605cc042879903ae00040cd83fb039a44dc20e81f128361aec064891d29de549405f809108c647540588195035e031414d857f2bc23bb2062c0191a7102c635d87d50e5a09bc341409197b211dc62b938d0ac1021600081cd226e0044501817307f6) (q (ReplayFast.packedGroup 6 0x54608580ed01de385c0f582e307c2136412c80d1016e10f413186d3075e0ec472988c1114a0c4453a816d042a17f40a8416d8a96152482e892f211903be085824f01de552444d40ef84b2042c05880cb016e03b412785ef01de049c17883e1087a098c61b86d307620a942fe83e102a20c4c0b1d549115105463a187fa81df0f841de81aa81db03b40a5810b1dd60fe2076c4d904b2052c08580d107f202dc1f382ef01de373c6e5815104fa101c0ed86e701d9054612c82ef09b203441bc80b711ba332c8ac8e3e81df313c1c381f281db02dc12380ed04fa085c1ed85ef071e08cc54140ed848e02dc0778849113e3d3a074c14b0215035606a83830172082206ac0b7016608ba02dc25900b63432061cbdd14d903062f984f4813733dc048cd3f100e34f202bc139080e078202ac6b50d76066a011c7e702a5001e0e9802303a2001c04d80550486015c04d81d1000e0064777816d0c2e067408b81e50182201c29a927b02a6377423f856480f726541734057a93e0744003809b00aa05b430b819d052649ec23f807a8047074409c80230122026c0e880070032015c777816d0c2e3a7406093f124f6196c2b393b90a2634da048c1d1000e026c02a82428047072407680e903a2001c04d8055031e16cc01180d50525008e0e880070136006407480ed0b66252c06b80551dde05b40a881f304fa093c06182f1293650940488867004622744fb415183a2001c04d805501ab090c0e88007013603a407685b31d3a006477780c187ba07840a682d505ba101ca50409b800e07440a8405783a6185c0e8816d000e058c0608057293e026c23f80d5076e01440ce81c700f701ec4a541c792962beca8f84610cfa36dc5b8880281832f6422c853b0dae360a02bc61703a205b400380570136144c2858249038e030214ec2431e06079a149c27d049e0c8c1788995052507fe26d8332838f19e49a940c18c2e05b4003809b08fe058c028819b08c203045b893d10a0614ec16240c1800e07440e3409ba4f6163c2748db70d461d54230405782da058c02b809b000e3bbc0e8861707260ca40c281ff2b0649ec2c785c10a761e74060951f08c219f44a5880307fa0bbc8cf89f28183117c3bd894b01821fea0ffc16300a2001c23f8513288e0a740ff853b05420b142d542a1aa3e1c8a14ec00703a20926667894a83ff185c0b6858d000e511c289847f03fe19e43914237850e049c18341ff83a2001c0cd8461038f08dc4a541638136001c0b681c701d2197c29e86b92b0611fc0b1818f1651058e513940302c5071e003816d03a2185ca4f80d5076e0f1c09881c68137001c0b68169013611dc5ec858f0b82174c29d8b45293e4c0428f409b83a2001c0e9816d02d2185c04d949f01aa0edc1e381c7838e4fc40978db708c9071e22a894a82c7289c0b18db70f0d026e0e8800703a605b40b480e90cbe14f451395830a26026c195812112961fac11b409b82da05a432f853d2b0611fc5138007031a25fc04d87a0830b0f9c1ca82d9078904962bc812482fb0a7c0ff8e5d0659031ea4c818481831bdc372407b8a6a2c22003ceef1336074c150814b039a05f40b68bf91dde074430b819d018e001c26793f10f222b9c03d80dd084e008c06085dd048604f40a5943f10da213444c88c1038e07cc14f89d10549071e1ef8133084905a6025940a82434724231804b0329031e0be80c703a60a840a5816d17f23bbc0e881c702d2133409082490a0e19f41fc80c5053a496c92e84a924bd0a7614e926b093e49ca14ec4a3093a49b2124c617033a1aec52a8b71297104863ef87e50f2224cc35d80dd0241071e0be80c703a60a840a581cd02da2fe477781d1033a0c6c35d919f0d9a0fe41f3819b0492181c14e87430fbe1e444da80dd09a60bbc28881c72446489491442499dde074c0e882a106360f9c0a583f9039a05f40b68bf906861f7c124879101a24564177832f1c1241bc5a880b504cd0d0e77781d303a20a841f3814b039a1b3435d817d02da2fe43ac87d301ba04e417783df068613aa18dc17d018e0a840e681d302da2fe40e892f50fca0c6c197876313910c6e3f28743053b090c16a814b053a052413e429d82965094093886d10d623ac47f8149053a110414f40c78d8211dc0638d908543074c08b417d831e064c0e6817d02da074c6bf861727e23bbc19483a10736074422583df05420a141e282090e920c5a150c39b02fa05b40e98eef03a20e84194861727e235fc0e68193031e112c1ef83e709d60a842738c4f03f6117417342a18542090422e831a89d70ccc198845d05f1139e046818f032605f49e8853b0ba605b41368b711dde0ca41d08bf903a2185c0ce82012a2a3e9c7ea8fdd05de037452586bb1fae00dc3ed8fd0889707cc1ca827d049e0c8c14e82f1040202340938fa682fb3bbc19483a107360de40e887810fae074c0c9817d07ce3b9c22581f306460a741008f5488970ca41cd837903c23b9c225831c89b73c0c196444b8402112c7aa82a0889726f4461874682fb0e5414283c507ae0f6471888c3137902461ca814b04fa05f447c819d0af227a414f82f10896049c43588ff01220a4c0618555053a1be45ec44d782ae0e8476b80dc846f067426686010a221e9a115c22b1f3e434c10e90c0845708ac7c8821f1f1d08ae11b822a8997) (ReplayFast.packedGroup 6 0x1aec35a802f03960bbc0d189b70bee1b442e5862683971aec35a81b1005e058c07a94152b6a0bac21483990b861f4c32c83c90da106c63ac83b30b821fea0d1c2ef082e094c36885c30ff64c7c3ec87d307720dc40b581da82c703d439440cb81a2045c05880ca81eb1fc4295800105ee068c35a871f068e534407a899f02c503d60d187f10a5600044008f090fb203d43e983b9076e19620b1c1170162456406880cb8492058c829839b01960e1c83741a38fe214ac000839b0fca4bd43b186d681eb1d8c07a401998ea3c0c42688c110ce4b8c1ee8409083e0b747568425014a00641b5809a830b1194ad9846282fb03446d5417587e628b2076c0ed04f1054e0a581168253045c0ea815307de0bb451681d10252079451781e082a70fbc1768a2d02a60c720b2c64701b9054e1f782ed145a074409482970296054c41f8ad9041e1bd46cb828b078639640f2415387de0bb451681d10252079410082db05da052c1d191ed06fa0532099c11700021fc40a5824303a204e40998149139604f40a98f6f03c1054e12181170272272c09e82dd02ea230442688571bea0a720a0c7ab025200043f881d1129504a61218119063a0fc41fb87ab022e052c00087f1029a252c0a0834f05e61d341618153023e1d344ca82d507d61f9c08b87ab029604a409781e7016a0d340b0827310ce21ac09e86d3238e229c1f782ed048a0592097c535025e232c73c41298a6a07841e787150252045c0f380b504e61b4c36c813d0a2e13c20b2c28d03d24eca0a9c3e3062905161d08ed681d3509498185e880f702ec03d87531ae901ee03d893d028a358205dccbf00f6059449e407b83b20ffa01bc6410a761b0c4da827e803f05c43cd82fd27e206c2000c153017603a40a5801f07fa1bcc000803705da1c0c36e8db52b6a074455a8ad90b8209141e18e590862063c0c9818902fa06140d183e300f60cc414382b1040202d406f906527aa43220d1c33303f6083410a82b92a2a0d441208bd9059d06160be83f7030a0ccc10b81fb041a080420582f31d1a47cc3da881a830b05f403d818506620cb417c82b5016a049c06f903f27aa429a0c2c201224608dc1008e8d07ee02d441d906510ce4f149ea91c701a6037c158417d82fa0b6c03dc33d03e201ec627417d85b607ea01bc0bb02a603a40a5801f000202f401b82d1030a092c55a40bd817a09f41ee8216817b0f641f1824e806f02ec0a980e90296007c0008037065a0a7c1178287080a11741b68306806f02ec07481530296007c0008037066209f410b8f0310d2114201bc0bb02a603a400f814b000200dc174817d017a090a0bec32303fe0cf442688c10e8d02f641d884d1182114409c40378176054c074814b07f2007c00086f3017a0a3c52c80371cce20fc0d1922d244613940be41a3933e0e9205ec3f90de60ff46cb80bd0c860a34107824d29324b243c5889114ad02f61fe804f2a0500de379828f20de399c1d29071215a1e2c88687d90faa40fc83b907b006e41d200fc14b003e072c08583f9016202f40b180d10492068c46e8ccb22b207dca7a41cb827a052c00f81d5049203441f994d311ba053200fc2d1029604ec00f814b017a0fe40d180b703cd068e132826716a20fb42c14163850e02dc148401f829604ec3f583f305d60f3ca69950d03a210bc2148163041e084400e801f0c92191c12b416384920344168816320a20804199832d1bda09c20b1c0c901be04341009067205e08cc11a83852a4a3ddc83683210d823b8a09dc1d502150436086833081d3054c05d95ab01d202ec0a9813b2b56076a09dd5ab0296042c1fc816302761bf405880bd07da1094460884d03e504eead5814b07f256b400383a502761e8c2bc80b124623bcc1774163ab5604e205ec0bd049e0f8c13e415b841a0e2413d825d0bde0c120a3c15b04f1036e0e881ee8177054c1eb80bb02c618fc176870304120c5c06d8285132a267c10140db8e060c5c3c586f30dba0bb431f81d12b560fcc1b0839d01b61d840a38431164a0f0c06e86d71d2211fc9a54163ab5609dc0b18c3f03aa0e7410480d101aa074415588ed062e17ac1e282472b560e0c1eb82d3040229cc40f88670da64b8c42c8e0504062c941c28f6120cd058e13b95ab07060fcc1eb828503aa0f8410480d101aa534c1be81eb0af6415418b83a30bfa080c3ff874302c64eca05dce9d072a0f5c1c08395034602ec10441a38b72042a05dc1a303960a1405d878b10f61d0c6d7831681770bcc05d95ad1002535c18b40bb84ee101405d838283970d84219876711da1a241d08db1062e0e0c06880d52a86072c222907c81630b9405842499b46035413341f38486284c16a41c9829605b20e3c2e9266106ae17983f9261905ee00381da82db042c0ed4151893612c425384cb201903be320864a81db0e2c1d540b7829a05ec08580ef1c2e07ac17180b7186e05441cf40b7821603b40778e1703d60f8444b88950356229c4608215016e071c18840b783d6136412c80d1016e05b20bdc10b01da03bc70b81eb05c60f840bd839f02a2225c44a88a7118207220d5c8951182225c45380ed01de07ac1f081ab03930c4c0e3c3ad147106ae44a88c111364b8408580ed01de385c0f583e109b2096406880b7035608341e89055073611440ff41ab83d609641e887c120b9))) (q (ReplayFast.packedGroup 6 0xc6a123c063233a12dc8cd91a12222151c4b191a91602234c9a287c10585018e8d082852342091c031857305724522031c06305da091c13482b990ca4614113831e84d309a4123846b057246a40ec80a50c220dac93d8a548573018c8d082b923321f2415642b980c60ae218fc18923310c6e173856d12c50c660f8844685d7060488842b183124522134c06304d246648d087cf055909a612382692336018c8d082ed0fae0bac2a082b085db46848d194f30d160b9c9c782be85d7468420d826723521f04156c2ad05cd0ae68d082b90a92063c88842b9a3420ac617982ad92164de415642678e6a099a123d1a1048e46aa151c54516024c44161426988d6021c22184c084cf054c3bd42478f6a0fea10ec187229107de3488699234e03848c241f584ce201c61885f710a6099a0f7c96d03de499c2bb927483df15cc2414147828e056e0ec8116828f076406dc147060204ec06d8147079e07bc1f281f502b6090a0fac2ed027907be176814702c307ac09e415b8166276c7508df0828f054c0a640db82b656ac0a382ed02b656ac13783e103d60f3c180816113b6226c970889325c607bc1cf95990b623af406d41ef860204ea0b0c0b302760e7a0adc1d103b20874176831903aa368c06882eb05a20f3c18f8153085e07d482a8dc303ee3dd482e87cf02b600a4123902d01be0ae413482b102c207ba123c2eb23aa1b04057905f25a228fa0fbd055000608fc11380fd20be4144abc902c83eb0bac17681d501a20c646d183cf02a610bc216831f229e07d48ac91831996534ca9281f7011a3ddc7bd82291f0907de01181d502a60f3c17683191b46034416895b103ee05341c5815a843b0764176831903aa0b441e7814b0192103c06f831b043a04f412381eb0546085ca91889e86370f3c176814b0192037c0ea83191b460b440848849109a090c539813c863307640f34317861602ea18ac7e50fc60c14395431384823fda188c3eb07d22d42183c3191ccd0c1639a89d6833f06840cf896685fb1f5c5b8418580960612005c04b08c617cc00542f9a52e0904961429f98c20b6c57b427b824e0a7c13d42f7890e1aca179c48706f50b9e243837685c7121c1ae42dd890e1132169c48708910b3e243937a8587121c1a542bf890e11ca15ac48708d90ab6243846e840b121c1024019894a0062155c4a30031023604680188543148c00c429f8b4a006214ec4a100310a6e24f8018852712ac00c428d8b3e0062145c59700310a1624c801884fb125c00c4277892a0062138c493003109ae248801884cb123c00c4263891a006212ec48b0031095e244801884ab12bc00c4253895a00620fdc4a9003105860cb816083f307ec0fc405b925a016a0e0c1c115f9009601286b880a70c04029424f800e256a126c19b0e75092e6a988071aa9091600c82ad233e10da120c49d003108de30a92d5090203ce38b825501e508be3c88bd083f711f48bd8577258907e68ba92a30aea4ab2071c2bf06ce4462042c0851b66038c7ef41b381fe3e3208ec11d03f654d20d1c1b301a106466d58f811a32068c00c8e2b0322400406789d303ae032c2d285470a8a2a7c7d7901b03021f4c0f4405b80b630ca0d1c14b027609220c8c48702a2467c15681f9032254f468c413f827e068a0fbd32b03ee3b7c81942159f523ebc07f8f8a84230b841728c16819f033c2648018841f138c769420d8bee054a061c6c1018507f60fe8b2484131bb4162819b299108066dc82c483ff2cc4597880715fd07ee0838101210107de07e80f91ef5054626381510031031622d907d09be420204dc4c305360062048c445003307fc67b809b0032024204dc52b018900660148d3f018a006430891171a4e2c2c04d8c75064a189c69785f916fe3c0c436889913a2309c47480291a7e006404d899b09ae33442688ca68137031404d852b1a7d026e04d80c506aa006204dc209081208040fd8b7f0fe200642b68259083e349c53980b90db22134139809b11821d0c58581f706f21f7c1c095c68417250419a4209818a074c5ed420394ca0ebc135420184022f6c00c8c2708122c2c062841f2626026c4d38d9903ae34bc0ab8b7f194e0b9422e420183a60312050c2010f821eb4050420184024b3c3da92c284031ecc3e592ca838f1f7c2c987e2803303140e981ff19ee2f6c2048201161634d40fd8b7f003207ec5bf83dd1a7a03141c6809105ca4c4c4008f1b084a309c3a18ca7118202cc0f58895114a29d200cc3dd1a7a102469380191076219c97187151c0a25ec66880d7082e071c5048c26840307fc67b8d3500222c2c5bf8bdb081203141008bfb1a4d08060148d3f0c1e03141a6886725c6184c429897b1d7a170c06b8e1118e907fe0ec80c483f7075c06241f79472309a0f9c4610f0e256488b41f18b823fea0f4c6111255072e4298a491a6106c654b82df03d61e320d1ca931b462d820b1c127027f1dcc55740298fe200a4295800081eb3f742ba8fb28197368c5c080b3185100a607a86df0dd611ec01485f701ea1ad41978ffb076500a6014839901ea1bac36f864528ae5342014c02901ea1bc417b813e8053076c17b80f50de61bc41cd86df0dd610640b580291a160cbc10593dd05de032a07ac39b01ea058c85681b10eea170c70d802f0d6a0f4a0b1c0f50e4606c40b1938701ea) (q (ReplayFast.packedGroup 6 0x54bc120936e82232fec0304103808a3b8a051c06103ae028c02280951b2e01dc4b540cd819a040c87e826b21ed040e0fd827d21e5033687d90f504e2440a051c0610106075c01d810301fe03ec1688d9d1b3e2fec05190011baa2a9406f89a7009a02441728c5e8147365c0288359019a017405180c082070184081810701cf43ec00c825521de039c87e410380c23e747cd824103f63e5c7cf80e780a2269ca9d40e3a06a40e4155903a8163422c84a82ab2125020e0ec806081030b6c17083c080c3018409482e1027900460088a0280c71de41688085084624f4031901b01fe3e8a031c1071b75017e02f82e505c2018c040874f2626300a040d313183d018e17082e526263062030c03b0391017e172893c80bb184c02e932720910176309877f1bf64e42026c2e5053d00ee0e981d107ce074c0e88f6f016100e61728cc4801f003c01d80470ce6253c02e82931b1a017c026803880bf01741498d8d008e19cc007805f007501760238673001e00ec760805d00bf254c009878708ca1ca42878a8680bb003c01d805d0073011c01c83250c22445c8cf40398072144c394405d9d82011c339894f009b01444848786801f00ec34f866f001e1b0a023c047052609047f040479fca006491a401b963a35846a28b9105422862007c009001e00ec34f87d70fb2011c7f28ff11fde09047f0801b0e161cc4335866f129e1b4c019869f009a014c01c871b0a163fb430a868f0402210c3c2919f1f52257c2a0830f25d5011e337894f0da600cc34f82930032493491a870b008e013430a8201233e039c2b44053864a07c430883532a3d01364e98dab1649011e2b685752b02458200dc56d0aea56047da400f8036003a01dc03b1fca0a1491e403b84d60a4c7f140399b56045a007c193001e4f6434e8039050a1ed49224039801e4f6434e87b51fe1003e0078673067e00e41428fef0f623fc201cd2430f62491200dc7ab0d3e511c9ec8193001f003c00c87c12475003e3e08fee801346840138fbb00121eac0078255050a00648d1919d288e466a007c009234222c400491a126e2009c7dd8063001e468c0048247004e3eec8d084b72336006c8d48b010a8a234c9a282f28037003c8d184b7003600d452a836b12c500d62f9896328c20dac1938a228037003c8d1869d0e6a19c401780271f7612dc8cd80390012091c3d591a104ce1504179890d263a0b7433391a502a61b7c511400f80121ac4a794009804e3eec0079199001208fc8d14009801e46640138fbb0012452402f91a1003646ac56283fb068a467410282e7096e242c489919b0006022441c8039044e2a140af9309230a4444088810301fa020c82990b5009a1db200dc00f2332009c7dd91a1044e461400d8285003246748cd95bb288d006e0138fbb001e466411391850d3a468400489fb1cc600d400d84b715ae376c8cd800306d200e415191a90ce21cd44db81ad102a150401d84d909c2414c9f28194806b46840138fbb0fa646a4151811b2335006e8d080271f7600248a4805f233a15cc156400f804e3eec8d081b7001245240c791110226009c7dd8035008e46748d0800f096e466c00182a30a8e0b0c01d890d121e137c270934d130204ac139837e801f009c023919d00124524007831b1589003e0138fbb031e4444023919d001245248d082e712160224a42833b1ad100260138fbb00c6009c7dd821d2336000c00490530206138408b9341162d00268d080271f7608748cd8019001e468c001808100720a340fb82c3121a242c98e934d128a2c0416e91a90c5618a433391a5001203f485a81c52762144c14b8707234d002634f8081004e3eec01c91a1003227ec73193090012017403090b5230a038c00d8e2d26ba44440b883630576236408b8b2507aa0c0402981d90ff20a2420041f783ee4682146d1a1004e3eec10e919b003220d49a281f70585087600791a3004e3eec08d8205804e3eec8d081b78526000a08dc4b700c7018c8ce400f804e3eec8d086b1259208fc43291992356003c1fd919c808f009c0318fba804f09a408d84b9233a12f48d1868b004e46840db91990fa2011a0dbc2b104d2046c25c919d097a009c03682ec823709a408d81b7097653ca0dbc11b233a06dc8d086950d3246ac8c2896926e107de2a382ea836f46740fb88df268a466c013826923420b8c2a382f28237466c01382692342046c8ce81b7008f07dc02388de83ef009c15a8268836f09a48cd811b233a061c0fb81310115046e13484bb234646840c6819322220d6c8cc4047a68a0b9a01dc2c326220b4a013c28d0ada022c038800304d246844fd8e63043a467425d84b90a26468c8cd91a70fa219841ad868700760bdc8889053126a011c04f88f5004e046c2598205036e1364a4c421d843a4682134d1a104d24674135800284d309a4001428d83264662134d1a113f6398c12081fb23361e248d14247a9e6468414682470976467410ec5730439091e8d0824723562b143de831f2291091e8d0828d05723eec031919d096e466c2b68269048d0ae68d091a30f7246ac8d18fbb05723eec031919d063712d496442e3831a444215cc23f233109a68d08019000615b413484d909c2414c4b191a91602234447a82e301fa4f9485a4269a34200640018039040a23cc47b931d268a2c0416991a90b32) (ReplayFast.packedGroup 6 0x5d2029c117028e0354068805280cf00248ac8ccb230650a47f7823f24ad014e1d1812902a6014402981530252456400486bb0d6a01441d1906f03aa00a4046821b1ef241940c6818700ea1e7cade9075207e25bc2088d0b061241c40d68c05050e085c13c82411c31014e83b906f047e18c411a8f792baa0022028c0290d820144ad880af0e561b24277830480a31b041d195b10e5a1b2418a8ae70599013e9ee918319963faa026c6c7140100ee32981a680730b841728c22806f341c2d185750ae245ca01ac03705a200ec030804d006a00e45569525009e1b0471486ef10a64eb4a7f404f8c261e8c6db84770842093c0e1850d0d461c3412693ad030e130201cc04f007200dc168819300cd013e1688035007200dc02785131c51013e62b8036807300d40268061006e0b443d1861100a2013c0758477004a3624274818900710096049802512cd01463d1807100f201f46c484e8809f21945194035809a00dc01a8193030e04c41688dd5155a026c3d1404d806e01341688187031201fc01cc039044501360308085006e35fc052861305a2214c2e1804d0e2a3f046ea8e290a2a013c02884bb1f124074080909a809b018430980370ca2445c1688aad009a16640298e29018602c404d4085806e35fc05282d1014603fc56192b90326021402840a380c200dc6bf80a50c260b440518051222e269c3608e2901861f8c058c513032600d2051d1092572013c082909e80a30b946e6404f8222014403080371afe075c0d793a91b36013c05282d105ca15a4a978435020e03d410c8fca80a30184309803703ae00ec1689117146a4f5201cc061134e01845fd80ff05a201840eb80a300a200e40d780b11baa013201cc0370146014401d81052106061c0c6904b2082031c026803917d21c540ac8d830149031e2a3854920fa25dc84440b1a1d2063485485470a9243944bb90ec80a301840eb803b006e0b4401a811d2952365c9d4809f00a2031c786817e8147028c1728d1b070a3322051c03705a20216042809b8d8238a46d887e30dde1b241824085806e0b440338aac810711fc1044067805238a43608db115161dbc38792d725ea0f3449c94e4806b0b4404d8037014600d46ea8052806b01849f5809b00c200dc05182d1010603fcab980d30f9e02141d28301031e08540c480b100762b5c25b80e72002077c14c806701ee21449a693230a8e01045918885121a234c17982dd01b218a410387830cd22fa480e8035203503de04d8037014655cc16880830312063c1d280b10a3a0852069c0ff05a2020c0a88ad70449028e16886c10ede0b4407f8dad1b5611c455c409b85a2026c03081d701ee021405186c515ae0542051c08305a206240589573006e01847cd8dab0d6e03ec06993c51f461f0405140fb95ae1e947cc957f1b2e15cc9898355037903de168957300c2075c01b80831b56088411d8f911f3e2b5c35087a500fe3e646cb80b106aa05ca04dc08305a2026c042822104763e447cf8dd52375026e0418f9b05a236ac04d872b0d8255cc39482410e163e5a04dc2e5010635ec16880f70d8a3e7c56b92d30462026c15e82c1060e3e3a07bc0291f361b0438d87d9054245141528bfb19f9039e7c880ff1fa502c60d98fb680ff061c03f8c52810701841688dd5010e020c1688dab01f6041c07380f701f602c207bc6c1011e033c20d93ad10a502c60439573020e014c3e087b521fe44046c4948c8147041c168808300a60b2438d8fa10cca3e44ab98037044202140c783a51f160c042a482c3121a242c98e93a126f2293c3ab8f970c661cbc39894470fd24c0487c405385ca0b6c63340378146020c030803b05a202c402980f70542184c081807710aa46d434f896f268208446de828f01ba1b8c01b410382064faa07bc0b100a61e7c05180610106075c01d80f703e2061c08d844727d6072c095c71523a9046e35d86b510aa46d43088355000608bc06e811b043241aa08dc25b05ca062a07bc053032602c405180610106075c16880f7288e01dc8da869f282e4d0436189a70ce219bc6de8f6b087e017c5a89099227a058c06540f780a6018401d80f70207475438a8aa710a503de9f5806080a702c4051808300c20b440818d1900a603dc08d900b04ba400433986c30d361a7480e8571014a1844317411ba88e1a7c4d386c3268236f40c840f782020064142908b288e423a029c0a305a2018405881031a3236ac587805500a6040400c8285211603dc847405381621aec03080a305a2040c68c8dab00a61c6c289900b04ba40044d381f280a702c402a806101460b440818d191b5650c458787290236402c12e900100a6072a08dc2d100c21ca435a81031b56274c3088355064a064420a81890445040e1688dab161e041c0828f831af209ac1208f7f1efa03de4e9851300a61ca2058c0a305a202c46d5840d02a1038e7c181fb1f0903368498f8104aa4252058c0a305a2033403b8095009602c407b80e3020a43bc4f682ab21f903de168840c819b028c01d82d101ee03347e091d481ef03fc07b9093211e09f484a40b181fe03dc05840a3814601840eb803b02224f5416880d1275201440278103019e50c408d87151521046e03080a303ae0444309810301a24ea4027805105a2033ca1886270cde1c6c55381cb0d3e1b0c20a81890ad2)))) (q (q (ReplayFast.packedGroup 6 0x47b080230296012406d80e70c2a1c3404080510d76015436b89b5298e14ec16384810a2609fc01e80471b5613e42ed40818046036c4f940018046074401180490296036c00087150102032c073c0230092052c06d93dd22b21cb2000c02301b601240a58e410e521b4c05b8001005206f401180490296036c03081d50012090c18880c9021a17c41f88c5502b23814ad78875109a25cc6f887f7061e0a4205bc0230092052c06d8061016e3904065c0e7001102de01180db0092052c02881d500c20e644ea87150e221c3405b80cb01c2084cabf8daa819727541dc8399082234841b784670c8a2b9c12286bb142102de0c395bd05f5029e0a081e480ff543c004407d8206008a024c1290047052c01181bb02d9008e024802302320c740e681328093052c0a6402380460722013ca810035007e053809f2651006e0b8801f00361e640f4401b8196006c025801f008a4d040248193016e076406a80070c2a05c431381e90632170c2fb807d0f3a03b4361866f00fe03fc8ea8d310e3e0a3c556802681ff1de49a084170e2a39540ff80f705420e446d18105213101feade871500fe1ca2076c0bd2b7a1c5439582951a6102f63bc80ed14ce06fc0dc401b819602dc00f81d90c2a05c45fd862703d217dc03e801b017a4edc885816906be041a065c01f03e2032a07dd2bd25160aac95b40f7849633fa076c1ff0ef224f403d824b054249c2065c01f03b22fec30a8627016e118c05e81711202025205ec01b019d02de192801e80f303b4062407184be0e4403c4027804e01c405b9237019641d205bc0b70482032c83940b78ef248ec91187c9062d01c692892390482492a00fc0bd082202dc03881930c2a05c40a9801f14ee1e647278b7104da0f2c0e3401f80e2063408b806101f6054c0ea8243016e064c00f80f70ef20ffc917912f04f61f3c16b401f816e03ec0a98615003e01c40c6811700c207540948193025e0534068824920de40fc184830d04d2357483c40fb828e02f608b8007039102de003815302da051c0a9800702ea05b2038c61502e201c453b839b139a1e641178bf916e209b4374858d0fbe02dc2ea823d0b2501c60038071072e03ea038c07102e214d44808615000e06542d984d5034203540ca811703b6051c0308a2d077e15640234071800e05c407f819501aa090c08b80bd03b6054c0a3807100c204a41ff8a2d036a04f4059907881ff0e5c07f41079c7247d4082c7c100f50406149826b04823ffa076c2930482402202fc05f142d02c605880ed1e6a09546ce40ed852607ec6d240b18162368205ec11701fe036c0a981750ef102de197931e813b2b842bd8abe80af1b2418a4053822e04a40a58061000205d41cb81d5074e09bc6d180d100a603b4837404f8102313c1da83c103d6013c004402383a2008c4a58101039a045c2fe8775027a23b40ce80b703ce0494400402383a239ec01181011a960044121811700ae02ac05a944103cd015e02b80230202054c6a58011017a041404e81011a9600441218857109a230408b806102a610941c3814c820b015c08081531a96004405e8243022e01840b5802904f20a9408288c1118a213442581a5023e38f404386e7021104167298116804704040a98d4b002202f4121811700c200a40118e7b00ae041c124810504f209bc15283b5025a0e9a083ce7b02020e6c0ce86190ea21824723410580c2215c42688c110da22642f88057029a04e40f0813d084a0c0c437410381b605d2080c1d101ff054c085824301fe00040a6810105e206ac191410181fe00043f881530216052207fc15305aa053407f81530216090c02b811700c2117409c40ff9cf603ee0a9816c81ef01840a583ff137503d63bc92a8801f3f3400492c904363f7c0078fe681cf04f40f5814c81b3365457f40d583ae034e0a9813a819713941308078818f496c93580191fe90316062928a8087010c227406f80de11d2061c0c3250a4004142927c818b406c00c92b68187030c805825d2029030e00c8265253501e603c8c168177094c04d919f258102c679882531e8902be81082772549028e3088ad71b02111a04dc29d05264a3a03cc1f5185d018e22d820f0189006e04d919f0146006c023807d0b7e17040918171000e076c2c5858d0bee288c05781ff00c601e41af805f0d0102be34f85130e5219bc36140a38f3205c45b8409b8be617fc0bd401b8e3e01f4091800703b634c42e085bf00fa05c42c6879b0246001c0ed85f7283e170c38f858b00fe1a7c8cf87210b8e171411b802f0cea006c0c7817703fe023404d80d105de01642c2409b84b20d5c04d90232b720e4480189111f61026e04d82412036000c7d78f812032152418789c481373eb47df9009061e1f0405d401b81ae048c168819527ca006c1749525226e053a00dc1ff14a6263c39b801b019609043e7907c81270a840ff4085a1be437412090e080fb054c2f985c102e216fc2c685f50726048403e80cf032a050c3cc858b13f204d42e18093010a060c27b8dda810b0e4c3cc89f905ea0212023c047246e491c14e8fe681270e4c17a871f00fe060c042c3b70da901fe8a88d8480fb054c10685f302e217042df858d0f3217d41c982f5031a3a141db83f50306575419a8a5527ea1cb46fe872280f316fc2e0921b0cea30842c44071828e) (q (ReplayFast.packedGroup 6 0xac0c6913922e2044c2b6920900d6057c19c88df1b4e00c450e821b238100c62b6806f24fd00ae8b8833b06822044904401f800643c400f8045005601dc23b80948057061c078401f8006423494280f9004e14041c88b168007064c04e8077017e02540228003003e41f4016802b21ca009c031805b24b500ae04e8077017e02540228003003e064c0c3916700362b5c8fe856d00aa0634898802b069249940168edd1db60184289857f00a2009c031823701ee10e44da402b80d646d48d681dd022601dc04a804520fa00c44a8885d10c6205c445809921ca475428982970086498a00fc003013a01dc05f8095008a00c400d8ad7236a06340c380550ada00ac00f9189229a415c0ef806b02260d040af885d10c6205c4458099217247542898297238a010e3498206803f018402a818d030e02f405f801b013a46d456b8003005615b4021801f0a9208d410d920b241a1a7c316404395ae01dc03f822f046a086c11691ef24161a7c39086bb0e3e00bc079871c8057445410d9126803f007c1c6838119b9000e01580bf0482027403b8095008a006c56b91b5031a009c0018043043644a2021c2410a8e0c2410d906b08064852015c0bf0482027403b8095008a006c56b91b5031a02f40c3819301aa00b4013800323fe4204031913322d649bc0ee866d00d62c5c2a382611702010c14080ad005502fe23b809c80b703e458b403f80b607ec01f405b80b609ac120928080b7016c943409d830e047200ec015003a0252048d25d053649ca041cbc117d22f3c5e38daf1671016e12e929c807f048413e82ab24f900ce019869f0d86006c6db803f0312040a01fcf6b0302040a019c05b00663dac0c4811c8067016c01f80cb0066020c34e86c2810701fc0414033820a04d403f86b709d2066c0c4818702de1304019808382161622019c07f0b02295419a815500664d5202dc181023900fe0b8811c8067013c0d092f8804f020c03086d301aa01fc0828091030e00cc39080a702060474354809d004e10543f28743007e2c5c05f805b154502fe1688aa115fa2bc455f8381040500fe048818d00663a0c0418721013a1f9405f80bd020a061c03f822f29ca150c09a86770e86014c0538103023a1aa420a81a30bba0b4403086d301aa03a46aa8da3018e2124426803f174903a618887f712f2212c0638b8b00b7016c13940c7810e368c08781090542035c2ec8966813b01fc0198091030e040c0538e830e42063405f80bd020a020c03086d301aa048c19a809d01d2031c03d8cab197e501c5b340c7a4e2031c65680490541031e403811a813b041403081ff020a02440c680331d06020c05f80bd030e040c091833500fe029c390804901f601ec3a792710e9a0a846a340338122063405f81870106018406a80c70066047425d801b0139046e64a893d280e2d7a074cadf15c2201c56a409d8f3e041405e810314aa047450e8335097601fc053866f0da61b0c20a800f006a2c5c571811b01d22a8404e8af082372adc57b8e17153503a6074875316a206c454a40338122063405f80bd0106046c0248032824719dc990411b8fca19dc02b40bd8a6a046a019c01b018e1b4c0198091030e0634082808300aa018403f80a702061b2439587150a7e10746db948d0f421bfc39e8275066a02f2063c091030e031ca6e40fb81f60be40fd829b2525031e05f9443003602440c3807f0f2a1aa40e140bf812201fc02586790102014a048c091017e032c03f80a72a3d02fe048807f1dce1c6c25b8aa700a50246041806100fe033c39080cb0216029c05f80270d82011c0518035162e03142118af701224dba062c0c7018a0a7418940c59fe60a4c92e40bf817e033c39080611e1a006c01a8046817f041403081fe8107062404180bf03263b9c04140b1898a08ac07c80fd1f0a3dd410f8f768107064c06280cb019e02c40a8807f2a3e46fc2798082818b0624337833f020501e6062807920460a74949412182424a1493f827125190486090929b04c64ac2090c25705364a8a00fcd051a020e1400d8cc48003007c00040ed81da000202fc05f0001028e0518000823f0614000411d86320002005c00b0001046e9b2800080bb01740004119a7d6000208bc52b000104461aa8000821b4d8c000410b83e20002083c1f3000104161b5800081830304000410383d2000207fca410001039e4ba800081b725ac00040d3a7de0002065c325000103264d3800081734ff400040b79a620002053d117000102365fd8000810b2f240004081a75a000203fc611000101f6309800080cf17cc000406183b2000202ac1d30001014e313800080a317dc000404f8bea000201cc039162e2b0416f80b9152d012623b84be807b214c000402da6820002004c03d001200b452b403d850608e40f1402d843608cc7e640018002045a011c953002614b2007c009005a211c0078023048248a410d91f2804726c4913400fa446086c8f74001801e000406980a700fa018401180490296036c137827900a607ac03f400f8296053400081e50002034c0538023072e0184024814b01b61d340b08066800302dc030802301b60004209871513e20eec51740018046000406d8f61007a1cac39486d300660154360814b00920004003802301b6039c00480c900520234027800f01be47544d28084807b) (ReplayFast.packedGroup 6 0x3c0a8400380c2000400380030326002c002800f819e0036046803d00ce291a002c07d01fe274c002400b8006064c0a88009801e0234018400380c2000a002c0b703fe1c7c6d54003800e002c001807d005a03fc01c4003801600040528003000a00240a8804b08ca0254039807501de004a004d0bd108e50ec35080170011001600180050019004e0f781f904e207ec114920e801b000c00a81508007001c0008955288e000c006891b1fd20574042400d8006511c0008955217a246a005c001001a002c4aa9447011a42f4473400b801a002c0098015803a50ea009c00d00160544002c04b0009002e02a801302a20634085800a80270004296943b002a004c0b4869d0d421a6c00b8e3b111210aa006c001014a001c0068025001e061c01b869d01de1b0a006c95500fa00b407f800d10aa1a7c3618675004500364aa80cf236a239a003c08d000e011400080111b2e06bc02e4007800e0234007843b02a1001e0008011011a365c24289530c7a55ec06781af008a0172000c07f014e035401d8001019611840e7919f001a001c00d8db70141003606580010076073ca8f80d308c218f42318013233e233c85e80070036003454f83370f4a01ec71c400d8076000400381cf2a3e034c1ac919f119e018401c80cc8003003400080ce801b00ec08280cb000e018401987790036000403c807b0f860e940624007819200a401d801f022200340e7815b119e42f48cf801b08c218f423180130f4a1f941d080412a3e006406a80071c56298c16880270fe638e2013cb1f15421174570400d8076007c00d807f00c2009c02980010b86033c35a86bb0092031401a8157005e0034a2a404983120bf201acad315ca0df456a401f800200ec0888027007a1704064801b0146007c0a880cf0e4642f41ac8513098a08ac07c80fd01c5007e01e85c10076006c0518061006a23a400085c30222009c00380c900fe035435d919f008e003438f8791045e055c05b8d290312060400f8adb22b20ba4a92401f818a00d40238019009220cc4c789a108f2007c67c40498b0a0ba4068805880872fdc4038bf480832bdc57e845715a900ee03f80a700023c3402086bd0196015425b8469023200ec015404180023b9a01fc08d0096233c29684650ed2059a01dc7152a49008e07b81ff0542263a00cc019004609dc14292b28033008c00c929f052602ba011c0192022406413580ae801b1c7c006803b05dd006601180192032090481040198046006414e92b28073024c07b4023811a00e40118f571e1e19cc4a74023807e008c04d9288804700fc01c80e50082008c060919f25760a4c05d402380464aec14992c08083170c01e403f8072401c8138673011a118423280670026254c03f8052807300e481081fb203100e612a8253256500c6064919e80572a9c01e4025807e0482007c0c30202030c007900304ae403200fc3870702323a00ec69b01cd005e34e8147021626640528017003a4ae401b92a1050a061c80e401d802e1a7434d801f255609dc12b9025003a4a5200fc0170d3a1a6c120826b05264a0c809801d81ce211a00bc1470d3a042c4cc869b0d6a1a8400b80a50326061c1b9803703de37340fe82a1071a0e040738cd4802f1ad439081470c7a00f40288067009e07fc08380f70542030a007c0c304ee0a7493f400d805e193463440018002000c025818d017e047c002cee301b5000e0258da88003064c0c38003003e000401380051b0602e400d8e45236a035400e9499001a01841c88b17006a063405e800f020a061c6c18e4500ee025400b91b50036064c06a805500c201fc0298103016e17142e38a5523aa0abc15b820b05d21004679400d801a024414d92190436476a006d26b242208a49584005804e000400181870326063406a805500c201fc002822f0f6e047403f80a7017a11dc38a86d70a2600748da86bb0d061daca4c802b0e860e440418b1701be31f2002c105004e000c0c680bd030e064c06a806100fe003401280b90e2a1c4400d949909d246d4002871f05de2d2c076400d803a003438f8048805743448748229220500360c3801d004e047425d872c8003061c408801b000203840984005851e01c2000c18d030e204400d833b003e000c000914122fa0104089856d004e4ad4963866709be0b3c466808902be01940369105254e12ec0024001830e204400d84770001001614a87268003061c408818d02ee006c4b3819f067601d400f8003017a064c06a80610ada163cac18af50f0242ac355836906ca1e6c29885d10ba60034000800524ce44d4036869102264f9c15f400d84a2264c165940501a20b14086400184a2027c1598001209e458c01c88311106017c3bc917e800b094404b8075000a019403690f5013e0acc0009091247e00e4418888300be03d2002c33b005644ec34882bf11b6237c98e887f0672057c0068005022a00c488d866d16f20b7426c85e70086450c2a8881511f619dc399804d227d010e88d874306160cd40f6825901a204fc8224031943e12fa015c0410226057c42e8339269a205c46f855b0c6a077415f91cb0f764aa200fc003030e064c0c6856d24ba45c489c8113005600c4408801b008649fc00f806d2522057c348833911be0afa00fc03101c2007a021c1870062204423b801a8063061c001819324ba))) (q (ReplayFast.packedGroup 5 0x86c895915d2416486447890d2802342dc8658e070fea004400980df17d22cdc0938bbe802731845a981271899004641e84251182213442b8b5d01be2cfa007c0070006023406486c11b221f8c35492f5007a018402b86d701ba22d407582ee801b001c1d0839b0006064c01480010efa198c536400b811a002c00180070d8200a40308009000a035400681c1081200445c48da300264b8c45f8e5316d227741d08ed71b221f8c97a800e80270024002800301aa00340468007005200445c48da300163ab40098b5a8023023400180610012001406a8007005200340e0800b016602d41ee8c3100223ab463d801385d228d2008c009000a0b940058409011a000c00386c10052035443a92e3109a22fc7298451084a008466b83791dae11ec97a8164801b0034008400f8d520372006c00d07ba002c2048003000e00a4004800505ca00f42ee955d10ce213497188c11d5a25ec729842501ae0de405b8db10e2a2794628400d8192000c00386c1001a1c8c7148009000a018406a802916ea0b940058409011a015401e80b701ae25ec43c92e3109622fc0848e53010e2da406783a12362055472b9524801b0024002806101aa001c0148b750016183c380800d0e2a2d6a006c2e50812037c75e887925c6212c45088bf02120a9c15482270751002e003802900aa2fda003c05500c2001c5ea808d0016001c0308009001a003c008c061022e3472007c60f03320354a9b8cff001e0324684400f90ae21ac47f88670be21f9c299874b0b3222ec8718272801b018406a800716ed002e00380611a35001e08b800901aa114c005800d1916003c204801110ce4b8c003897a802335d4004800501aa2e8c6ef88571be2029c0558a4518910036004800501aa114c0058d751746003c30789e31d7a312443a884d1bbe215c05386f5146d002e007800d01aa002c4038ba4801710240048005100e0e3409b8425117e2304971884d12f63c0c06b800a801f0154021400d80120b94002400b80fa355486c8c8c8013000403080a4800b045c0028b30800f035c38a80b6800b001400380090c1e25c470280d715e600040088aa30006018406480b716421c5438680d9100e39245978ae3028a1b0423d400980aa2aaa002c0551556183c43a884d000e023458b80010022000c0648aa316425094299880715c6001459783a102f1001e0308afe800b0fac0cb85ed109a25cc6bb81a909ba1fda001c0010006001401f8193000e00941ba87e2800f001402a800110aa0464095802a800b01840038001000a002405289d30192023400680b70e3e1c6c38a8dab008e2c5c1c8828b053e0b6456440058002) (q (ReplayFast.packedGroup 3 0x35402a80070d8200f4046800103260e6c1d08c57019e2b5c733800b0e2a144c20e800d001e02c42e385c52952023ca0282ff0101003e00180070002064c62b800b0a261b0406780c9001200143b78e131b550036177817c8017000c00386c10002064c067808d007a032401480551c521c8c45a86792362549400682e91df900060038003011a032436080011b621f8c005855f12ee05540ca80691235002e00180070d8213240c3818d011a03246c887e30d5236c401e85c30016042c02a80610012001406a800125ae25fc4b38097001e1dac33f86771a6e1dbc38a85131bfa0b44177808b015207740558011046a) (ReplayFast.packedGroup 0 0xc0308009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41106 : (runProg 6 (evenMask 217) (s41106,get4 s41106 0) p41106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h103 h104 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3208 u128 128),(R Z6840 u104 104),(R u1 Z3 1)⟩,⟨(R u20 Z941 20),Z4443,(R Z7581 u108 108),(R u20 Z941 20)⟩,⟨Z1552,(R (R Z5430 u63 63) u127 127),Z1552,Z1552⟩,⟨(R u109 Z2363 109),Z6120,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3495,(R Z6984 u104 104),(R u65 Z129 65)⟩,⟨Z1137,(R (R Z4707 u63 63) u127 127),Z7735,Z1137⟩,⟨(R u103 Z1809 103),(R (R Z5571 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),Z6380,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z3712,(R Z7150 u104 104),Z365⟩,⟨Z1307,(R Z4861 u72 72),Z1307,Z1307⟩,⟨(R Z1973 u104 104),Z5732,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R Z6541 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3889,Z7386,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u20 Z1418 20),Z5158,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2231,Z5964,Z2231,Z2231⟩,⟨Z2999,(R Z6723 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,(R Z6864 u108 108),(R u65 Z26 65)⟩,⟨(R u20 Z994 20),Z4519,Z7625,(R u20 Z994 20)⟩,⟨(R u64 Z1615 64),Z5462,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2446,Z6178,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z7029,(R u65 Z226 65)⟩,⟨Z1167,(R Z4766 u72 72),(R Z7774 u104 104),Z1167⟩,⟨Z1831,Z5608,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z6422 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z465,Z3758,Z7213,Z465⟩,⟨Z1344,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1344,Z1344⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨(R u120 Z2879 120),(R Z6576 u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4047 u63 63) u72 72) u127 127),(R Z7505 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1455 76),(R (R Z5186 u63 63) u127 127),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2253,(R Z6002 u108 108),Z2253,Z2253⟩,⟨(R Z3047 u127 127),Z6743,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,Z6906,(R u1 Z44 1)⟩,⟨(R u20 Z1013 20),Z4568,Z7654,(R u20 Z1013 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5498 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6226,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3615,Z7089,Z283⟩,⟨Z1192,(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z7818 u108 108),Z1192⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5651 u63 63) u127 127),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2671 120),(R Z6462 u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u76 Z498 76),Z3816,(R Z7274 u108 108),(R u76 Z498 76)⟩,⟨Z1368,Z5090,Z1368,Z1368⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨Z2942,(R Z6622 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),Z4236,(R Z7524 u108 108),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),Z5238,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3064 64),(R Z6798 u104 104),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,Z6954,(R u1 Z91 1)⟩,⟨Z1114,Z4649,Z7692,Z1114⟩,⟨Z1759,Z5535,Z1759,Z1759⟩,⟨(R u49 Z2525 49),Z6352,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z314,Z3649,(R Z7111 u108 108),Z314⟩,⟨(R u20 Z1213 20),(R Z4836 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1937,(R (R Z5697 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u120 Z2763 120),Z6500,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z537 u12 12),Z3853,(R Z7335 u104 104),(R Z537 u12 12)⟩,⟨Z1396,Z5118,Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z5850,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2979,Z6666,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R Z7550 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5282,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z6072 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3102 u108 108),Z6819,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3280 64),Z6845,(R u1 Z9 1)⟩,⟨Z979,(R (R Z4466 u63 63) u127 127),(R Z7590 u108 108),Z979⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z6130,Z2382,Z2382⟩⟩,⟨⟨(R u20 Z147 20),Z3503,Z6989,(R u20 Z147 20)⟩,⟨Z1141,(R (R Z4727 u63 63) u127 127),(R Z7743 u104 104),Z1141⟩,⟨Z1819,(R (R Z5580 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z6394,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3722,(R Z7156 u108 108),(R Z374 u16 16)⟩,⟨Z1321,(R Z4866 u72 72),Z1321,Z1321⟩,⟨(R u103 Z2015 103),(R (R Z5737 u63 63) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z6546,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z3994 u72 72),Z7491,(R u80 (R u76 Z597 76) 80)⟩,⟨Z1426,Z5163,Z1426,Z1426⟩,⟨(R Z2236 u108 108),Z5978,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3022 u63 63),Z6729,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3335,Z6871,(R u65 Z30 65)⟩,⟨(R u20 Z998 20),Z4536,(R Z7636 u108 108),(R u20 Z998 20)⟩,⟨(R u80 Z1640 80),Z5474,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2490 49),Z6190,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3569,Z7042,Z244⟩,⟨Z1172,(R Z4779 u72 72),(R Z7779 u108 108),Z1172⟩,⟨Z1835,Z5620,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6430,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3764,(R Z7219 u104 104),(R Z480 u12 12)⟩,⟨Z1350,(R Z4896 u72 72),Z1350,Z1350⟩,⟨(R (R Z2051 u39 39) u56 56),Z5768,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),Z6584,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4154,Z7509,(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),Z5211,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2264 u12 12),Z6010,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3051 u127 127),Z6752,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,Z6918,(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),Z4593,(R Z7661 u104 104),(R u29 Z1057 29)⟩,⟨Z1734,(R (R Z5507 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z6250,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3619,Z7095,Z293⟩,⟨Z1197,(R Z4819 u72 72),(R Z7825 u108 108),Z1197⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5662 u63 63) u127 127),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2708 113),Z6472,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3821,Z7308,Z502⟩,⟨Z1380,Z5096,Z1380,Z1380⟩,⟨Z2152,(R (R Z5801 u63 63) u127 127),Z2152,Z2152⟩,⟨Z2953,(R Z6632 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4251 u63 63) u127 127),(R Z7531 u104 104),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),Z5252,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3068,Z6803,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,Z6961,(R u1 Z101 1)⟩,⟨Z1119,Z4661,Z7703,Z1119⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6358,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3672,(R Z7121 u108 108),(R u103 Z341 103)⟩,⟨(R u120 Z1231 120),(R Z4840 u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1946,(R (R Z5706 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2770,(R Z6508 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z543 76),Z3857,Z7344,(R u76 Z543 76)⟩,⟨Z1404,Z5125,Z1404,Z1404⟩,⟨Z2187,Z5860,Z2187,Z2187⟩,⟨Z2986,Z6682,Z2986,Z2986⟩⟩,⟨⟨Z883,Z4370,Z7559,Z883⟩,⟨(R u29 Z1509 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6823,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z6851,(R u1 Z18 1)⟩,⟨(R Z984 u84 84),Z4471,(R (R Z7605 u104 104) u108 108),(R Z984 u84 84)⟩,⟨(R u93 Z1580 93),Z5449,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R Z6142 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3515,(R Z7002 u108 108),(R u76 Z176 76)⟩,⟨Z1145,(R (R Z4732 u63 63) u127 127),(R Z7750 u108 108),Z1145⟩,⟨Z1823,Z5593,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6406,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3729,Z7203,Z406⟩,⟨Z1328,(R Z4871 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2021 103),(R (R Z5742 u63 63) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6556,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4007 u72 72),Z7495,(R u76 Z605 76)⟩,⟨Z1440,Z5175,Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z5986,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3028,Z6735,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z6889,Z35⟩,⟨(R u20 Z1002 20),(R (R Z4550 u63 63) u127 127),Z7641,(R u20 Z1002 20)⟩,⟨(R Z1654 u128 128),Z5479,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2495 49),(R Z6206 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z258,Z3578,Z7066,Z258⟩,⟨Z1179,(R Z4802 u72 72),(R (R Z7797 u104 104) u108 108),Z1179⟩,⟨Z1840,Z5633,Z1840,Z1840⟩,⟨Z2628,Z6438,Z2628,Z2628⟩⟩,⟨⟨(R Z485 u12 12),Z3793,Z7238,(R Z485 u12 12)⟩,⟨Z1355,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1355,Z1355⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R (R Z6602 u104 104) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z711 80),Z4182,(R Z7514 u104 104),(R u80 Z711 80)⟩,⟨(R u29 Z1477 29),Z5216,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6018,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3055,(R Z6757 u108 108),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,Z6946,(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4603,(R Z7668 u108 108),(R u93 Z1082 93)⟩,⟨Z1749,Z5519,Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R Z6264 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3635,(R Z7100 u108 108),(R Z297 u72 72)⟩,⟨Z1201,(R (R (R Z4825 u63 63) u72 72) u127 127),Z7844,Z1201⟩,⟨(R u109 Z1906 109),(R (R Z5671 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6480,Z2731,Z2731⟩⟩,⟨⟨Z512,Z3825,(R Z7312 u104 104),Z512⟩,⟨Z1384,(R (R Z5101 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2159,(R (R Z5810 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2964,(R Z6644 u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4326,(R Z7540 u104 104),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1497 93),Z5262,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6056,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3072,Z6808,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,Z6972,(R u65 Z115 65)⟩,⟨Z1124,(R (R Z4672 u63 63) u127 127),(R Z7709 u104 104),Z1124⟩,⟨(R Z1788 u39 39),Z5545,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),Z6364,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3689,(R Z7130 u108 108),(R u103 Z346 103)⟩,⟨Z1254,(R Z4847 u72 72),Z1254,Z1254⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨(R u120 Z2774 120),Z6516,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z548 76),Z3873,(R Z7355 u108 108),(R u76 Z548 76)⟩,⟨Z1409,Z5142,Z1409,Z1409⟩,⟨Z2197,(R (R Z5867 u63 63) u127 127),Z2197,Z2197⟩,⟨Z2990,Z6704,Z2990,Z2990⟩⟩,⟨⟨Z927,Z4414,(R Z7570 u104 104),Z927⟩,⟨(R u93 Z1529 93),Z5305,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z6090,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z6827,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z6858 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z990 20),(R (R Z4511 u63 63) u127 127),(R Z7612 u108 108),(R u20 Z990 20)⟩,⟨(R u93 Z1591 93),Z5457,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6152,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R Z7013 u104 104),(R u1 Z195 1)⟩,⟨Z1154,(R Z4759 u72 72),Z7761,Z1154⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6414,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R Z7207 u104 104),(R u65 Z440 65)⟩,⟨Z1335,(R Z4883 u72 72),Z1335,Z1335⟩,⟨(R (R u103 Z2026 103) u104 104),Z5750,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6564,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4028 u72 72),Z7501,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1446,Z5180,Z1446,Z1446⟩,⟨Z2245,Z5994,Z2245,Z2245⟩,⟨Z3035,Z6739,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R Z6894 u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z1006 20),Z4554,Z7647,(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5491,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2501 49),Z6214,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z267,Z3594,Z7085,Z267⟩,⟨Z1184,(R Z4807 u72 72),(R (R Z7801 u104 104) u108 108),Z1184⟩,⟨Z1848,Z5644,Z1848,Z1848⟩,⟨Z2662,Z6454,Z2662,Z2662⟩⟩,⟨⟨Z491,Z3799,(R Z7250 u108 108),Z491⟩,⟨Z1359,Z5064,Z1359,Z1359⟩,⟨(R u109 Z2116 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z6610 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z722,Z4202,Z7519,Z722⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),Z6032,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3060,Z6793,Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z87,Z3420,Z6950,Z87⟩,⟨Z1095,Z4615,Z7680,Z1095⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6274,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,Z3642,Z7105,Z302⟩,⟨(R u20 Z1206 20),(R Z4829 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1924,(R (R Z5679 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2754,Z6488,Z2754,Z2754⟩⟩,⟨⟨Z531,Z3847,Z7318,Z531⟩,⟨Z1391,Z5112,Z1391,Z1391⟩,⟨Z2171,(R (R Z5842 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2973,Z6658,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4343,(R Z7544 u104 104),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1501 29),Z5272,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6064,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,Z6813,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,Z6979,(R u65 Z125 65)⟩,⟨Z1132,(R (R Z4691 u63 63) u127 127),Z7720,Z1132⟩,⟨(R u103 Z1797 103),Z5554,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2554 113),(R Z6372 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z3696,Z7143,Z357⟩,⟨(R u93 Z1287 93),(R Z4854 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨Z2778,Z6528,Z2778,Z2778⟩⟩,⟨⟨Z555,Z3877,(R Z7375 u104 104),Z555⟩,⟨Z1413,Z5148,Z1413,Z1413⟩,⟨Z2210,Z5956,Z2210,Z2210⟩,⟨Z2995,Z6719,Z2995,Z2995⟩⟩,⟨⟨(R Z932 u84 84),Z4422,Z7575,(R Z932 u84 84)⟩,⟨(R u93 Z1533 93),Z5420,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z6102,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3202,Z6833,Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3209,(R Z6841 u108 108),(R u1 Z4 1)⟩,⟨Z953,Z4444,Z7582,Z953⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6122,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3496,(R Z6985 u108 108),(R u65 Z130 65)⟩,⟨Z1138,(R (R Z4708 u63 63) u127 127),Z7739,Z1138⟩,⟨(R u103 Z1810 103),(R (R Z5576 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2574,Z6382,Z2574,Z2574⟩⟩,⟨⟨Z366,Z3715,(R Z7152 u108 108),Z366⟩,⟨Z1309,(R Z4862 u72 72),Z1309,Z1309⟩,⟨(R Z1974 u104 104),Z5733,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z6542 u108 108),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z593 76),Z3890,Z7390,(R u76 Z593 76)⟩,⟨Z1420,Z5159,Z1420,Z1420⟩,⟨Z2232,Z5966,Z2232,Z2232⟩,⟨Z3009,(R Z6724 u108 108),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,(R Z6866 u108 108),(R u65 Z27 65)⟩,⟨(R u20 Z995 20),Z4526,Z7633,(R u20 Z995 20)⟩,⟨(R u64 Z1624 64),(R (R Z5463 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2452 64),Z6180,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3542,Z7039,(R u65 Z227 65)⟩,⟨Z1169,(R (R (R Z4767 u63 63) u72 72) u127 127),(R Z7776 u108 108),Z1169⟩,⟨Z1832,Z5612,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z6424 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z466,Z3759,Z7215,Z466⟩,⟨Z1347,(R Z4891 u72 72),Z1347,Z1347⟩,⟨Z2043,Z5756,Z2043,Z2043⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z6578,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z671,(R (R (R Z4048 u63 63) u72 72) u127 127),Z7506,Z671⟩,⟨(R u76 Z1458 76),(R (R Z5191 u63 63) u127 127),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2254,(R Z6004 u108 108),Z2254,Z2254⟩,⟨(R Z3048 u127 127),Z6745,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R Z6909 u104 104),(R u1 Z45 1)⟩,⟨(R u20 Z1014 20),Z4579,Z7657,(R u20 Z1014 20)⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3616,Z7091,Z290⟩,⟨Z1193,(R Z4815 u72 72),(R Z7820 u108 108),Z1193⟩,⟨(R Z1867 u104 104),(R (R Z5652 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2678 u84 84),(R Z6464 u104 104),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u76 Z499 76),Z3817,(R Z7275 u108 108),(R u76 Z499 76)⟩,⟨Z1369,Z5091,Z1369,Z1369⟩,⟨Z2140,Z5797,Z2140,Z2140⟩,⟨Z2946,(R Z6624 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),Z4246,Z7525,(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),Z5242,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6047,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3065 64),(R Z6799 u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3428,Z6956,(R u1 Z92 1)⟩,⟨Z1116,Z4650,Z7693,Z1116⟩,⟨Z1760,Z5536,Z1760,Z1760⟩,⟨(R u49 Z2526 49),Z6354,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z321,Z3651,Z7112,Z321⟩,⟨Z1215,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1215,Z1215⟩,⟨Z1940,Z5699,Z1940,Z1940⟩,⟨(R u120 Z2764 120),(R Z6502 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z539 76),Z3854,(R Z7336 u108 108),(R u76 Z539 76)⟩,⟨Z1400,Z5120,Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R (R Z5851 u63 63) u127 127),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2983,Z6668,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4366 u63 63) u127 127),Z7552,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),(R Z6074 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6820,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3283 64),(R Z6848 u104 104),(R u1 Z11 1)⟩,⟨Z980,(R (R Z4467 u63 63) u127 127),Z7591,Z980⟩,⟨(R u29 Z1564 29),Z5440,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z6132,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u20 Z153 20),Z3505,(R Z6993 u104 104),(R u20 Z153 20)⟩,⟨Z1142,(R (R Z4728 u63 63) u127 127),(R Z7745 u104 104),Z1142⟩,⟨Z1820,(R (R Z5585 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z6402,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3725,Z7165,(R Z377 u16 16)⟩,⟨Z1322,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1322,Z1322⟩,⟨(R u103 Z2016 103),Z5738,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6548,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z3998 u72 72),Z7492,(R u76 Z599 76)⟩,⟨(R u20 Z1428 20),(R (R Z5164 u63 63) u127 127),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R Z2237 u108 108),Z5980,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3023,Z6731,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,Z6876,(R u65 Z31 65)⟩,⟨(R u20 Z999 20),Z4544,Z7637,(R u20 Z999 20)⟩,⟨(R u80 Z1644 80),Z5475,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2491 49),Z6192,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3572,Z7054,Z247⟩,⟨Z1173,(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z7780 u108 108),Z1173⟩,⟨Z1836,Z5622,Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3765,Z7221,(R Z481 u12 12)⟩,⟨Z1352,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1352,Z1352⟩,⟨(R (R Z2053 u39 39) u56 56),Z5769,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),Z6588,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨Z696,Z4155,Z7510,Z696⟩,⟨(R u29 Z1472 29),Z5212,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2266 u12 12),Z6012,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3052,Z6753,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,Z6921,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4595,(R Z7662 u104 104),(R u93 Z1070 93)⟩,⟨Z1735,(R (R Z5508 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6254,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3620,Z7096,(R Z294 u72 72)⟩,⟨Z1198,(R Z4820 u72 72),(R Z7830 u108 108),Z1198⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6474,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z503,Z3822,Z7309,Z503⟩,⟨Z1381,Z5097,Z1381,Z1381⟩,⟨Z2156,(R (R Z5806 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2958,(R Z6634 u108 108),Z2958,Z2958⟩⟩,⟨⟨Z776,Z4314,(R Z7532 u108 108),Z776⟩,⟨(R u93 Z1494 93),Z5253,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6053,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3069 64),Z6804,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R Z6963 u104 104),(R u1 Z102 1)⟩,⟨Z1120,Z4663,(R (R Z7705 u104 104) u108 108),Z1120⟩,⟨Z1765,(R (R Z5541 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6359,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3675,Z7122,(R u103 Z342 103)⟩,⟨(R u120 Z1236 120),(R Z4843 u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1947,(R (R Z5707 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u120 Z2771 120),Z6510,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z544 76),Z3861,(R Z7345 u104 104),(R u76 Z544 76)⟩,⟨Z1406,(R (R Z5126 u63 63) u127 127),Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R (R Z5861 u63 63) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2987,Z6684,Z2987,Z2987⟩⟩,⟨⟨(R u20 Z894 20),Z4379,Z7562,(R u20 Z894 20)⟩,⟨(R u29 Z1510 29),Z5300,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6080,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6824,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z6854,(R u65 Z19 65)⟩,⟨(R Z985 u84 84),Z4490,(R Z7606 u104 104),(R Z985 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6146,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3527,(R (R Z7009 u104 104) u108 108),(R u76 Z182 76)⟩,⟨Z1146,(R Z4755 u72 72),(R Z7751 u108 108),Z1146⟩,⟨Z1824,(R (R Z5597 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3732,Z7204,(R u1 Z408 1)⟩,⟨Z1329,(R Z4873 u72 72),Z1329,Z1329⟩,⟨(R u103 Z2022 103),Z5744,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2820 120),Z6558,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4014 u72 72),Z7496,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u76 Z1442 76),Z5176,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨Z3029,Z6736,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,Z6890,(R u1 Z36 1)⟩,⟨(R u20 Z1003 20),(R (R Z4551 u63 63) u127 127),Z7643,(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5480 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6208 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z261,Z3582,Z7082,Z261⟩,⟨Z1180,(R Z4803 u72 72),(R (R Z7798 u104 104) u108 108),Z1180⟩,⟨Z1841,Z5635,Z1841,Z1841⟩,⟨(R Z2649 u56 56),Z6440,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u76 Z486 76),Z3794,(R Z7240 u104 104),(R u76 Z486 76)⟩,⟨Z1356,Z5058,Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z5776,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2916,(R (R Z6604 u104 104) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4186 u63 63) u127 127),(R Z7515 u108 108),(R u80 Z712 80)⟩,⟨(R u29 Z1479 29),Z5217,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2299 45),Z6020,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3057 64),Z6766,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z6947,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4604,(R Z7669 u108 108),(R u93 Z1083 93)⟩,⟨Z1750,(R (R Z5520 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u113 Z2517 113),(R Z6266 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3637,Z7101,Z298⟩,⟨(R u20 Z1202 20),(R Z4826 u72 72),Z7846,(R u20 Z1202 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5675,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6482,Z2734,Z2734⟩⟩,⟨⟨Z524,Z3830,(R Z7313 u108 108),Z524⟩,⟨Z1385,Z5104,Z1385,Z1385⟩,⟨Z2161,(R (R Z5815 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2965,(R Z6648 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4334,(R Z7541 u104 104),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1498 93),Z5263,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6058,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R Z6810 u104 104),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z6974 u104 104),(R u65 Z116 65)⟩,⟨Z1125,Z4684,(R Z7712 u108 108),Z1125⟩,⟨Z1789,Z5546,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6366,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3690,(R Z7137 u104 104),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1956,Z5714,Z1956,Z1956⟩,⟨(R u120 Z2775 120),Z6518,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z550,Z3874,(R Z7362 u104 104),Z550⟩,⟨Z1410,Z5143,Z1410,Z1410⟩,⟨Z2198,(R (R Z5868 u63 63) u127 127),Z2198,Z2198⟩,⟨Z2991,Z6713,Z2991,Z2991⟩⟩,⟨⟨Z928,(R (R Z4418 u63 63) u127 127),(R Z7571 u108 108),Z928⟩,⟨(R u93 Z1530 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6092,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3169 64),Z6829,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R Z6860 u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z991 20),Z4515,(R Z7614 u108 108),(R u20 Z991 20)⟩,⟨(R u93 Z1593 93),Z5458,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6158,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z201 1),Z3533,(R Z7014 u104 104),(R u1 Z201 1)⟩,⟨Z1155,(R Z4761 u72 72),(R (R Z7769 u104 104) u108 108),Z1155⟩,⟨Z1828,Z5605,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6416,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3738,(R Z7208 u108 108),(R u65 Z441 65)⟩,⟨Z1341,(R Z4884 u72 72),Z1341,Z1341⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5751 u63 63) u127 127),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2867 120),(R Z6570 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4030 u72 72),Z7502,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1449 76),(R (R Z5182 u63 63) u127 127),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2247,Z5996,Z2247,Z2247⟩,⟨Z3041,(R Z6740 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,Z6895,(R u1 Z40 1)⟩,⟨(R u20 Z1007 20),Z4555,Z7649,(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6216,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3595,Z7086,Z270⟩,⟨Z1186,(R Z4808 u72 72),(R Z7803 u104 104),Z1186⟩,⟨Z1854,Z5645,Z1854,Z1854⟩,⟨(R u120 Z2665 120),Z6456,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z492,Z3810,(R Z7258 u108 108),Z492⟩,⟨Z1360,Z5068,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5786,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z6612 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z724,Z4211,Z7520,Z724⟩,⟨(R u93 Z1486 93),Z5230,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6034,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,Z6794,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z88,Z3422,(R Z6951 u104 104),Z88⟩,⟨Z1107,(R (R Z4618 u63 63) u127 127),(R Z7689 u104 104),Z1107⟩,⟨Z1755,Z5529,Z1755,Z1755⟩,⟨Z2522,Z6282,Z2522,Z2522⟩⟩,⟨⟨Z303,Z3644,Z7107,Z303⟩,⟨(R u20 Z1207 20),(R Z4831 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1930,Z5688,Z1930,Z1930⟩,⟨(R Z2755 u56 56),Z6494,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z533 u12 12),Z3848,Z7320,(R Z533 u12 12)⟩,⟨Z1393,Z5113,Z1393,Z1393⟩,⟨Z2179,Z5844,Z2179,Z2179⟩,⟨Z2975,Z6660,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4350,(R Z7546 u108 108),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6066,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6815,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,Z6980,(R u65 Z126 65)⟩,⟨Z1133,(R (R Z4692 u63 63) u127 127),Z7725,Z1133⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R Z6374 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z3707,(R (R Z7145 u104 104) u108 108),Z359⟩,⟨(R u93 Z1292 93),(R Z4856 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5720,Z1969,Z1969⟩,⟨Z2779,Z6536,Z2779,Z2779⟩⟩,⟨⟨Z556,Z3878,(R Z7377 u108 108),Z556⟩,⟨Z1414,Z5152,Z1414,Z1414⟩,⟨Z2211,Z5958,Z2211,Z2211⟩,⟨Z2996,Z6720,Z2996,Z2996⟩⟩,⟨⟨(R Z933 u84 84),Z4426,Z7576,(R Z933 u84 84)⟩,⟨(R u93 Z1534 93),Z5422,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6113,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3205 u128 128),Z6834,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3276 64),Z6842,(R u1 Z5 1)⟩,⟨Z954,Z4450,Z7583,Z954⟩,⟨(R u29 Z1554 29),Z5434,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z6126,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z139,Z3498,Z6986,Z139⟩,⟨Z1139,Z4722,(R (R Z7741 u104 104) u108 108),Z1139⟩,⟨Z1815,Z5578,Z1815,Z1815⟩,⟨Z2575,Z6386,Z2575,Z2575⟩⟩,⟨⟨Z369,Z3718,(R Z7154 u108 108),Z369⟩,⟨Z1310,(R Z4863 u72 72),Z1310,Z1310⟩,⟨Z1975,Z5735,Z1975,Z1975⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z6543 u108 108),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z3978 u72 72),Z7489,(R u76 Z594 76)⟩,⟨(R u20 Z1422 20),Z5160,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,⟨(R Z3020 u63 63),Z6725,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R Z6867 u108 108),(R u65 Z28 65)⟩,⟨(R u20 Z996 20),Z4527,Z7634,(R u20 Z996 20)⟩,⟨(R Z1627 u16 16),Z5464,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2457 u16 16),Z6182,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,Z7040,(R u65 Z232 65)⟩,⟨Z1170,(R Z4770 u72 72),(R Z7777 u108 108),Z1170⟩,⟨Z1833,Z5614,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,Z3761,Z7216,Z476⟩,⟨Z1348,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1348,Z1348⟩,⟨Z2045,Z5759,Z2045,Z2045⟩,⟨(R (R u120 Z2888 120) u128 128),Z6580,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4130,Z7507,(R Z692 u16 16)⟩,⟨(R Z1461 u84 84),(R (R Z5192 u63 63) u127 127),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2256,Z6006,Z2256,Z2256⟩,⟨Z3049,Z6750,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,(R Z6910 u108 108),(R u65 Z62 65)⟩,⟨Z1042,(R (R Z4587 u63 63) u127 127),Z7658,Z1042⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6242,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3617,Z7092,Z291⟩,⟨Z1195,(R Z4816 u72 72),(R Z7821 u108 108),Z1195⟩,⟨(R Z1868 u108 108),Z5656,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,(R Z6466 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z500 76),Z3818,Z7285,(R u76 Z500 76)⟩,⟨Z1370,Z5093,Z1370,Z1370⟩,⟨Z2150,Z5799,Z2150,Z2150⟩,⟨Z2947,(R Z6630 u108 108),Z2947,Z2947⟩⟩,⟨⟨(R u80 Z755 80),Z4247,Z7527,(R u80 Z755 80)⟩,⟨(R u93 Z1491 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6048,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3066,Z6800,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3430,Z6959,(R u1 Z99 1)⟩,⟨Z1117,Z4652,Z7695,Z1117⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u49 Z2527 49),Z6356,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3656,Z7118,(R Z322 u39 39)⟩,⟨(R u20 Z1218 20),(R Z4838 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨Z2768,(R Z6504 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z541 76),Z3855,Z7341,(R u76 Z541 76)⟩,⟨Z1401,Z5122,Z1401,Z1401⟩,⟨(R Z2185 u108 108),(R (R Z5852 u63 63) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2984,Z6676,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4367 u63 63) u127 127),Z7554,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5292,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R Z6075 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6821 u104 104),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R (R Z3285 u56 56) u63 63) 64),(R Z6849 u108 108),(R u1 Z15 1)⟩,⟨Z981,(R (R Z4468 u63 63) u127 127),Z7594,Z981⟩,⟨(R u29 Z1565 29),Z5441,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R Z6138 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3506,(R Z6994 u108 108),(R u20 Z160 20)⟩,⟨Z1143,(R (R Z4730 u63 63) u127 127),(R Z7748 u108 108),Z1143⟩,⟨Z1821,(R (R Z5586 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6403,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3726,Z7174,(R Z378 u16 16)⟩,⟨Z1323,(R Z4869 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2019 103),Z5740,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6550,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4002 u72 72),(R Z7493 u104 104),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u20 Z1431 20),Z5172,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R Z2238 u108 108),Z5982,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3024 u63 63),Z6732,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z6887,(R u65 Z32 65)⟩,⟨(R u20 Z1000 20),Z4546,Z7638,(R u20 Z1000 20)⟩,⟨(R u80 Z1646 80),Z5476,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2492 49),Z6194,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z249,Z3574,Z7055,Z249⟩,⟨Z1175,(R Z4799 u72 72),Z7785,Z1175⟩,⟨Z1837,Z5623,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3767,Z7227,(R Z482 u12 12)⟩,⟨Z1353,(R Z4901 u72 72),Z1353,Z1353⟩,⟨(R (R Z2054 u39 39) u56 56),Z5771,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),Z6592,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4170,Z7512,(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),Z5213,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2267 u12 12),Z6014,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 Z3053 64),Z6754,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3397,(R Z6924 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4599,(R Z7665 u104 104),(R u93 Z1076 93)⟩,⟨Z1736,Z5510,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6256,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3632,Z7097,(R Z295 u72 72)⟩,⟨Z1199,(R Z4821 u72 72),Z7835,Z1199⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5667,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),Z6476,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3823,Z7310,Z504⟩,⟨Z1382,Z5099,Z1382,Z1382⟩,⟨Z2157,Z5808,Z2157,Z2157⟩,⟨Z2959,(R Z6636 u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4318,Z7533,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6054,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3070 64),Z6806,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,Z6965,(R u1 Z103 1)⟩,⟨Z1121,Z4668,(R Z7706 u104 104),Z1121⟩,⟨(R Z1786 u39 39),Z5542,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),Z6360,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3677,Z7125,(R u103 Z344 103)⟩,⟨(R u120 Z1242 120),(R Z4844 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1948,Z5708,Z1948,Z1948⟩,⟨(R u120 Z2772 120),Z6512,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z545 76),Z3866,(R Z7346 u108 108),(R u76 Z545 76)⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨Z2189,(R (R Z5862 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2988,Z6690,Z2988,Z2988⟩⟩,⟨⟨Z908,Z4395,Z7567,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6082,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6825,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R (R Z6856 u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),Z4492,(R Z7607 u104 104),(R Z986 u84 84)⟩,⟨(R u93 Z1582 93),Z5454,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6148,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3528,(R Z7010 u104 104),(R (R Z190 u72 72) u84 84)⟩,⟨Z1147,(R Z4756 u72 72),(R Z7752 u108 108),Z1147⟩,⟨Z1825,Z5599,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6410,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3733,Z7205,(R u1 Z420 1)⟩,⟨Z1330,(R Z4874 u72 72),Z1330,Z1330⟩,⟨(R (R u103 Z2024 103) u104 104),Z5745,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6560,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4015 u72 72),Z7498,(R (R u76 Z615 76) u108 108)⟩,⟨Z1443,(R (R Z5177 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2243,Z5990,Z2243,Z2243⟩,⟨Z3033,Z6737,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,Z6891,(R u1 Z37 1)⟩,⟨(R u20 Z1004 20),(R (R Z4552 u63 63) u127 127),(R Z7644 u104 104),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z6210,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z262,Z3589,Z7083,Z262⟩,⟨Z1181,(R Z4804 u72 72),(R (R Z7799 u104 104) u108 108),Z1181⟩,⟨Z1843,(R (R Z5637 u63 63) u127 127),Z1843,Z1843⟩,⟨(R u120 Z2659 120),Z6450,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u76 Z488 76),Z3795,(R Z7241 u108 108),(R u76 Z488 76)⟩,⟨Z1357,Z5061,Z1357,Z1357⟩,⟨(R u109 Z2110 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z6606 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,(R (R Z4187 u63 63) u127 127),Z7516,Z714⟩,⟨(R u29 Z1483 29),Z5219,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),Z6022,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3058 64),Z6767,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z6948,(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4611,(R Z7670 u108 108),(R u93 Z1088 93)⟩,⟨Z1752,Z5522,Z1752,Z1752⟩,⟨(R u113 Z2518 113),Z6270,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3639,Z7102,(R Z299 u72 72)⟩,⟨Z1203,(R Z4827 u72 72),Z1203,Z1203⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5677,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2742,Z6484,Z2742,Z2742⟩⟩,⟨⟨Z525,Z3833,Z7314,Z525⟩,⟨Z1388,Z5108,Z1388,Z1388⟩,⟨Z2162,(R (R Z5816 u63 63) u127 127),Z2162,Z2162⟩,⟨Z2967,Z6654,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4336,(R Z7542 u104 104),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6060,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3082,(R Z6811 u108 108),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z6975 u108 108),(R u65 Z117 65)⟩,⟨Z1128,(R (R Z4689 u63 63) u127 127),(R Z7716 u108 108),Z1128⟩,⟨(R Z1791 u39 39),(R (R Z5550 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),Z6368,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3691,(R Z7138 u108 108),Z354⟩,⟨(R u93 Z1281 93),(R Z4849 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u120 Z2776 120),Z6520,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z551,Z3875,Z7364,Z551⟩,⟨Z1411,Z5146,Z1411,Z1411⟩,⟨Z2199,(R (R Z5872 u63 63) u127 127),Z2199,Z2199⟩,⟨Z2993,Z6717,Z2993,Z2993⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4419 u63 63) u127 127),Z7572,(R Z930 u84 84)⟩,⟨(R u93 Z1531 93),(R (R Z5311 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6094,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3173 64),(R Z6831 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R Z6861 u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z992 20),Z4516,Z7618,(R u20 Z992 20)⟩,⟨(R Z1604 u127 127),Z5459,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2440,Z6160,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z207 1),Z3536,(R Z7017 u108 108),(R u1 Z207 1)⟩,⟨Z1158,(R Z4763 u72 72),(R Z7770 u104 104),Z1158⟩,⟨Z1829,Z5606,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R Z6418 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3741,Z7209,Z455⟩,⟨Z1342,(R Z4886 u72 72),Z1342,Z1342⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5752 u63 63) u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 Z2870 120),(R Z6572 u104 104),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4042 u72 72),Z7503,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1451 76),Z5184,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2248,(R Z5998 u104 104),Z2248,Z2248⟩,⟨Z3045,(R Z6741 u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,Z6903,(R u1 Z41 1)⟩,⟨(R u20 Z1008 20),Z4556,(R Z7652 u104 104),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5493 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6222,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3613,(R Z7087 u104 104),Z281⟩,⟨Z1187,(R Z4810 u72 72),(R Z7805 u104 104),Z1187⟩,⟨Z1860,(R (R Z5646 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u120 Z2666 120),Z6458,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z496 76),Z3811,(R Z7269 u104 104),(R u76 Z496 76)⟩,⟨Z1362,Z5070,Z1362,Z1362⟩,⟨(R u109 Z2122 109),(R (R Z5787 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z6616 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4219,Z7522,(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z6036,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3062,Z6795,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3424,(R Z6952 u108 108),(R u1 Z89 1)⟩,⟨Z1108,(R (R Z4619 u63 63) u127 127),(R Z7690 u108 108),Z1108⟩,⟨Z1756,(R (R Z5531 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z6286,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z306,Z3645,Z7108,Z306⟩,⟨Z1209,(R Z4833 u72 72),Z1209,Z1209⟩,⟨Z1934,Z5690,Z1934,Z1934⟩,⟨(R Z2757 u56 56),Z6496,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z534 u12 12),Z3850,Z7326,(R Z534 u12 12)⟩,⟨Z1394,(R (R Z5114 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨Z2976,Z6662,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4358,(R Z7547 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5278,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨(R Z3100 u128 128),Z6816,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,Z6982,(R u65 Z127 65)⟩,⟨Z1134,(R (R Z4705 u63 63) u127 127),(R Z7733 u104 104),Z1134⟩,⟨Z1800,(R (R Z5558 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R Z6376 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3708,(R Z7146 u104 104),Z360⟩,⟨(R u93 Z1293 93),(R Z4857 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1971 u104 104),Z5723,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2780,(R Z6538 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z557,Z3879,(R Z7379 u108 108),Z557⟩,⟨(R u20 Z1415 20),Z5155,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,⟨Z2997,Z6721,Z2997,Z2997⟩⟩,⟨⟨Z934,Z4427,Z7578,Z934⟩,⟨(R u93 Z1535 93),Z5426,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6115,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),Z6836,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3277 64),Z6843,(R u1 Z6 1)⟩,⟨Z962,Z4459,Z7585,Z962⟩,⟨(R u29 Z1555 29),Z5437,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2381,Z6128,Z2381,Z2381⟩⟩,⟨⟨Z141,Z3500,Z6987,Z141⟩,⟨Z1140,(R (R Z4726 u63 63) u127 127),(R Z7742 u104 104),Z1140⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z372,Z3719,(R Z7155 u108 108),Z372⟩,⟨Z1316,(R Z4865 u72 72),Z1316,Z1316⟩,⟨(R Z1976 u104 104),Z5736,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6544 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z3990 u72 72),Z7490,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u20 Z1424 20),Z5162,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2235,Z5976,Z2235,Z2235⟩,⟨(R Z3021 u63 63),Z6726,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,Z6869,(R u65 Z29 65)⟩,⟨(R u20 Z997 20),Z4534,(R Z7635 u104 104),(R u20 Z997 20)⟩,⟨(R u80 Z1638 80),(R (R Z5472 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),Z6186,(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3566,Z7041,(R u65 Z233 65)⟩,⟨Z1171,(R Z4773 u72 72),(R Z7778 u108 108),Z1171⟩,⟨Z1834,(R (R Z5616 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z3763,Z7217,Z478⟩,⟨Z1349,(R Z4895 u72 72),Z1349,Z1349⟩,⟨Z2048,(R (R Z5760 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u120 (R Z2889 u104 104) 120),Z6582,(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4146,Z7508,(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),Z5210,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2259,Z6008,Z2259,Z2259⟩,⟨(R Z3050 u127 127),Z6751,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z6914,(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R Z4588 u63 63) u127 127),(R (R Z7660 u104 104) u108 108),(R u29 Z1044 29)⟩,⟨Z1733,(R (R Z5502 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6246,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3618,Z7093,Z292⟩,⟨Z1196,(R Z4817 u72 72),(R Z7823 u108 108),Z1196⟩,⟨(R (R Z1869 u104 104) u108 108),Z5658,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2682 49),Z6470,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z501 76),Z3820,Z7307,(R u76 Z501 76)⟩,⟨Z1374,Z5095,Z1374,Z1374⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨Z2952,(R Z6631 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4250 u63 63) u127 127),Z7529,(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),Z5249,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,Z6801,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,Z6960,(R u1 Z100 1)⟩,⟨Z1118,Z4655,(R Z7698 u108 108),Z1118⟩,⟨Z1762,Z5539,Z1762,Z1762⟩,⟨(R u49 Z2528 49),Z6357,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3660,(R Z7120 u104 104),(R Z323 u39 39)⟩,⟨Z1229,(R Z4839 u72 72),Z1229,Z1229⟩,⟨Z1945,(R (R Z5701 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2769,(R Z6506 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z542 76),Z3856,Z7343,(R u76 Z542 76)⟩,⟨Z1403,Z5124,Z1403,Z1403⟩,⟨(R Z2186 u108 108),(R (R Z5856 u63 63) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2985,Z6680,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4368 u63 63) u127 127),Z7555,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5295,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R Z6076 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6822 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R (R Z3289 u56 56) u63 63) 64),Z6850,(R u1 Z16 1)⟩,⟨(R Z983 u84 84),Z4470,(R Z7598 u108 108),(R Z983 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z6140 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3512,(R Z7001 u104 104),(R Z163 u12 12)⟩,⟨Z1144,(R (R Z4731 u63 63) u127 127),(R Z7749 u108 108),Z1144⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6404,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3727,Z7202,(R Z379 u16 16)⟩,⟨Z1327,(R Z4870 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2020 103),Z5741,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2817 120),Z6552,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4006 u72 72),(R Z7494 u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1436 u12 12),Z5173,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R Z2239 u108 108),Z5984,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3025 u63 63),Z6734,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,Z6888,(R u65 Z34 65)⟩,⟨(R u20 Z1001 20),Z4547,Z7640,(R u20 Z1001 20)⟩,⟨(R u80 Z1649 80),Z5478,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2493 49),(R Z6204 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z255,Z3575,Z7056,Z255⟩,⟨Z1177,(R Z4800 u72 72),Z7789,Z1177⟩,⟨Z1838,(R (R Z5624 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2626,Z6436,Z2626,Z2626⟩⟩,⟨⟨(R Z483 u12 12),Z3773,Z7235,(R Z483 u12 12)⟩,⟨Z1354,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1354,Z1354⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5773 u63 63) u127 127),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2893,Z6596,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z710 80),Z4178,Z7513,(R u80 Z710 80)⟩,⟨(R u29 Z1474 29),Z5215,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2268 u12 12),Z6016,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3054,(R Z6756 u104 104),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R Z6925 u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4602,(R Z7667 u108 108),(R u93 Z1077 93)⟩,⟨Z1737,Z5516,Z1737,Z1737⟩,⟨(R u113 Z2515 113),(R Z6262 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3633,(R Z7099 u104 104),(R Z296 u72 72)⟩,⟨Z1200,(R Z4823 u72 72),Z7840,Z1200⟩,⟨(R u109 Z1905 109),Z5670,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6478,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z510,Z3824,Z7311,Z510⟩,⟨Z1383,Z5100,Z1383,Z1383⟩,⟨Z2158,Z5809,Z2158,Z2158⟩,⟨Z2962,(R Z6642 u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z806 80),Z4322,(R (R Z7539 u104 104) u108 108),(R u80 Z806 80)⟩,⟨(R u93 Z1496 93),Z5259,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6055,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3071 64),Z6807,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,Z6971,(R u1 Z104 1)⟩,⟨Z1122,(R (R Z4671 u63 63) u127 127),(R Z7707 u104 104),Z1122⟩,⟨(R Z1787 u39 39),Z5544,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2549 113),Z6362,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3679,(R Z7129 u104 104),(R u103 Z345 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4846 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1949,Z5710,Z1949,Z1949⟩,⟨(R u120 Z2773 120),Z6514,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z547 76),Z3868,Z7351,(R u76 Z547 76)⟩,⟨Z1408,(R (R Z5137 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2193,Z5866,Z2193,Z2193⟩,⟨Z2989,Z6694,Z2989,Z2989⟩⟩,⟨⟨Z926,Z4396,Z7568,Z926⟩,⟨(R u93 Z1528 93),Z5304,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z6084,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6826,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z6857 u104 104),(R u65 Z21 65)⟩,⟨Z988,(R (R Z4510 u63 63) u127 127),(R Z7609 u104 104),Z988⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6150,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3530,(R Z7011 u104 104),Z194⟩,⟨Z1148,(R Z4757 u72 72),Z7756,Z1148⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,Z7206,(R u65 Z434 65)⟩,⟨Z1332,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1332,Z1332⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5746 u63 63) u127 127),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6562,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4023 u72 72),Z7499,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u76 Z1445 76),Z5178,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2244,Z5992,Z2244,Z2244⟩,⟨Z3034,Z6738,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R Z6893 u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z1005 20),Z4553,(R Z7645 u108 108),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5489,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),Z6212,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z263,Z3591,Z7084,Z263⟩,⟨Z1182,(R Z4806 u72 72),(R (R Z7800 u104 104) u108 108),Z1182⟩,⟨Z1847,(R (R Z5642 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u120 Z2660 120),Z6452,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z489 76),Z3797,Z7242,(R u76 Z489 76)⟩,⟨Z1358,Z5062,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z5781,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z6608 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z715,(R (R Z4188 u63 63) u127 127),Z7517,Z715⟩,⟨(R u93 Z1484 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6030,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3059 64),(R Z6771 u104 104),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,Z6949,(R u65 Z71 65)⟩,⟨Z1091,Z4614,Z7675,Z1091⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z6272,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3641,Z7104,Z300⟩,⟨Z1204,(R Z4828 u72 72),Z1204,Z1204⟩,⟨(R u109 Z1917 109),Z5678,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,Z6486,Z2743,Z2743⟩⟩,⟨⟨Z529,Z3843,Z7316,Z529⟩,⟨Z1390,Z5110,Z1390,Z1390⟩,⟨Z2170,Z5838,Z2170,Z2170⟩,⟨Z2970,Z6656,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4342,(R Z7543 u104 104),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1500,Z5270,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6062,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,Z6812,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,Z6976,(R u65 Z118 65)⟩,⟨Z1131,(R (R Z4690 u63 63) u127 127),Z7718,Z1131⟩,⟨(R u103 Z1796 103),Z5552,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),(R Z6370 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3692,Z7139,Z356⟩,⟨(R u93 Z1286 93),(R Z4852 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,(R (R Z5716 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2777,Z6524,Z2777,Z2777⟩⟩,⟨⟨Z554,Z3876,(R (R Z7370 u104 104) u108 108),Z554⟩,⟨Z1412,(R (R Z5147 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2209,Z5954,Z2209,Z2209⟩,⟨Z2994,Z6718,Z2994,Z2994⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4420 u63 63) u127 127),Z7573,(R Z931 u84 84)⟩,⟨(R u93 Z1532 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z6096,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,(R Z6832 u108 108),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z6863 u108 108),(R u65 Z25 65)⟩,⟨(R u20 Z993 20),Z4518,Z7620,(R u20 Z993 20)⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨(R u64 Z2441 64),Z6170,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,(R Z7020 u108 108),(R u65 Z221 65)⟩,⟨Z1160,(R Z4765 u72 72),(R Z7771 u104 104),Z1160⟩,⟨Z1830,(R (R Z5607 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R Z6420 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3756,Z7211,Z459⟩,⟨Z1343,(R Z4887 u72 72),Z1343,Z1343⟩,⟨(R u103 Z2029 103),Z5754,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2873 120),(R Z6574 u108 108),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4046 u63 63) u72 72) u127 127),(R Z7504 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1452,Z5185,Z1452,Z1452⟩,⟨Z2250,(R Z6000 u104 104),Z2250,Z2250⟩,⟨(R Z3046 u127 127),Z6742,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,Z6905,(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),Z4565,(R Z7653 u108 108),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6224,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3614,(R Z7088 u108 108),Z282⟩,⟨Z1191,(R Z4811 u72 72),(R Z7810 u104 104),Z1191⟩,⟨(R (R Z1865 u104 104) u108 108),Z5650,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2668,Z6460,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z497 76),Z3813,(R Z7273 u108 108),(R u76 Z497 76)⟩,⟨Z1366,(R (R Z5072 u63 63) u127 127),Z1366,Z1366⟩,⟨(R u109 Z2128 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R Z6620 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4233,(R Z7523 u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),Z5236,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6038,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3063 64),Z6796,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3425,Z6953,(R u1 Z90 1)⟩,⟨Z1111,(R (R Z4620 u63 63) u127 127),Z7691,Z1111⟩,⟨Z1757,Z5533,Z1757,Z1757⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z308,Z3647,(R Z7110 u104 104),Z308⟩,⟨(R u20 Z1212 20),(R Z4835 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1936,(R (R Z5692 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u120 Z2762 120),Z6498,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3852,Z7332,(R Z536 u12 12)⟩,⟨Z1395,Z5116,Z1395,Z1395⟩,⟨Z2182,(R (R Z5846 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4359,(R Z7548 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5280,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R Z6070 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6818,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z6983,(R u65 Z128 65)⟩,⟨Z1135,(R (R Z4706 u63 63) u127 127),(R Z7734 u108 108),Z1135⟩,⟨(R u103 Z1808 103),Z5567,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,Z3710,(R Z7149 u104 104),Z363⟩,⟨Z1304,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1304,Z1304⟩,⟨(R Z1972 u104 104),(R (R Z5724 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,(R Z6540 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z564,Z3881,(R Z7380 u108 108),Z564⟩,⟨Z1417,(R (R Z5156 u63 63) u127 127),Z1417,Z1417⟩,⟨Z2229,Z5962,Z2229,Z2229⟩,⟨Z2998,Z6722,Z2998,Z2998⟩⟩,⟨⟨Z936,Z4434,(R Z7580 u104 104),Z936⟩,⟨(R u93 Z1536 93),Z5428,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z6118,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3207 u128 128),Z6839,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41106 ok41106)
