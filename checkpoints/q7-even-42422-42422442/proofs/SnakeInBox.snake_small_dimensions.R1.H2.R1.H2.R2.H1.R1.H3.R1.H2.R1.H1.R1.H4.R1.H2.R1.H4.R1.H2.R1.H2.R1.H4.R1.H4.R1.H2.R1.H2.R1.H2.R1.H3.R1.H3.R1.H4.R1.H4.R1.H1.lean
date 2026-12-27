import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s38468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 9003074032256896827400) (lf 57349)) (node (lf 1297071879068287000) (lf 98961147322420) (lf 8707836088069808390212) (lf 1297071879068287000)) (node (lf 2056383) (lf 1144008871808172062) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 1062934733338279944) (lf 1990819) (lf 1990819))) (node (node (lf 11208417415) (lf 3211609) (lf 9002902902068126203924) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 116554675683395) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680003) (lf 783720900679024684) (lf 680003) (lf 680003)) (node (lf 7315693613) (lf 792718756635082774) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 783715955561054232) (lf 7305793448880598712356) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 810731500642664472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 95665028399150) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 1130533260654116912) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945346069) (lf 105564055535646) (lf 7969822198936891752496) (lf 48929945346069)) (node (lf 31339772698647) (lf 774704905331245084) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 105559559340096) (lf 778333) (lf 778333)) (node (lf 9408965512754617893054) (lf 5534689829625983565832) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335431) (lf 3408175) (lf 9445615748240659480588) (lf 1335431)) (node (lf 29140078338053) (lf 100066497658934) (lf 9445777909713082318918) (lf 29140078338053)) (node (lf 499757) (lf 963869282075574302) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 882790748511567884) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7969786155846221561878) (lf 7453250302387237781643)) (node (lf 90673421184014633310388236) (lf 139648916504688) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026937276495052932) (lf 864785691555921964) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503521126143666995246) (lf 828752501791981604) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83418980840614172431630340) (lf 89620398997528) (lf 9445777891021384646692) (lf 83418980840614172431630340)) (node (lf 105564995961004) (lf 864774696439644184) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510599237829) (lf 864790089333997620) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249001717) (lf 1071957876786708536) (lf 17249001717) (lf 17249001717))) (node (node (lf 48932092846089) (lf 13087014942) (lf 9002902917461288992816) (lf 48932092846089)) (node (lf 135802102669463) (lf 810733701276532764) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 963886874261880904) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 7969732104954111623176) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8560172033800502018062) (lf 2483200005)) (node (lf 127005875364007) (lf 105559559241763) (lf 9445840980998586548332) (lf 127005875364007)) (node (lf 4228243487) (lf 105559559241758) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 828747553117241358) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3342709) (lf 9445615753738217619478) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 810731499300306968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 954857685445673004) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084153393) (lf 1153059504323035172) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117110136283269) (lf 819740898585133084) (lf 7969822193439333613606) (lf 117110136283269)) (node (lf 64325255864371) (lf 1143997876692156440) (lf 64325255864371) (lf 64325255864371)) (node (lf 103366625961301253300994070) (lf 963869282746941492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248887001) (lf 1130538759554515012) (lf 17248887001) (lf 17248887001))) (node (node (lf 972878684850667656) (lf 864785690951942188) (lf 9445804919216218685488) (lf 972878684850667656)) (node (lf 3825655833) (lf 9371810766343270563868) (lf 3825655833) (lf 3825655833)) (node (lf 761885) (lf 963886876006727764) (lf 761885) (lf 761885)) (node (lf 3260681) (lf 7231916385199915925512) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 8707610881700160389140) (lf 1543577607)) (node (lf 7046750217) (lf 116553870311459) (lf 7046750217) (lf 7046750217)) (node (lf 96718788228421268288241712) (lf 116555749425182) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638249700) (lf 1130500273425743892) (lf 15638249700) (lf 15638249700))) (node (node (lf 9597722761) (lf 3359103) (lf 6789194542823244169252) (lf 9597722761)) (node (lf 91277957943850287122169894) (lf 7895981166252251250712) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153092) (lf 9371756733043346669614) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7852564533) (lf 1098969578946330662) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546408279848181766) (lf 85769423708188) (lf 9002902911963730853926) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 85766739050524) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 954863183003811894) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711438234930479196) (lf 1071984265065775208) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 990895282651873420) (lf 810743601377476654) (lf 9445705844422462865464) (lf 990895282651873420)) (node (lf 516157) (lf 963856088607408156) (lf 516157) (lf 516157)) (node (lf 942181) (lf 738675560167014408) (lf 942181) (lf 942181)) (node (lf 3162391) (lf 8560172030501967134728) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 9445804897225986129928) (lf 548871)) (node (lf 303139) (lf 98962489499700) (lf 8707908145663846449220) (lf 303139)) (node (lf 1400987) (lf 95662343831582) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 1098963530357309448) (lf 7047258149) (lf 7047258149))) (node (node (lf 1122313) (lf 3391835) (lf 9076861015148939018260) (lf 1122313)) (node (lf 11745452171) (lf 1144030862041055299) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 810742496027377708) (lf 1728707) (lf 1728707)) (node (lf 130307833233580) (lf 1130512368188047382) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1220629) (lf 819738699561877528) (lf 9002893903664964468772) (lf 1220629)) (node (lf 62125695688749) (lf 810731502253277208) (lf 62125695688749) (lf 62125695688749)) (node (lf 8929188018558074372242) (lf 95665028431918) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 1107982275759226928) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759301641) (lf 4832387102) (lf 9002839867066505691184) (lf 31337759301641)) (node (lf 65424633159703) (lf 7084333436405832597532) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 954868680561950784) (lf 778315) (lf 778315)) (node (lf 8658083905) (lf 9445399573259522048008) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1597579) (lf 3424565) (lf 8707908114877520871436) (lf 1597579)) (node (lf 125906229502117) (lf 1144014371850010678) (lf 9445804931310846591046) (lf 125906229502117)) (node (lf 12953559197) (lf 864791188308672542) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997285959254020) (lf 3457381) (lf 9076590800270807924758) (lf 9887652997285959254020)) (node (lf 97318390292645) (lf 6420169582758764707864) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 864785693971841068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114718439) (lf 891802896575283236) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235091) (lf 83570400452632) (lf 9445804912619148918820) (lf 117108257235091)) (node (lf 7717953587) (lf 864774698855563288) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406084) (lf 864790090944610356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001705) (lf 1130512371275055172) (lf 17249001705) (lf 17249001705))) (node (node (lf 119307280507029) (lf 13087146014) (lf 8707836077074692112432) (lf 119307280507029)) (node (lf 7010591510958326464662) (lf 819740898920677404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 117655261069384) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 9445471630853560107016) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8560262105793049591822) (lf 10000343173)) (node (lf 1035923583015338118) (lf 105564055928896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575599) (lf 116553870278686) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 1130512367651176462) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879698046982) (lf 3277175) (lf 8781623039076013375510) (lf 9961448981879698046982)) (node (lf 8707709976289488437388) (lf 83567984230424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 963864885774172204) (lf 57730333745161) (lf 57730333745161)) (node (lf 13577380161132323209264) (lf 828753601303609382) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 9002839861568947552294) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 9371900836136794882072) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1144013269855240244) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913527000) (lf 1044943975603830854) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 253979) (lf 107213927055404) (lf 7969876246530466807864) (lf 253979)) (node (lf 4362543129) (lf 85768350007324) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 117655261151318) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 8707655911099364409352) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 9445525680646158417940) (lf 2617368583)) (node (lf 3825508361) (lf 10939531340) (lf 3825508361) (lf 3825508361)) (node (lf 141300197728441) (lf 1144031961552699422) (lf 141300197728441) (lf 141300197728441)) (node (lf 13355938164705535279146) (lf 891797948303196180) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1450127) (lf 3473791) (lf 8560081973902582349860) (lf 1450127)) (node (lf 97318524510375) (lf 6641611576436974796824) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 819750796135940142) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662517) (lf 828759098861748272) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879239) (lf 94568939094046) (lf 8781623047872106397734) (lf 118207768879239)) (node (lf 134702591025301) (lf 85768349663260) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 9371909859828724056118) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711431637323710524) (lf 1108013062084804712) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 52228882882575) (lf 963865988708352046) (lf 9003074058645175894072) (lf 52228882882575)) (node (lf 516147) (lf 1144000075715575836) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 792718755695558664) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 7969885227341442498568) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 8707610877302113878028) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1144013272338382900) (lf 9445795923012080205892) (lf 1351843)) (node (lf 1548349) (lf 95663954444318) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 1153006725885853704) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778631) (lf 3318163) (lf 8707601875600417259542) (lf 10268778631)) (node (lf 26941055131685) (lf 7516979235) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042086981) (lf 810742498443296812) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 1062934734277804054) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 8707755005684329529380) (lf 29139004497941)) (node (lf 4362477613) (lf 819738699897421848) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 9371900848231422787630) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1130511270958104632) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410069) (lf 13086851102) (lf 7969876242132420296752) (lf 3825410069)) (node (lf 93696104703966975552176150) (lf 7895990175650529263644) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 963875880890449984) (lf 1827037) (lf 1827037)) (node (lf 8657969249) (lf 7969669054559328321544) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3473719) (lf 6789149494732342476814) (lf 1089541)) (node (lf 1026919682631049378) (lf 107215269199936) (lf 9076861052532334362712) (lf 1026919682631049378)) (node (lf 1564735) (lf 963870381587218462) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 1098963530625744908) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121271134789636) (lf 3244399) (lf 8560117995003019984918) (lf 9887797121271134789636)) (node (lf 97318390243469) (lf 702645109585575960) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430036103) (lf 94565516771372) (lf 14430036103) (lf 14430036103)) (node (lf 1144045712696983726) (lf 1044925283906158628) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339658901) (lf 85766403506204) (lf 7969786164642314584102) (lf 99516339658901)) (node (lf 12148170899) (lf 963853888912949272) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1144013269854912564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 1130531062973005892) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094446217) (lf 139651063988254) (lf 9445705840024416354352) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 819740901605031964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 116554675683404) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 9445795893325266255886) (lf 11074117765)) (node (lf 3825524773) (lf 1144021520621748288) (lf 3825524773) (lf 3825524773)) (node (lf 17114325167) (lf 139646433034270) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 1062934733740933134) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9076861016248450646038) (lf 9961448981879698046982)) (node (lf 61026184060971) (lf 83570400149528) (lf 61026184060971) (lf 61026184060971)) (node (lf 12175328511995280900106) (lf 6715425586424339398702) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577896691) (lf 891803996086911014) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 963856087935901724) (lf 7969876236634862157862) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 83570400690200) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 864791190456238134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153056760108089528) (lf 1044953871208480856) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269899) (lf 94564442988588) (lf 9445615772429915291704) (lf 1269899)) (node (lf 106115288719513) (lf 963856087936237596) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054815) (lf 698134917183275016) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 7305739390291907379208) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 8560117993903508357140) (lf 4765048839)) (node (lf 7046897713) (lf 10939662412) (lf 7046897713) (lf 7046897713)) (node (lf 1153027620231151800) (lf 6641611587432091074604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 1130531059751780372) (lf 16040943787) (lf 16040943787))) (node (node (lf 1450121) (lf 702645109250031640) (lf 9076590807967389319204) (lf 1450121)) (node (lf 131403384971431) (lf 783709903146827800) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827015) (lf 7822284274044454305838) (lf 1827015) (lf 1827015)) (node (lf 1103514964915290292) (lf 891809493645049904) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 819738705199775878) (lf 95662008287262) (lf 9076843010646034153510) (lf 819738705199775878)) (node (lf 9002857885867424759972) (lf 6641602571436743295004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 105558217130048) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093889002893308837950) (lf 1071986464089030764) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 6509813789) (lf 95668451278894) (lf 9445804923614265196600) (lf 6509813789)) (node (lf 1564861) (lf 819749693805658142) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 882790748243132424) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 9445624753240890982408) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 9445561705045130936332) (lf 1335429)) (node (lf 1351717) (lf 954863187500105782) (lf 9445831951809099235396) (lf 1351717)) (node (lf 4094074925) (lf 864790088797028382) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 747682759690207244) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3473761) (lf 9076545764274534137878) (lf 5033271307)) (node (lf 59926672416781) (lf 139646433230883) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 819749695282135084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856897071) (lf 747687708499165220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801187861) (lf 954846689523949592) (lf 8707836070477622345764) (lf 46732801187861)) (node (lf 106114751783085) (lf 819738701508034584) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762089264516544363790356) (lf 1144009971320225838) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310323415) (lf 1130522266074546232) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48932092846101) (lf 117653516083230) (lf 9445615768031868780592) (lf 48932092846101)) (node (lf 101717107957911) (lf 7084360458003596869660) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810587) (lf 1144019866925006912) (lf 1810587) (lf 1810587)) (node (lf 17249067201) (lf 6125057697579801018376) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 8781442890692871716878) (lf 4630585349)) (node (lf 1368103) (lf 954868679756505152) (lf 9076861061328427384936) (lf 1368103)) (node (lf 8523358271) (lf 105557948629022) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 738675560569667598) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246853) (lf 3457393) (lf 7305793441184017317910) (lf 10537246853)) (node (lf 103915460010125) (lf 702645112269930520) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 94564443062316) (lf 57729259987013) (lf 57729259987013)) (node (lf 70926084202601) (lf 1130533259848810532) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136316053) (lf 878296495806578716) (lf 9002803832771928522790) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 954846689524023320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 1144013269854945332) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985273) (lf 1130534361507938372) (lf 17248985273) (lf 17248985273))) (node (node (lf 828746454143238280) (lf 819749701120606252) (lf 8781713125362212110384) (lf 828746454143238280)) (node (lf 3825655861) (lf 7822284264148849655836) (lf 3825655861) (lf 3825655861)) (node (lf 761941) (lf 7516979276) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 9002758780282980319240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 8707601874500905631764) (lf 13221798021)) (node (lf 3288653833) (lf 10939531336) (lf 3288653833) (lf 3288653833)) (node (lf 4362543153) (lf 7516815390) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 698140415546802196) (lf 1908841) (lf 1908841))) (node (node (lf 1171591) (lf 3441021) (lf 7969741127546529169444) (lf 1171591)) (node (lf 25841409253391) (lf 6715389545532692463640) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 7822230230848925761582) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 85768349966364) (lf 9445615762534310641702) (lf 47830836371475)) (node (lf 93091568025198314593222676) (lf 783712100156686364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 100063074910262) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 1098997066737025112) (lf 2056427) (lf 2056427))) (node (node (lf 121506572181645) (lf 107213927350316) (lf 9445624779629170049080) (lf 121506572181645)) (node (lf 12953526453) (lf 7896161312436369653788) (lf 12953526453) (lf 12953526453)) (node (lf 2089183) (lf 698139315229851656) (lf 2089183) (lf 2089183)) (node (lf 3178773) (lf 9002839845076273135624) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 7305793440084505690132) (lf 13355786375)) (node (lf 3154485291) (lf 963886874261880867) (lf 3154485291) (lf 3154485291)) (node (lf 1597507) (lf 783720898263105580) (lf 1597507) (lf 1597507)) (node (lf 62129722712141) (lf 1107970730417373204) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3422740499) (lf 107212584501272) (lf 8560118002699601379364) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 783709905562746904) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958031) (lf 95662612480046) (lf 1958031) (lf 1958031)) (node (lf 69826975162455) (lf 1044931880975925296) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963870385950048390) (lf 100066497314846) (lf 9445795906519405789222) (lf 963870385950048390)) (node (lf 9002857885867424645268) (lf 774704902915325980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764505) (lf 105560633049152) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445881521099734106334) (lf 1099009161364930670) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362313753) (lf 864790095440904244) (lf 8707755023276515573828) (lf 4362313753)) (node (lf 2056381) (lf 954857684640038942) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 972862740790706184) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 9445705818034183798792) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9076861008551869251592) (lf 90117)) (node (lf 1297089471254331416) (lf 954862087988478004) (lf 9002983993249698086980) (lf 1297089471254331416)) (node (lf 1466539) (lf 810743593928343582) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 1130533257969762312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13355901063) (lf 3277145) (lf 8560262109091584475156) (lf 13355901063)) (node (lf 11745468587) (lf 116561319559252) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 9371729710346070769708) (lf 1614019) (lf 1614019)) (node (lf 7315497005) (lf 1130500273559961622) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 878297595049787416) (lf 7969876235535350530084) (lf 12013723795)) (node (lf 1450033) (lf 810731500911099928) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 1144009971320029230) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 1071953478740197424) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910025) (lf 105557613084702) (lf 8560118009296671146032) (lf 1677910025)) (node (lf 65424767508519) (lf 9371720694350722990108) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 105560633081920) (lf 761931) (lf 761931)) (node (lf 2105473) (lf 6493920521460625080328) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3457327) (lf 8560181039900245147660) (lf 1597575)) (node (lf 55528894341157) (lf 100062001127478) (lf 9076861042636729712710) (lf 55528894341157)) (node (lf 499741) (lf 98962489376798) (lf 499741) (lf 499741)) (node (lf 15906676901) (lf 891797947766325260) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3228003) (lf 8560081966206000955414) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 139651063988336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026937276495052932) (lf 7822284272944942678060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718443) (lf 1130504672546062372) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237060) (lf 83569326710808) (lf 9003074047650059616292) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 864790089602433076) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896681) (lf 1107986673805738040) (lf 16577896681) (lf 16577896681))) (node (node (lf 84628054252196339615170568) (lf 7516479518) (lf 9076689893756261417008) (lf 84628054252196339615170568)) (node (lf 100617327796375) (lf 810733702350274588) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 116554675683400) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 8560027915313891016712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8707745986390446866446) (lf 4630683653)) (node (lf 127005875298439) (lf 105564055797824) (lf 127005875298439) (lf 127005875298439)) (node (lf 8523341871) (lf 105560632983582) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 882790748645785614) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3211639) (lf 8560181045397803286550) (lf 1171471)) (node (lf 8707655931444491223180) (lf 819738698689265688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 954857686519414828) (lf 57730333745221) (lf 57730333745221)) (node (lf 111225898279995991999184944) (lf 792724797103849499) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6641530511650192507012) (lf 878301993364799516) (lf 8560118003799113007142) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 7896161310237346398232) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 963869283820683316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248886969) (lf 1153059506470518852) (lf 17248886969) (lf 17248886969))) (node (node (lf 972878684850651272) (lf 878307491996762156) (lf 9445831940813982957616) (lf 972878684850651272)) (node (lf 4362543157) (lf 85767007830044) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 116555749523540) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 7305703361494888349704) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 6789194534027151147028) (lf 2617319431)) (node (lf 3825606693) (lf 116553870311491) (lf 3825606693) (lf 3825606693)) (node (lf 141300197744825) (lf 1144030862041055262) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925227) (lf 828747553519894548) (lf 1925227) (lf 1925227))) (node (node (lf 1171597) (lf 3383707) (lf 7231916400593078714404) (lf 1171597)) (node (lf 91277957880799342247591950) (lf 774702705234247704) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249052438445024641036) (lf 819750794525327406) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852433461) (lf 1107976778201088038) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834835) (lf 107212853608476) (lf 9445624769733565399078) (lf 100615582834835)) (node (lf 103916265447573) (lf 85767007485980) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 954863184077553718) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711438234930479164) (lf 1130534363923857512) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 8707908139066776682552) (lf 8117414155484147122316)) (node (lf 499763) (lf 963856089681149980) (lf 499763) (lf 499763)) (node (lf 843811) (lf 1130493675550572552) (lf 843811) (lf 843811)) (node (lf 3211543) (lf 8707745983091911983112) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 6789068428839538032652) (lf 155659)) (node (lf 319523) (lf 107214464090164) (lf 9445777908613570691140) (lf 319523)) (node (lf 2056363) (lf 95662612267038) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 1130537656016338952) (lf 7315693637) (lf 7315693637))) (node (node (lf 4899020807) (lf 3440987) (lf 9445795896623801139220) (lf 4899020807)) (node (lf 15772016811) (lf 117654187327555) (lf 15772016811) (lf 15772016811)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 15906717868) (lf 972862741730230294) (lf 15906717868) (lf 15906717868))) (node (node (lf 29138736029715) (lf 864774695634100248) (lf 9445615761434799013924) (lf 29138736029715)) (node (lf 4362477615) (lf 810731503327019032) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 7896161322331974303790) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 1153018272033013808) (lf 17114783959) (lf 17114783959))) (node (node (lf 48929945346057) (lf 13086818334) (lf 9076626843361478115376) (lf 48929945346057)) (node (lf 93694038668630720082395158) (lf 783712101901647900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778267) (lf 954868681635692608) (lf 778267) (lf 778267)) (node (lf 70927023743073) (lf 6493929528659879837704) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335443) (lf 3359031) (lf 9076861010750892507148) (lf 1335443)) (node (lf 125905692565637) (lf 105557948629027) (lf 9445831952908610863174) (lf 125905692565637)) (node (lf 12685058221) (lf 100060390408222) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041038983332) (lf 1130531059214909452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 9445525681745670045718) (lf 9887797112474035109892)) (node (lf 130304007577771) (lf 6641530511643681980440) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821732469624815622) (lf 9371810775139363586092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 1130512369127571492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 1144003925751349272) (lf 9445831934216913190948) (lf 99516339626131)) (node (lf 3691405331) (lf 9371810764144247308312) (lf 3691405331) (lf 3691405331)) (node (lf 8117540287063797563540) (lf 864790092018352180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001689) (lf 972885282054144068) (lf 17249001689) (lf 17249001689))) (node (node (lf 101715094462601) (lf 139646432731166) (lf 8781623053369664536624) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 819740899189112860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 7516979272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 6494001586253917896712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 8781623034677966864398) (lf 11074084997)) (node (lf 1035927981061849222) (lf 105560633008192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114341567) (lf 117653516124190) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 972862741193359374) (lf 16577847527) (lf 16577847527))) (node (node (lf 1215988393071165446) (lf 3309943) (lf 9445705825730765193238) (lf 1215988393071165446)) (node (lf 1433647) (lf 954846689523646488) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 94565516967980) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188991536) (lf 1130504672680280102) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7822230220957683957892) (lf 85766739353628) (lf 9076626837863919976486) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 963853889584152600) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 864791188845625398) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 1130531063107223622) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 221203) (lf 963864884028997667) (lf 8560172056890246201400) (lf 221203)) (node (lf 106115288719541) (lf 85769423749148) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 1144031961552781398) (lf 8523620447) (lf 8523620447)) (node (lf 3260685) (lf 9002803816279254106120) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764852231) (lf 3440973) (lf 7231952420594004721684) (lf 4764852231)) (node (lf 7046897701) (lf 6443073603) (lf 7046897701) (lf 7046897701)) (node (lf 141300197695665) (lf 7516979230) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 1130512368053829652) (lf 16040960235) (lf 16040960235))) (node (node (lf 11879424137) (lf 3506559) (lf 8707655926492527198244) (lf 11879424137)) (node (lf 105015240155303) (lf 6715398552731947221016) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601103884) (lf 819750797209681966) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443547861) (lf 1130504673351368752) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782161559) (lf 94562496643102) (lf 9002983976757023670310) (lf 118209782161559)) (node (lf 103915996881045) (lf 85769423405084) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972287513) (lf 100063075106870) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089087) (lf 1130538761970434152) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 95668451147822) (lf 9076861034940148318264) (lf 86441664369572064459407374)) (node (lf 516139) (lf 1144000075715706908) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 1130500272620437512) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 8560181037701221892104) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 9445525676248111906828) (lf 1106053)) (node (lf 1368227) (lf 864791194952532022) (lf 9003083072441500418116) (lf 1368227)) (node (lf 4362575925) (lf 95665028186142) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 1153059502443986952) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778629) (lf 3375457) (lf 9445471638550141501462) (lf 10268778629)) (node (lf 24741897609229) (lf 10939662432) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412128261) (lf 9371756731943835041836) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826572574827) (lf 1098963531296833558) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46731190542357) (lf 83567716098072) (lf 9002902910864219226148) (lf 46731190542357)) (node (lf 7583703085) (lf 819738700165857304) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610133) (lf 963865984212058158) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 891813891691561016) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972893717) (lf 116553870237726) (lf 8560172052492199690288) (lf 5972893717)) (node (lf 93696104730989123407757334) (lf 783712103512260636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 9371909865326282195008) (lf 1810643) (lf 1810643)) (node (lf 8657969217) (lf 8559964864919107715080) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 872488965) (lf 3506487) (lf 7969741115451901263886) (lf 872488965)) (node (lf 1026915284114751620) (lf 105558217064483) (lf 9445795934007196483672) (lf 1026915284114751620)) (node (lf 4362592311) (lf 100062001020958) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 1107970729880502284) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537246859) (lf 3285391) (lf 8707691947592964833302) (lf 10537246859)) (node (lf 130304007577765) (lf 702645109854011416) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503777927) (lf 1144008871808401452) (lf 15503777927) (lf 15503777927)) (node (lf 62129856946281) (lf 1130531060825522212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 107212852936732) (lf 8560081975002093977638) (lf 117108525703317)) (node (lf 16308936883) (lf 83569326751768) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 954862082686812212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577667257) (lf 1062957274601717828) (lf 16577667257) (lf 16577667257))) (node (node (lf 119307280490633) (lf 783720904101576748) (lf 8707908134668730171440) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 9371765730346996776988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 116555749425228) (lf 794717) (lf 794717)) (node (lf 3416479) (lf 7969741112153366380552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 6789077440436839301140) (lf 13221601413)) (node (lf 2617548809) (lf 13086851144) (lf 2617548809) (lf 2617548809)) (node (lf 1581121) (lf 116553870311454) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1130534357884059662) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3375485) (lf 9445795897723312766998) (lf 11745222795)) (node (lf 26941189316623) (lf 1143997876691779608) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925323) (lf 7084360467899201519662) (lf 1925323) (lf 1925323)) (node (lf 16577880275) (lf 1130512369261789222) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 963856087936163868) (lf 8560172046994641551398) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 1143997876692320280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 864791191529979958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153055660596461752) (lf 1130531064315183192) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1286173) (lf 107213927219244) (lf 8560181064089500958776) (lf 1286173)) (node (lf 12953526455) (lf 85768350040092) (lf 12953526455) (lf 12953526455)) (node (lf 8523603999) (lf 1130480481410842632) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 7969822176946659196936) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 8707691946493453205524) (lf 9597689991)) (node (lf 7046832137) (lf 13087146060) (lf 7046832137) (lf 7046832137)) (node (lf 1153027620231151792) (lf 6715398563727063498796) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9224444023324234301610) (lf 1062934734143586324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96766553849992) (lf 878287699444989976) (lf 9445525689442251440164) (lf 96766553849992)) (node (lf 131404458746023) (lf 7822203197156533583896) (lf 131404458746023) (lf 131404458746023)) (node (lf 1958087) (lf 7896071250339426730030) (lf 1958087) (lf 1958087)) (node (lf 2023543) (lf 1130512369932877872) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 107214061027358) (lf 9445777892120896274470) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 6715389547731715719196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 954868679756546112) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093889002892771967038) (lf 1108015261108060268) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 4362330137) (lf 1144009973803499566) (lf 9445831945212029468728) (lf 4362330137)) (node (lf 1548467) (lf 864785690750451742) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1130511267736879112) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8560262102494514708488) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 7305793435686459179020) (lf 1597573)) (node (lf 3557138469) (lf 954863182198366262) (lf 8560262136579375169606) (lf 3557138469)) (node (lf 4094074909) (lf 98960878764062) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 792718755963994124) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3490145) (lf 9445480645749396258838) (lf 5033287691)) (node (lf 59926403915789) (lf 139648916504672) (lf 59926403915789) (lf 59926403915789)) (node (lf 125358554259650) (lf 819749696624312364) (lf 125358554259650) (lf 125358554259650)) (node (lf 69826572574767) (lf 1130494776941264932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801122309) (lf 963853888912908312) (lf 9002983975657512042532) (lf 46732801122309)) (node (lf 11879702701) (lf 819738702581776408) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 1144009971320356910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323383) (lf 1044936279022436408) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825410057) (lf 117660831105054) (lf 7969885249331675054128) (lf 3825410057)) (node (lf 105015777091751) (lf 810733699665920028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 6443073608) (lf 1827027) (lf 1827027)) (node (lf 17249059008) (lf 6493992579054663139336) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 8707691943194918322190) (lf 1409392645)) (node (lf 3691372583) (lf 954870336271843392) (lf 9445795942803289505896) (lf 3691372583)) (node (lf 4228309039) (lf 105558217064478) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 747682759824424974) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 3482023) (lf 8560172038198548529174) (lf 11610988677)) (node (lf 130304812884133) (lf 9371648634557661675544) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 94565516804140) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 1071946881670430756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626117) (lf 783712101566103580) (lf 9076590809066900946982) (lf 99516339626117)) (node (lf 1482805) (lf 963853888912982040) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 954862083492184116) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443580633) (lf 1098986071620747332) (lf 16443580633) (lf 16443580633))) (node (node (lf 972861642219094152) (lf 819749694678155308) (lf 9003074054247129382960) (lf 972861642219094152)) (node (lf 31339772813337) (lf 7896071240443822080028) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 139646433230924) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9076545756577952743432) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 6494001592850987663380) (lf 7231862348606289805445)) (node (lf 7046832167) (lf 6443040835) (lf 7046832167) (lf 7046832167)) (node (lf 70922862534705) (lf 139646433067038) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047274569) (lf 738675560972320788) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433743) (lf 3473789) (lf 8560036937906308562980) (lf 1433743)) (node (lf 61026049810447) (lf 7084324427007554584600) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 7896017207143898185774) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679253) (lf 1130531060959739942) (lf 7852679253) (lf 7852679253))) (node (node (lf 47832447049751) (lf 107212853477404) (lf 7969885243834116915238) (lf 47832447049751)) (node (lf 101716973740197) (lf 810733698323562524) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1144014369366540342) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658002029) (lf 1153059507812696152) (lf 8658002029) (lf 8658002029))) (node (node (lf 846763051944411276) (lf 1144008874291871788) (lf 8560262128882793775160) (lf 846763051944411276)) (node (lf 12416622745) (lf 954848889352650780) (lf 12416622745) (lf 12416622745)) (node (lf 6510338137) (lf 1130484879457419272) (lf 6510338137) (lf 6510338137)) (node (lf 3195157) (lf 9445561702846107680776) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 3020251147) (lf 963886874261880899) (lf 3020251147) (lf 3020251147)) (node (lf 565315) (lf 7822203208151649861676) (lf 565315) (lf 565315)) (node (lf 7584194637) (lf 1153059503249293332) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570224147) (lf 774708756306296856) (lf 8707691955289546227748) (lf 5570224147)) (node (lf 8781442908838841073806) (lf 9371729699350954491928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 954858784151896110) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975031351) (lf 1130531061630828592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 100060054863902) (lf 9445831935316424818726) (lf 1253401)) (node (lf 1499191) (lf 7822194192156302082076) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 1144019866924679232) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106302) (lf 1108016360619688046) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509797401) (lf 864790088998453300) (lf 9002902928456405270596) (lf 6509797401)) (node (lf 1564851) (lf 963864884028997662) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 1130522262853320712) (lf 1925315) (lf 1925315)) (node (lf 3211553) (lf 8707908112678497615880) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 9445795890026731372552) (lf 548869)) (node (lf 1297089473536049176) (lf 954862082686738484) (lf 9076770969544670511172) (lf 1297089473536049176)) (node (lf 1466523) (lf 819750793317302302) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 1071941932593037320) (lf 1876069) (lf 1876069))) (node (node (lf 13356032135) (lf 3293529) (lf 9003056024455457079316) (lf 13356032135)) (node (lf 11611234443) (lf 116559172206676) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 15906717924) (lf 882790749182656534) (lf 15906717924) (lf 15906717924))) (node (node (lf 14161207443) (lf 810737553325326360) (lf 8560172045895129923620) (lf 14161207443)) (node (lf 3288719405) (lf 7822230218754297856024) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 954858784151928878) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 1130534360165761072) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410071) (lf 107215269134366) (lf 8707691961886615994416) (lf 3825410071)) (node (lf 65424767508503) (lf 6641611578635998052380) (lf 65424767508503) (lf 65424767508503)) (node (lf 761883) (lf 1144019866924712000) (lf 761883) (lf 761883)) (node (lf 8658083953) (lf 6789068426640514777096) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1204363) (lf 3375413) (lf 8560262104693537964044) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 107214598307894) (lf 9445795924111591833670) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 98963563118622) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 1130512367516958732) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 3309923) (lf 8707655918795945803798) (lf 24740957888523)) (node (lf 90673421238057828838834188) (lf 702645106767003672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630279) (lf 7896071249239915102252) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 882795697320525860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657363) (lf 107212585041944) (lf 9076861023945032040484) (lf 86321931657363)) (node (lf 3691421747) (lf 7896071238244798824472) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 7822284277342989189172) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896665) (lf 1153059505665212472) (lf 16577896665) (lf 16577896665))) (node (node (lf 84122774184073) (lf 10939662366) (lf 9445624775231123537968) (lf 84122774184073)) (node (lf 105015642742935) (lf 9371756723147742019612) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 116555749425224) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 8707601867903835865096) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 9445615749340171108366) (lf 4630814725)) (node (lf 819750800901554310) (lf 105559559266368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341855) (lf 1144019866924613662) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 1130511268139532302) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 3228023) (lf 8560262110191096102934) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 864774695634059288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 9371900847131911159852) (lf 48933166948361) (lf 48933166948361)) (node (lf 13577312605488510992432) (lf 792724804284579878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7822122132367603810436) (lf 864780749122306076) (lf 8707691956389057855526) (lf 7822122132367603810436)) (node (lf 64324987412517) (lf 954846690329395224) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 98963563479092) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248755897) (lf 972886381565771846) (lf 17248755897) (lf 17248755897))) (node (node (lf 1269787) (lf 107213927022636) (lf 9445840948013237714992) (lf 1269787)) (node (lf 35737953542169) (lf 954848888547246108) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832795804) (lf 1144030862041153620) (lf 14832795804) (lf 14832795804)) (node (lf 3178765) (lf 7969786148149640167432) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 7969786154746709934100) (lf 4764803079)) (node (lf 3288637449) (lf 116561319460940) (lf 3288637449) (lf 3288637449)) (node (lf 141300197744817) (lf 117654187327518) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 882786895388696596) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879440521) (lf 3408255) (lf 7305703376888051138596) (lf 11879440521)) (node (lf 91277957943850287122169870) (lf 774702706307989528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124496039062568972) (lf 7822239238048180518958) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13724904574675183108148) (lf 1153012774474874918) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879251) (lf 1144000075715338268) (lf 8560262118987189125158) (lf 118207768879251)) (node (lf 101716973625493) (lf 954848888546902044) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 963870382258569270) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711438234930348092) (lf 1099005862830047336) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 2080563215) (lf 954858789453594670) (lf 9445777902016500924472) (lf 2080563215)) (node (lf 499755) (lf 9371909845535072895004) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 747682759421771784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277079) (lf 9002893888271801679880) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 9445471633052583362572) (lf 286731)) (node (lf 352291) (lf 98966986162228) (lf 8781713136357328388164) (lf 352291)) (node (lf 2056347) (lf 954858784151683102) (lf 2056347) (lf 2056347)) (node (lf 7315693605) (lf 1107970729612066824) (lf 7315693605) (lf 7315693605))) (node (node (lf 4899151881) (lf 3473755) (lf 6493992586751244533782) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 117660831187030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 7896017206044386557996) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307833233580) (lf 1044920335768289302) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465171) (lf 864780748853870616) (lf 7969885242734605287460) (lf 29139004465171)) (node (lf 7583703087) (lf 9371756720948718764056) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369477) (lf 954858784957300782) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783927) (lf 1153059505128341552) (lf 17114783927) (lf 17114783927))) (node (node (lf 48932092846103) (lf 10939367454) (lf 9445561724836340236336) (lf 48932092846103)) (node (lf 93696104730989123407855654) (lf 783712102170083356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 9371900858127027437632) (lf 680011) (lf 680011)) (node (lf 70927023743041) (lf 6789077433839769534472) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597587) (lf 3408183) (lf 9445795892225754628108) (lf 1597587)) (node (lf 125906229436549) (lf 105564055601216) (lf 8707908156658962727000) (lf 125906229436549)) (node (lf 12685058205) (lf 100060658843678) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3359083) (lf 7231952421693516349462) (lf 9887797121270128132100)) (node (lf 130303739125925) (lf 6715317487938654404632) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504384708614) (lf 94563100852268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 972867689868099620) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 1143997876692082712) (lf 6789194543922755797030) (lf 117108525670547)) (node (lf 7717969971) (lf 83567984574488) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 98962489540660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001657) (lf 1130522266879852612) (lf 17249001657) (lf 17249001657))) (node (node (lf 119307280507017) (lf 139648916504606) (lf 9002983982254581809200) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 7822239228152575868956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 139646433230920) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 6789149491433807593480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 8707908115977032499214) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 107215269527616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 6443040798) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 1044920335231418382) (lf 16040911047) (lf 16040911047))) (node (node (lf 1215997189164187654) (lf 3449251) (lf 8707908120375079010326) (lf 1215997189164187654)) (node (lf 26941189349415) (lf 963853888912605208) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181279307) (lf 1144008871808598060) (lf 7181279307) (lf 7181279307)) (node (lf 7986913395) (lf 882796796832153638) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309060) (lf 85767007789084) (lf 9445561719338782097446) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 963853890657894424) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 864791189114060854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913395896) (lf 1062958374113345606) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1286299) (lf 963864884029186092) (lf 8707746009480191049784) (lf 1286299)) (node (lf 101717107974297) (lf 1144000075715379228) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 1144031961552912470) (lf 6510338079) (lf 6510338079)) (node (lf 3293453) (lf 9445525674049088651272) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 7305739396888977145876) (lf 2617434119)) (node (lf 7046733833) (lf 13087014988) (lf 7046733833) (lf 7046733833)) (node (lf 869299194305118384) (lf 139646433230878) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726091) (lf 972862741596012564) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155209) (lf 3539327) (lf 8781442902787499622436) (lf 1155209)) (node (lf 97318524477583) (lf 7084333434206809341976) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663175) (lf 864786790799114286) (lf 1663175) (lf 1663175)) (node (lf 16443547829) (lf 882802294390292528) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145171) (lf 107213926793246) (lf 9445705834526858215462) (lf 118209782145171)) (node (lf 134702322458773) (lf 1144000075715035164) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 1144014369366736950) (lf 53332287234073) (lf 53332287234073)) (node (lf 70927023792239) (lf 1153059508886437992) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 2080612377) (lf 95663954616366) (lf 9445795916415010439224) (lf 2080612377)) (node (lf 417835) (lf 783720896249823262) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 828747552714588168) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 8707754990291166740488) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 7231952416195958210572) (lf 1138821)) (node (lf 1400995) (lf 100066497495094) (lf 9445804930211334963268) (lf 1400995)) (node (lf 4362575917) (lf 1144009971319816222) (lf 4362575917) (lf 4362575917)) (node (lf 107598678076773038304034852) (lf 698139315498287116) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 83572078723204) (lf 3408225) (lf 6494001593950499291158) (lf 83572078723204)) (node (lf 26941055082509) (lf 7516979267) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 7084369473998944649260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929839) (lf 1107970730551590934) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801155093) (lf 83567984533528) (lf 9445624768634053771300) (lf 46732801155093)) (node (lf 62126769446957) (lf 7822239225953552613400) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 963865985285799982) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 1130512370469748792) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759285257) (lf 116561319460894) (lf 8707746005082144538672) (lf 31337759285257)) (node (lf 93696104730988573316399126) (lf 783712104586002460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 105560633245760) (lf 1810635) (lf 1810635)) (node (lf 8657838145) (lf 8707538817509052563464) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 6789194530728616263694) (lf 1409359877)) (node (lf 1026919682161262724) (lf 105558217089088) (lf 9445804941206451241048) (lf 1026919682161262724)) (node (lf 4362592303) (lf 100063074762782) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 1153006726154289164) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988683) (lf 3375473) (lf 8781478923887937257494) (lf 11610988683)) (node (lf 130304812916909) (lf 7895909108658213191704) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575395639430) (lf 954857684640301100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084202605) (lf 1062939679260966939) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190661) (lf 774708756574732316) (lf 8707655927592038826022) (lf 99516071190661)) (node (lf 12282388627) (lf 83570400493592) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 98962489573428) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 1130533261996294212) (lf 17248985321) (lf 17248985321))) (node (node (lf 119309428007061) (lf 878297596391964716) (lf 9003056039848619868208) (lf 119309428007061)) (node (lf 1515577) (lf 864776895194464284) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 1144030862041055308) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 8560036922513145774088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 9445408587055846572052) (lf 11074183301)) (node (lf 7046750245) (lf 117658683621448) (lf 7046750245) (lf 7046750245)) (node (lf 4362592313) (lf 117653516156958) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 1098963530759962638) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171595) (lf 3391869) (lf 6494001601647080685604) (lf 1171595)) (node (lf 61026184060967) (lf 6420241640352802766872) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663115) (lf 810743595270570030) (lf 1663115) (lf 1663115)) (node (lf 16309182643) (lf 972868789379727398) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447000599) (lf 963877533110681628) (lf 8707745999584586399782) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 1143997876692451352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 9371810780636921724982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 1062968269717995608) (lf 2089211) (lf 2089211))) (node (node (lf 1946329101) (lf 94568939651116) (lf 8707755016679445807160) (lf 1946329101)) (node (lf 12416639129) (lf 85769423781916) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 698136016694919176) (lf 1827031) (lf 1827031)) (node (lf 3260687) (lf 8560117987306438590472) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 9002839851673342902292) (lf 10134560903)) (node (lf 7046897673) (lf 139646433067075) (lf 7046897673) (lf 7046897673)) (node (lf 1153027620231119024) (lf 7084333445201925619756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941613) (lf 1071941933398343700) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 89620398456856) (lf 7305739405685070168100) (lf 1204243)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 1630351) (lf 864786792409727022) (lf 1630351) (lf 1630351)) (node (lf 69826975260759) (lf 972874286937866288) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870386017198226) (lf 98966985670686) (lf 9003074048749571244070) (lf 963870386017198226)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210304249880) (lf 963875879145504832) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884494345342271550) (lf 1130538762238869612) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6509813785) (lf 819754099167117364) (lf 7969885260326791331908) (lf 6509813785)) (node (lf 1548459) (lf 94562832187422) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 891797947497889800) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 8707836055084459556872) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 7969876222341210996748) (lf 1138823)) (node (lf 6778363941) (lf 963870386754863158) (lf 8707836089169320017990) (lf 6778363941)) (node (lf 499765) (lf 98961147199518) (lf 499765) (lf 499765)) (node (lf 15638241445) (lf 1130500272888872972) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3514795) (lf 6789194535126662774806) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 139646433230915) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 116561454579844) (lf 819749697698054188) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438324271) (lf 792723704772952100) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83417800140907063963435012) (lf 963877532842246168) (lf 9445705833427346587684) (lf 83417800140907063963435012)) (node (lf 12953460911) (lf 9371765728147973521432) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726246480931749908) (lf 819754094670823476) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310192311) (lf 1130531062167699512) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972893705) (lf 10939531294) (lf 8560181059691454447664) (lf 5972893705)) (node (lf 101717107859607) (lf 810733699934355484) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 7516815432) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 6789140484234552836104) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 9445561706144642564110) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 9076870070726705397868) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 954868679756480542) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 792718756098211854) (lf 7986798663) (lf 7986798663))) (node (node (lf 11611119757) (lf 3277173) (lf 8707745990788493377558) (lf 11611119757)) (node (lf 130303739076749) (lf 774702701744472088) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 1144008871808434220) (lf 57730333745223) (lf 57730333745223)) (node (lf 70926084202545) (lf 1107975678689460260) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117108525670533) (lf 878297595318222876) (lf 9445525690541763067942) (lf 117108525670533)) (node (lf 31339638579237) (lf 83569326784536) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 954862084565925940) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 1130537660042870852) (lf 16443580601) (lf 16443580601))) (node (node (lf 972878684850667668) (lf 864785690750451747) (lf 9076861030542101807152) (lf 972878684850667668)) (node (lf 4362543159) (lf 864776896805077020) (lf 4362543159) (lf 4362543159)) (node (lf 761933) (lf 139646433361996) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 9445480638052814864392) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3260743) (lf 6789149498030877360148) (lf 1105927)) (node (lf 3825524745) (lf 13087014984) (lf 3825524745) (lf 3825524745)) (node (lf 8657575993) (lf 963886874261880862) (lf 8657575993) (lf 8657575993)) (node (lf 7584161865) (lf 747682760227078164) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222795) (lf 3506557) (lf 8707610890496253411364) (lf 11745222795)) (node (lf 61026049777679) (lf 774702703623634968) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 810743596881182766) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679221) (lf 1062940781927301158) (lf 7852679221) (lf 7852679221))) (node (node (lf 84023517438318590189256710) (lf 85769423446044) (lf 8560181054193896308774) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 819740897712521244) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603593) (lf 100062001201206) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852630109) (lf 1062977065811017832) (lf 7852630109) (lf 7852630109))) (node (node (lf 990878240020267148) (lf 1144008871808360492) (lf 8707836081472738623544) (lf 990878240020267148)) (node (lf 12953526425) (lf 954848890426392604) (lf 12953526425) (lf 12953526425)) (node (lf 8657838169) (lf 698140414741495816) (lf 8657838169) (lf 8657838169)) (node (lf 3277077) (lf 7305793433487435923464) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 7181017131) (lf 963886881576763476) (lf 7181017131) (lf 7181017131)) (node (lf 581699) (lf 7895990184446622285868) (lf 581699) (lf 581699)) (node (lf 7584194605) (lf 738675561106538518) (lf 7584194605) (lf 7584194605))) (node (node (lf 82814444134824463330082835) (lf 774702703288090648) (lf 9002839860469435924516) (lf 82814444134824463330082835)) (node (lf 8781505959783715651726) (lf 6715425574329711493144) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 963865983540854830) (lf 5839167571) (lf 5839167571)) (node (lf 65427854778423) (lf 1062946276330831899) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1677910037) (lf 107214597963806) (lf 7231952435987167510576) (lf 1677910037)) (node (lf 31339772796967) (lf 7895981168451274506268) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 954868679756578880) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 1153059509691744372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6510092317) (lf 878307492533633076) (lf 9445624786226239815748) (lf 6510092317)) (node (lf 1564843) (lf 94564442800158) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 1044920334828765192) (lf 1925283) (lf 1925283)) (node (lf 3277089) (lf 9076842994153359736840) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 9003083039456151584776) (lf 90119)) (node (lf 1297089473536032792) (lf 98966986031156) (lf 9445705851019532632132) (lf 1297089473536032792)) (node (lf 2056371) (lf 864786790262095902) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 1130534357481406472) (lf 7047258181) (lf 7047258181))) (node (node (lf 7305658333200028598407) (lf 3359067) (lf 9003074038853966594068) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 116555749425219) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 810742495758942252) (lf 1663171) (lf 1663171)) (node (lf 130307833233580) (lf 1130511268676403222) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7748434236364146507923) (lf 819744752580083736) (lf 8707745998485074772004) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 7896017195049270280216) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 95663954690094) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 1098975076504469552) (lf 16577880247) (lf 16577880247))) (node (node (lf 5972893719) (lf 10939334686) (lf 8781478938181588418608) (lf 5972893719)) (node (lf 65424633258023) (lf 6715398554930970476572) (lf 65424633258023) (lf 65424633258023)) (node (lf 778323) (lf 7896161332227578953792) (lf 778323) (lf 778323)) (node (lf 8658083937) (lf 7969660047360073564168) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1335435) (lf 3391797) (lf 9445705820233207054348) (lf 1335435)) (node (lf 99517413499013) (lf 100066497790006) (lf 9003083073541012045894) (lf 99517413499013)) (node (lf 12953559213) (lf 1144013269854748702) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 972862741059141644) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3342691) (lf 8781442895090918227990) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 6346382606463792283672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027664485213765386246) (lf 864785692898099244) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943791) (lf 1130511269615927332) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 89620399128600) (lf 9445795905419894161444) (lf 99516071190675)) (node (lf 3557187603) (lf 864774697781821464) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771093) (lf 7896071253637961613364) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896633) (lf 891820488761327684) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094462613) (lf 7516741662) (lf 8560262124484747264048) (lf 101715094462613)) (node (lf 135801968320663) (lf 7084369465202851627036) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 1144030862041055304) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 9002749773083725561864) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 8560181040999756775438) (lf 9463472261)) (node (lf 1035927981531652258) (lf 107215269396544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575607) (lf 5100863518) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 891797947900542990) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 3252619) (lf 8707836062781040951318) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 83567715794968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 963864884700430380) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242032) (lf 1130500274633703462) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7822230220957885309074) (lf 864776894858919964) (lf 8781478932684030279718) (lf 7822230220957885309074)) (node (lf 64324987412501) (lf 954846691403137048) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 1144013269855109172) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 1130522267014070342) (lf 15638143161) (lf 15638143161))) (node (node (lf 237595) (lf 94568939356204) (lf 7305793459875714990136) (lf 237595)) (node (lf 3825639449) (lf 963856087936204828) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 1144030862041284692) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8560081958509419560968) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 8560081965106489327636) (lf 1543626759)) (node (lf 7046832165) (lf 117653516156995) (lf 7046832165) (lf 7046832165)) (node (lf 106115557171377) (lf 117655261069342) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449960523) (lf 882790749048438804) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171593) (lf 3441023) (lf 7969786163542802956324) (lf 1171593)) (node (lf 91277957943850287122137102) (lf 9371720692151699734552) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601153036) (lf 7896026214343152943150) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662549) (lf 1153059504457252902) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834823) (lf 1144021518205829148) (lf 8707836071577133973542) (lf 100615582834823)) (node (lf 134702591025317) (lf 963856087935860764) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 963870383332311094) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711438234393477180) (lf 1130537662458789992) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 34636696838159) (lf 954870335063883822) (lf 8781713129760258621496) (lf 34636696838159)) (node (lf 499739) (lf 85769423945756) (lf 499739) (lf 499739)) (node (lf 1892581) (lf 1130494775062216712) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9445615746041636225032) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 7231871351402665394188) (lf 548883)) (node (lf 417827) (lf 98963563241524) (lf 9076861041537218084932) (lf 417827)) (node (lf 9224227824150015983770) (lf 963865983540641822) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 1130538755527983112) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143286557491204) (lf 3490139) (lf 6789140491931134230550) (lf 9740205143286557491204)) (node (lf 1417261) (lf 1144031961552699459) (lf 1417261) (lf 1417261)) (node (lf 55531042054213) (lf 810742497369554988) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906668716) (lf 1130531059885998102) (lf 15906668716) (lf 15906668716))) (node (node (lf 46732801122323) (lf 864774695835664408) (lf 8560181053094384680996) (lf 46732801122323)) (node (lf 62126769446959) (lf 7084369463003828371480) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610181) (lf 954858786031042606) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 882806692436803640) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893641) (lf 5100822558) (lf 7305793455477668479024) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 7822203199355556839452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 963875879816708160) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 70927023611969) (lf 7305586267904576503816) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9445471634152094990350) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 105557948653632) (lf 9003056061838852423768) (lf 810742502000967812)) (node (lf 12684992669) (lf 954863182198259742) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 1071941932861472780) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121271134789642) (lf 3211631) (lf 7969822184643240591382) (lf 9887797121271134789642)) (node (lf 103915728511141) (lf 7084252369413516525592) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503909063) (lf 94564443029548) (lf 15503909063) (lf 15503909063)) (node (lf 17114718383) (lf 1130522264732368932) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657349) (lf 89620666892316) (lf 7231916401692590342182) (lf 86321931657349)) (node (lf 12282405043) (lf 954846689523990552) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 98963563282484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798361) (lf 1044942876092203076) (lf 16577798361) (lf 16577798361))) (node (node (lf 119309428007063) (lf 139646432993310) (lf 9076770958549554233392) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 819740900531290140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 139646433361992) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 7231871349203642138632) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 9076861011850404134926) (lf 10000375941)) (node (lf 3288653861) (lf 1144019866924638272) (lf 3288653861) (lf 3288653861)) (node (lf 17114325175) (lf 7516782622) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 1130531059349127182) (lf 16040911015) (lf 16040911015))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 8781695096670051434518) (lf 1215997190170861574)) (node (lf 26941189349391) (lf 83569326407704) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996939) (lf 1144008871808729132) (lf 5167996939) (lf 5167996939)) (node (lf 7986896947) (lf 1130511269750145062) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 954848888547205148) (lf 7305793449980110340134) (lf 1237015)) (node (lf 64324987297813) (lf 9371909843336049639448) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 7822284278442500816950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019664322756792) (lf 1153059506604736582) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1269907) (lf 94568939520044) (lf 9002893914660080746552) (lf 1269907)) (node (lf 12416639157) (lf 954848888547278876) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 139646433362016) (lf 8523604055) (lf 8523604055)) (node (lf 3162383) (lf 7231952413996934955016) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 7969822183543728963604) (lf 4764917767)) (node (lf 3825606665) (lf 7516815395) (lf 3825606665) (lf 3825606665)) (node (lf 9445602264933595545776) (lf 139646433361950) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906726059) (lf 1044920335634071572) (lf 15906726059) (lf 15906726059))) (node (node (lf 1450125) (lf 107212852977692) (lf 9002803831672416895012) (lf 1450125)) (node (lf 131403519221927) (lf 783709902878392344) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663119) (lf 864786791067549742) (lf 1663119) (lf 1663119)) (node (lf 16443416757) (lf 1130511270421233712) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782145159) (lf 95668450738206) (lf 8707908129171172032550) (lf 118209782145159)) (node (lf 6936804533563976614036) (lf 6420241642551826022428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438565960) (lf 1144014369366868022) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093889002893308969022) (lf 1071986461069115419) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 4362330141) (lf 107214061436974) (lf 9003083065844430651448) (lf 4362330141)) (node (lf 11584834534455200006170) (lf 810742494416699422) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876131) (lf 1130504670667014152) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 9002902895471056437256) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 9002839847275296391180) (lf 1204357)) (node (lf 1466531) (lf 100060658950198) (lf 9076897070334237114436) (lf 1466531)) (node (lf 532541) (lf 819754091852234782) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 738675560435449868) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3440993) (lf 8707610882799672016918) (lf 1006739467)) (node (lf 59926672416805) (lf 13087146080) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 819749695013699628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826572574823) (lf 1153059503383511062) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004465157) (lf 107212584878104) (lf 8560262117887677497380) (lf 29139004465157)) (node (lf 7583834161) (lf 7896026202248525037592) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632900) (lf 95665028595758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310421687) (lf 972878684984377400) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48929945329673) (lf 117653515821086) (lf 9002893910262034235440) (lf 48929945329673)) (node (lf 101717107957927) (lf 9371729701549977747484) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 1144019866924875840) (lf 2056413) (lf 2056413)) (node (lf 70926084087873) (lf 9445408580458776805384) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 7969786151448175050766) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 107215269232704) (lf 9445831962804215513176) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 1144014369366392862) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 698139315632504846) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 3408241) (lf 9445561710542689075222) (lf 95118293049483)) (node (lf 130304007577741) (lf 702645111196188696) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964805) (lf 963864884029259820) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946225) (lf 1062939682415673380) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 774704902311346204) (lf 8781442903887011250214) (lf 117108257235077)) (node (lf 16308953267) (lf 1143997876692123672) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 98963563315252) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985305) (lf 1071964473856475204) (lf 17248985305) (lf 17248985305))) (node (node (lf 119309428007049) (lf 810742501865848876) (lf 9445777897618454413360) (lf 119309428007049)) (node (lf 35737953558581) (lf 864776895462899740) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 117655261069388) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 8707610875103090622472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 6493992585651732906004) (lf 13221666949)) (node (lf 3825606695) (lf 117653516124227) (lf 3825606695) (lf 3825606695)) (node (lf 4362575929) (lf 6443073566) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266164902) (lf 1130538755930636302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222791) (lf 3416479) (lf 6789149506826970382372) (lf 11745222791)) (node (lf 61026184060943) (lf 6641602569237720039448) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 810743595539005486) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 1130522264866586662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327059) (lf 89620667432988) (lf 9002893904764476096550) (lf 30238650327059)) (node (lf 93091568025196665124454420) (lf 774704900767727644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 100062001168438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 1071975468972752984) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 94565516730412) (lf 9002902921859335503928) (lf 85837127663780156267462668)) (node (lf 106115288703129) (lf 1144000075715411996) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587351) (lf 1130481580922486792) (lf 17114587351) (lf 17114587351)) (node (lf 3391763) (lf 8707691939896383438856) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 9445561709443177447444) (lf 11208302727)) (node (lf 1400875) (lf 139651063988300) (lf 1400875) (lf 1400875)) (node (lf 1153027620096901296) (lf 783720897994670124) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7584194667) (lf 1098963531162615828) (lf 7584194667) (lf 7584194667))) (node (node (lf 1543675923) (lf 83567380250648) (lf 7969822192339821985828) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 783709904489005080) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958111) (lf 864786793483468846) (lf 1958111) (lf 1958111)) (node (lf 69826975260727) (lf 1130522265537675312) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870386017198214) (lf 98960543219742) (lf 9076861025044543668262) (lf 963870386017198214)) (node (lf 9002857884217955877012) (lf 774704902646890524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 105559559307328) (lf 14564384981) (lf 14564384981)) (node (lf 141304358887615) (lf 1153059509154873452) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6510092319) (lf 819754092724666420) (lf 8560181070686570725444) (lf 6510092319)) (node (lf 1548443) (lf 94563100622878) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 1130512367248523272) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 9002983960264349253640) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 8560172032700990390284) (lf 1204359)) (node (lf 3557072901) (lf 963877534855512118) (lf 9445705852119044259910) (lf 3557072901)) (node (lf 4094009373) (lf 954862082686615582) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 828747552983023628) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3162467) (lf 7305703369191469744150) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 139651063988320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125357547602052) (lf 864785691287486508) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438291503) (lf 1130500274499485732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980732527781374738436) (lf 83569326448664) (lf 8707908128071660404772) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 864774696171208728) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 819754095744565300) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372058511608756486326) (lf 1062950677531951160) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5973155865) (lf 6442999838) (lf 8707755012281399296048) (lf 5973155865)) (node (lf 135802102669479) (lf 7822230220953321111580) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 139646433067080) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 7231862342004387381256) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 7305793436785970806798) (lf 4630618117)) (node (lf 100617059360903) (lf 963877535526600768) (lf 9076897092324469669996) (lf 100617059360903)) (node (lf 8523341879) (lf 963875879145439262) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 1130500273023090702) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3309941) (lf 9002893895968383074326) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 783709901133430808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964745) (lf 7896161321232462676012) (lf 48933166964745) (lf 48933166964745)) (node (lf 70926084186161) (lf 1153011674963247140) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136348821) (lf 810737553593761820) (lf 7231952430489609371686) (lf 117110136348821)) (node (lf 31339638579221) (lf 83570400526360) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 9371900851529957670964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443449529) (lf 1107993270875504708) (lf 16443449529) (lf 16443449529))) (node (node (lf 7969822186296669536392) (lf 864785697394393132) (lf 9445795912016963928112) (lf 7969822186296669536392)) (node (lf 35737953558553) (lf 864776897878818844) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 963886874932985940) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 6789194527430081380360) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 7969741118750436147220) (lf 1006706695)) (node (lf 7046897703) (lf 13087146056) (lf 7046897703) (lf 7046897703)) (node (lf 8657575985) (lf 116554675683358) (lf 8657575985) (lf 8657575985)) (node (lf 13282160193960349040712) (lf 792718756500865044) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 3539325) (lf 9445480653445977653284) (lf 11745222791)) (node (lf 91276186993368266130636814) (lf 774702703892070424) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 810743597954924590) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852564565) (lf 1071947981182058534) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517546404981246148614) (lf 89620667564060) (lf 8707755006783841157158) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 864776894657314844) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 100063074943030) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852630077) (lf 1130533264412213352) (lf 7852630077) (lf 7852630077))) (node (node (lf 990895282651873428) (lf 1144021519279570988) (lf 9002983986652628320312) (lf 990895282651873428)) (node (lf 864792845495992472) (lf 9371900838335818137628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12987084341976450695256) (lf 1130485978969063432) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326229) (lf 7969876220142187741192) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 8560181044298291658772) (lf 13355835527)) (node (lf 7181033515) (lf 116559172075604) (lf 7181033515) (lf 7181033515)) (node (lf 614467) (lf 783720899605282860) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 747682760361295894) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 878296495538143256) (lf 9445561718239270469668) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 7084360455804573614104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 95663954657326) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390102) (lf 1062946279485440048) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 13745439023113) (lf 105557411520542) (lf 7305739412282139934768) (lf 13745439023113)) (node (lf 65424767508531) (lf 774704904257503260) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311374647448) (lf 963875879145537600) (lf 119311374647448) (lf 119311374647448)) (node (lf 9445881521099197104318) (lf 1153059509825962102) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6510092313) (lf 98960878886964) (lf 8560262135479863541828) (lf 6510092313)) (node (lf 1564827) (lf 94565516541982) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851)) (node (lf 3293473) (lf 9445777875628221857800) (lf 3293473) (lf 3293473)))))))
set_option maxRecDepth 524288 in
private def p38468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e00580cc83c3121404284b50baa012404a81a503c14dc63898880a6df183c28a86e4a6db03343e7c8cf0f9d22c646388b0a6d706cc9ae53658c364d92067c1e5019d4da62ec926ea6cf036c12453658a4a4cfa41ac8e3106a0fba3e9c1870fa54d8e07b81810a22010c0905359832e144c2b848cba6b24d2a442c08f0f86210442f84a788fa129a2f0c47b03321782440c213250d0786242821304924a1c2268713075a15441f9832f066a164c27f814b005e02cc0f0484d8e260eba299c1a5012914be29785930a65178628880430ae2220444288d11122213446584970bc21c029b0c7ad0dc94d7e21382bea6bb012404a532f8e26154a08fc03f01ee14440ea811e8fa701ac23e853903ca12ac997885b0016231c3e980c88943120c250535b89524d66066932510b54d5e2e181dca6ab11b41fa82f68fc3233c3f043638906014c24f435d86c60d742075353909a144446888810ae94d4632392aca69f0bb495c534d8bea17dc017534b8c7212a2381c7030c054d26032933aa68f17643c048a191a222842f248538426092a3d6c7ad10a54bde97b808ea68b0e7c125533f89064cfa9a1c28b081d4bde97b884ca68300e42aa533f80ae128299ec649257d4cee23e863d0a6e12aa99cc2ef25714cde00980230c4a148c250455588f6183c28784968aa7154c2cd8554a66b15e4999c4ff0aa14cc62888496a65b11ec03784b90a7a4cac996815ea65f11f4255815d265b4c8442e4b31831614e4598532b8c7a14f42555329835a4c9e03a80948763194403c84b4875f0ebc1fd83b0a64b231c3e95323802e004c0b8532191661f921bcc70b0e1a05d21bac37907e60dd2943c085250d230e09985c30a591bfe2f286ff11422344461529588a24a5298fc417084232120bbc5970b22113c3be417582ee007c0ba52bd8e1a4af298ec21100a208ba347c0ff02851a2e34785e90d154c6e46d881b9176206a98cc629046d493e33e924ea62f03fc0b953118bce17a43584817a622205a98ac0ff02914c4e2ea85aaa5df0fbc97788d2a623235c472530f84260936329824c89d7112427548ed91da20fe1f78849107d4c361c7930b91ce20be466882ea613170c9215307839a07823bbc77708921ac2982c215050a00ba981c44908d912a623e84a8a60311f403884aa917b22cc45e52ff865e103a97ec3f708120afa97dc2130c9e180a97cc64f00ee092297bc8d10f7d4bd628b92f391b221d646688748da7180c3ab86d30b554bc606c802ea5df238c41a528384124a0c11252ed886a1182975c4170ec54ba62d98760892b11ec24a52e7919e215a972cbb516c207cc5585053831e060c0cd9052a5c710743b152e18eaa175c38e877ca5bf112c3aa87030f321df22c1c4210d061d9a275c28306320bf2272c4e50b0613aa96ec5af0ace177a96dc5bd0cf6493a96cc44b0efd4b5e636878518d54b565a8878516a54b4e9698d970f0a3652969c7930f12373a968cb510f262c9a0a6c4d30eb21764351877f07fa19ca0a3c147002e053223bc2110096189c1b3823488eb11dc1f88474a59f015c24e47a38a0a13d42a747a180221e8c3d052a98eaa1c0c3be859b0dad002618c92788003002400092a8a59b11443c052cb8c36126a964c61d0cc14b1e95387c0a58b084c12452bf84264afa956c48525594b0e17692c18426195412452bf873a092a95ec44f0ef54aee1d68551065e13fc0a552b98426192412452b78dde1d3a95ac4850c8e12d2441c32f07551ea63d488830ae14a960e692a48f031d543c042458426091245fc4830422016401744a38c42128a3edc8d10fb51eb63d688bea56718a402c849ea563224442952af8a6a15c2956c54709692026080840e8f631ec440447df8f621f7a955c02f0143074405042eb85d60ba420752a98ae249fc24b52a79166220a952c5ab07f2078a951c4f509e60bf2950c3f505f94a7e34882fca53b194c125529b84260932081c10302e14a6607f8170827b10bc0ef412d827a04b40175297825204dc01741df8b86077a94ac7550bb21abc3bf5293842619541265291885211ca947c84f0f93231c3e4528d8b8604cc2995285839a4a12945c8510fbb22cc3ee528991a22132943c655049521e6471887890ff235c40b487d913a21fa3dac7b510f94a1621481e0a507214c4488806a503109c938527f909a2344440477b8eaa1dea455c84d11a222aa93ec21b21d123863358686916b22d436348d59052233446c48b985060be23d9c8d50cfa1ecc45b86ca916b238447188b48f6f1edc45c5269883e49a293dd24711a549e6213846ca4ef0f5c3f7527587c60e3a939c215042e103a938c2830589202e40588cf109549760dd835d0381204e219925c8fd7235c3f5479fa4c61182140c79f10260a02413c8d7104d49be24384890b5549b627e8542a49b4934365526b8cfa0a8a934c5c10cfa1d9a933c32f24cb0a0c215840ea4c7492c422526196c22b1c60d925f885a04c4921525d864a0e3a92dc5c10ec9496609c81c2908f23b423087bb8f76211a44fc79f113e179292bc77324ab23a4411c8bb1045207e471881ea4a703fc017525189fe14b2927c6c70ece493645b924b91ae23523f9c8e30fe5492647587f9913a1fe2923c8e311c149161f983aa8fdf109423647b98f721fba0efc1cd0266077a921c1cd03bd) (ReplayFast.packedGroup 6 0x48c407891bd27764f8411a86290c4e483c91f874f0a1e4d742978da4a7c303c48de80e100f24f5c91c93d5224a012c04a827104b647ac8bb83cd11014f5e070807927aa449402580f1237a3dd47b9861d27ba08d404a917707b64f5a3e9c0e127aa44943e9923927bf18749ecc6470cc11f4e9ea91252462130c3e9537b82ca041a070c0ed27b24f54892804b2056038411a842b27bd0386918922301c248e425e863327aa449402586290c4e483c91f874f007e155442592e726f64e5c86853dfa7b203c493882c501c248e49ea9125009646f49ef825b22ed4f7e1fe840300ee091404a92c5079a0eb42fa81632609038691193d5224a48c407084b70fa74acc90740e19ee63dd49ea912527ba45dc025861d046a03c48de87d3209e01cc070809527ae40ac9ec842b24464f54892923106ca06ac84481db21a2154c0ea8539178d1f4e9118f731eea4f5489293dd22ee1904025923101e246f416987d304ae43449cb91eaa7bb012c03b93cca7b7187411953d9a4464f54892804b045e08cc30e862727b202541ed874ea7b34f54892861d247218cc9188629241e12dc07891bd00ee01d4039917721a2413c16987d2a7af095c8f553d581ce03c48de93d5279e4342989c4ff26254f568278219246203c48de80ed20560b0c14a818703ca1f2c8448abd0362098c8f547cb83ca025c14a803d00ce075405487c50f961f3c3fe80c9061608029e9c511092d4f46377852ea79f099c1278263247245dc99e91eaa7771aec9dd42b9857208ba9e6c6490c3a4f2e42992c5046a499c11953c98c5208d29e3c42708da4f161fe82c4a78723b43b753c18c3619829dfc6290465197e303865e8f531ea442e53bd809608ba9ddc4f324794ee6021847b01ee00449b153b78baa1532091c8510fba075409153678caa4d9a9bdc06f26f54ed636685550e02222c42853b387a211b2847c539211d4ec6223846ea75f206c3eb53ad865e0dba9d5c65325894ea6178840e8fcb0a2c3014161819e1f940b0528f8c2e4de2338c5f10d09027e338809f0519033e03380ce91570f4c3cd465f909222ac32f40ad8c16025c01f8299015a4a3c24a53a7889e103a97cd33b0a6e4be21b4c3690a514d4e9a9884882b305643d053a58c1e125a9d1c1ff18994e86026939f8c36127a998c07901294cae2149242a5f321742b9d2a70ae549ae39e852c916722cc87c90d704b64382598c2ef25f1233646690f691c701e495a48d78c9a12d2468c7530da21d42467c621093d233688b827121cd2326059802e918f23949259268916722cc45dc25f04e24352459d0e904ae436a456c2ef0c9e4b12454c74121e500463ee8010914f2c9c56781ef156d229639a8474914722c4350489d8caa12d20f0c65503c1047e0c9811e913712fc5984891884249aa447c6430cc1223623e932a844b082411241d7838e075a24cc47b0931204e1db881283d707240f5423d841608f2255c47d095512b623e84ac9093130c99847f190921fc2430c89d10c121be44e889a9083227443747af90821eba400c84110011f0e42087c29073224441c47ab91221eaa3ffc8910ffd1f3644887cc8c2b22ec30a486d917621b2414c8cd105120f646b883c8f4f235c3d340fd91ae03f2434c8d710d119a6471866890c7238c431482b91c620aa445c8b311911ff645987fc89a3231c26847c791a21f1a41dc8cf10751e76467879c8cd322b43344615915218522f2c8a70bc9222645285e4910f228c2f2458f9116163a432c88d0b1d218e443858e90c3223c2c7483d9112163a268c86309a120ee43084d09073219426843ef907a0fba41bc83907dd1f5e41d83ee8f4f20dc1f740fd8fae03f2008c7a700211e963d280108f3b1e7400847ab8f5600423d7c7af00214d5e0e69356a69701ac9a543b1890a0ec29a4c4bf26914c661089318a5f3084c97c52cf89064b3a004c44900114b663aa92d88947120c25152cb89064b2a95fc081257d4ab604192aca73b19249644107839e041a36bc7570dad0a3610a828c8ef31d543bc477d8eaa1df23bfc7550efd091e109824683b707340ed41dd839a07720f1c1cd03c508de1088236846b084411a4231842208c2119c21104651276241849c8ce71d6433944b5890a12d219cc217067114262448508845f0844117525b8846496a24fc483093d126e241849aa53b020494e53778bb24dda2a5c6510a954cf6040933ca69f01f49a752e1889e4b82949c08525254ace24192b2a737100c1fe83aa849300bc2fa8248a73313fc2a6539780ea06ac04a42c981aa00ba161c2c307ea0b229b3c21326cd1f963f288b30fa949fe2aa927f0ae94e462c783ef2722223a9cac09701994cc60219330a72718841b15267889a499a9c8c89d10794e3e14780a8a71b01dc9a24811908220429c5c397081d02ae0ea80aaa713175c966529d84260e9c94e53878e5611d29c2c5a10aad4e0e16580cca703084c1cf8653048d092e109824b04920e5c175485790ae233c3de808ea68b084c9a2537f912a21ce46b8872a66311ec3039330a6f711f49bd537d8a2a125e23d8496849b020410983a704994a1e1099286a6db4db43de537b8a7212aa943c39d250d4d163299344a6f319ac34253778d5e4b329bac0f70302057a9aec1b126b94d4604193508a971214041854b09694dce0f282dd1809)) (q (ReplayFast.packedGroup 6 0x1dc2911c649048d21f643e88eaa41f210446e51eba092079486251bd817a4c1a8bbc621224b0afc868c2870d091fbe22383cb0fdd422602a822ea09f11140f58771029e1bcc1d6502b97fe029c5b550038c3a08c27bac231045e179c00992c49ee7111c1e884709137187442cc04b04650766027814b039a07642d547c180f6494a080c10106710b9617288230fad007628a93a4802b007427c80148f7f20d440a82a2806b00d426293d28c53014411945e9906a234c3b140e18c4e08c200ec5e9247200748bb80e104c2400a2f4c01d22ee038480185e904a644922f4c0150ae7190c964401d81c2400c00e91bd0ae648e4132939d22490bae02a82ea8ae70384801801d04e646f2253c0550c4e0db411a439790f614fa179c2f32751056631490888197111c93b401da09e0054177864f258a02149118081048e0384801805f019617a435885d9089e1df40ac9239003a187489282690ae647aa0acc01505de193c9628013048e03848018f751ee609d413691eb224a0e5c23593ef27ce0c82065c01505de193c9628081010a004c12380e120063dd47b980cb247209d413691eb224a0e6c1cb93e88197488c23e90d101c2400c02f801d0ae647ac1348189224a226c8158033012e023c3df87bd25ce1f3c25484a70196178c0ac4573a1a2488c070900310b21d1c3a183d507a648c42a992410a72062c5a68b25011e1e5c2b987c0803b038480184bb003a1982844c0590941149629292ce86c7186c1b148cb89ce21b4432485981c2400c0188037006a449484482eb8c3a0abe1b2823484970cbc1d6401d8c36483a00ad23d01c2400c00e8031049648e400a82af2056014c028804f241e4494844825304ca09a43099177237a47ac9a7933d209e434402f93cf011e1efc944849727a614549eb9230802b004c00b801510b20bac907485981c2400c30d88bf2556449413491ea85d7038480184bb098a488c91886470e8e19848f5861d04d24492157c24b247200c400980e120060abc8de825904de09948bb91eb224a192499e805510a64344844837b00c205fc07b808f0f7a1f840af8535256a488c29c934a855f092c91c80310026038480182af22ee094c12e912523d6015484482af22ee0bac911863b01c2400c03187472462065c9f042eb90b20384801806305d6023a42cc0e1200605fc0cb90d126a248c2175c7bd0f9e0bac27a904e85d703848018063012e0b7406642af81c2400c9a792b9209e0b2c02f80971196488c157936d011d0abe070900327d60384801933d26a247ac0d09230849700c400980e12006098413a827304da45dc8f591bd224a016402a8051241e422481584c70496488c03282af21a20e7412282cb05da413c04b88ca855f0384801817f27c5092e30380e12006131c136912504e646f413a91eb04c245dc7ba8f7325864a1c32a904f21a2092c02f817f055e0d8404782310f7e189c944937d247d007691e80e120063dd47b9801d20560bac42c912527da48e4130827504e613048bb91eb237a4fc491153ed90b2449407090030c3a4aac8f5825d273a45da9f2c649079e091a955d34b01c2400c25f93d9244521660709003011602348158f751ee609b4129826504d248e48bb91bd23d6084c324934f267a413c868809710b2488c24280851102092c96292b506f60fd416585350baa03343ea93210e8e057c2a880f50b424aaa42cc0e1200612fc9a542eb81c2400c9f282eb24722164892825304d245dc8f5933d27d7060c868485981c2400c7ba8f730c3a08d442c90d1279a45dc12e93eb23d54f3604093cca7d7038480183652112065c9a5c747246121660709003031205fc8f5836521110bae070900327ca05ec0198f751ee6098413a827304da45dc8f591bd224a0bac00f8085010201f491190d1209e05fc04b934b211221641b287c7045e050c14781d301510bae9f7824b0bce08d4119835b05520bac207839b04894f96070900300663dd47b993eb24464f94827805f011e1ef43e793ed2472098413a827304da45dc8f591bd224a4fc6042865504964fbe1578361045d4fb60709003012e017c9ef912504a645dc042938325714f9696193e524714b0e03f80e1200609841399177258646f29f5c0e127c6400a9f4c23504660d849f3c2a9081d4f969f280e923794f9607090031eea3dcc12c826522ee449403e93cca7c718e4032803327c3215c25453bb80be4eea00ec0e120060074892826501de46f29e7c0e10306400a15cc6490cc1033e99280ce803b0384801889b23d600748bb826104b20ae244dc0e1200609bc13a82b9a37a48e415893da803b03848018f751ee600748de8273247218749e6933d046a02141ed922321a2038480187472462154c44d401d85720ac4119931d0bce17a41ad824b05d60074123828d0736103a9ddc85726950ae61b082b881c34f3c02380e1277647ac0db80f1237a4f8404a53cf81c24eec8f580f1237a4f3c9f0c07722ee096c3a39238a79f03849dd91eb036e039c82793cf21a240ac07891bd26ba0254844804b02fa1f2c89253cf81c203c48de932900964f3c89253dd812e075405453bb81e246f49dd825722ed4f5e39d923ea77703c48de93bb04e248e29eac8750b1d4eee07891bd1eea3dcc9ee826322491f4e2c8855081c34f5c91c87d301c201e49ea91250096) (q (ReplayFast.packedGroup 6 0x70aa12c4150786086c371846107d20d4a625c3250feb1b8c9d442c9989a4e8c06a8bf5082a15642bd857d189631242e482c9189e16bc33e93f70ecd0b263ca8c4c81ab1fd416480d527474e8c563541990ea146aa06c4d528194bc63d58888930f10e43b840d585921fd44c58987189a07f45b0842f027a46f405e8c490b5a076c09884170f2a306c97288df0f760354181831b181229661e192ec81ab10bc05e81db026204bc0928d4b01e6035497842c98fea30e421382c916c229646288c4d03f616d42e58ac7063e4ecc615843f07ba002423a8c090f06313c34d842328321dca9d9c44727655066472924b27d61d9a52cc7f518720f862258427063e4fc2164c7f51872109c52c85ad0b863134624831f189e4fac16493f318a10b263c882c9158e15a42e594190bbe225492592e50ece306c1f0877307b21a6c0048c08a833172c3c39413a7ea23aa972c41d0dc61d9252cc427237928b643e854285930f744c3898b145a2964213831f017a352c07981db038201ec0978125059140763cc8c50965f1a6c96d4a59884e50da516c427286e306c623813d189216dc213831f017a076c084812f036a1074371941908da1e0c1fe84470eca0afc61588d904320c94a0947f5a5ca2cbca128a59163e28b45189427085e04f46b88d730b6e35dca1c8d21083a1b8ca1991bd017a16540ed812f024a4b3c6a587f50ab215ec6ba84fd0a3621d446c87690cf635e23fac6e3083a17342db81c903821fd46ba855b09fa146c438887510c623643b484d909ba40726a5c42f017a076c092812f237a1654048802f260a507407280a08feb10745188a2d029e05a40b5802f260a352c050843d064a030c0f587f5104e492c1ab8769043219d4163542b817650aaa25c2830636036c357845105f929665978a59284d51261e19447862e1182a1ec69b0ee550ae05a802ea81b03540504a59965e4b9452c4bc38f3e1d9252cc42f03ee10dc0f78bc3281a2ccc98381db027a16b40848131025e04946d18d2d0dc6511c1e184170eca237c3dd88d9105229649d4835908c20c9410c83031aae50ac1858cfea84b2cbc97283b5284a50f40f781f7284e5034599842f027a4c1c0ed8da30b5a04240988d2d064a1b8c9d494478f2636aaa22c67b288711849318766a87b50941da8b2f25ca2c7c1ed8d21064a50f2a20d20f09c150fe9858770a87b3484a138d77027a35cc2dc94330dc64ea4a1dc7911af150e62159427286f04c4a0754358cf61382a19c10902322ed4217940ea75310749d487648fef20bc3fb54318c4a127aa17c64f048d509659792e5284914062808106a85b094c899542b8506113415f80b5005e50a611f80d705ed5096a128b1f03ee2ccaa13d3ed176a07dc5e45425a84a0f546ab542583ee0f546a54bc3946207dc52e4b2f884e2cbc18f8bc308960f74236541d817a5072a11c38b03ca0b7aa0ec1db28460b125e1cbc3165e36b418f842703e216cc5e681df017a369c0ed8109026204bc698841d0dc650643c1876511b220a4a0e846d07fa111c15f8d5b04320c941ab541d876a0f441aa83251ab55066213847307fa0b14a0ad421057d4b8e926876097872cbc9719419063e0024213847508da1e0c1fe84471786338c67f81f10b662e2c0ef80bd19f633e40ed82bf0cf60424098821919aa0c9420e86e3282a1d9a5e1c4750f06174c222869b0ee62394925941d03e22f0ca128675017a4f1aa12d41d084e11b41fe83fb08ea1e0c97486d9283602f40ed93c728470afc09794218c4608d25e1c69b178619ec18688b4a83f0c34170541d884e11b41fd84750f06366c2de867b0ece1d84211841d0db22f24696941b82620dcaa0cc3dd165d4aae21383192555502627f854ea5c72cbca048b2f084e1e0c1ee8dab063e07c42368bcb07fa111c0ef80bd058a0afc6ac8da503b619d410c8109026234bc192841d0dc6505497154179aae07c45d4541591b2504e4148356a82308ec1c6540f817a076aa06c0bd1791502e1ee8474a8130f74a03c31f08e94ffe19293fea80b04241ba540382720dcaa00c10906e54ffe2e984450d360c3411d877311ce23a4417882327fb0e2c0f282e6a7f31a6c45a4b2f863e4b9459a8427166607c455891bd0b862cb4597867b27f24fcc59b53f98f22173422293f90ee62394474924b0f6e4ba436386e316020f64004830d15dd4fe6348869b27f22bba9fdc82310614fde46e93f590de177a972c17b03e607b40fa92e51aee366c9fb93f4a7f3036c27553f7979236ac8de80bd0b2216542d685c303b6368c08487850cf64fdc6d587850ba6111418f817b08da00241fe844719fe0b1415f8d570d36015431181510ee61a14475866b0ff207ac06180f3012a01e427d53f7876a0f4c1ec8d571a5a0c9420e86e327521d9a9fac31f1b5a4fce22593f18f3211ca9f7c083253122d645a8772a5cb109c21792e527de07e40f78ac6a7df2c7c0f68c38a7db07c40f78d76a7d7313c33d8c46a7d31e1433e926927cf4c6c14f53e3864a08ec3eb93e190460b829a5c6fb064a4d2a9ebc44707a611c29e7c443088a30229d4c8d506a94e9620182c0a6fb0ff4160536d827e490a9a8c8750a2d4d2e4768774a5870c74955c44908e54a2622482fca4a71bec3b85241839248fe1928834a47b10642db80a7247304640eb5231a4f6) (ReplayFast.packedGroup 6 0x1f5aa2dcdab03e22f2aa2cc653048d50663718354a82f141408353ff903e205293ec3dd28b12b762e984450df62b72924c42507ae11c2826c07d048936b618482790cfe029c1514d9f84f208ec1704d318a9622741d54cfda19a07948264cf9a8322362671c69b18ed321e0b583ac98ef11142e98772989b20a41a94b77862649f20f0cab1059203541ee8c870f061e6462681e128d62ddca33842108920c7465983f519c623949258c7699c7174c222945b0ee531de33e876724d216cc5e441e187ba10a43458cb319fe340c2e6844503c231da66ac4d5014107861ee8429196633e42d981df19f6073433e84210626160c46988d911b62374923882910361edc43787710d96177c37986590ab2156c3a78cfd0db234c46cf826b19aa0a9c67180a302d64cbc0ed81c103c20eba6cfd45f27fd335613583b9054e33540518c969a634ecc8c28ce304be0e1489a9465214932ce224831d08d9313664387990f06505c21481df19660c2413c8c4d1b5a49246cf85b30842160c46d881b05460a7c051821b03b604c46984c4d861231342d985b91b4532ce6578cb30b660c346265417990e1e64a358b77061251ca643c3dd039211d4181831d190e112c23883f3082210a42128b7728ce110413c94751a5a19f410d8b01053e0c9440a9417103e1c341d5823928d951d60f88b9b0b6619f43c8821b27ce1d9aa33ccff03e22e2a643c3dd08ea0c746438c7719fe340c0f8878b171610a47b98cf90d16338c33f91ed07724ffe0778cd5192f04c40ed4c87990e16b42ca859107ba11d418e8303192e10a47b9868b189a49246ad8dad04761e44a339178989b11042e9869b189a32bc3c38cad24af19ec45a4c4d8d3619f42108c4c992f11041ee8475060651ac5bb85d304f2325c7b9941724ae107c9ff52618c4608ca92bc69b179208ec3c5925705c1321e1ee8475063a0c0c9308c8728d62ddca39c42127ff1a6c22093ff179251c62e0867d189b1e1462653ff8d3611049ff4c978822109464b4b77995e07c45bb546b979a07c46d64c9784f2110434d8c9727ff1e2c2d9867d1899325e5e48d2d04364fa2643c4410852490c7b98131190e355c6ad8c970b9a1e2c33e901c990f4c1ca358caf1966321c1dc878b27fd51ae0518441039209e433e946b08320c943df546b888234b469885cd0f164072930cc7719fe07c45c58429260e490c7b980a30cfa04240988ce324c23352a1cc4492871514e20f923d0dc61fc446f9432a61716f43b3529f84f21efa924ccb30cfe367a80ec30927f12cb6212847096234c2c3ba4add82b61dd492481ea95630b2406a8ab1165a1e0c3cc8add1b5607d459a4add88522b740fa8caf1b5a0c4c210867d088a174c5888cff04f21a6c3b988e511d221fc41194529623174c22284290392112418e846d076a0f4c1ec8d571a5a0544192821b160209dc58887f3248e07ac3b980c3253d2c4640a8825054e0d44051901c960320d440a829e95bb072456e8b33166e10842d9867d0b9a11143b388d3248e1dcc348869b15de112418e80db08da0bf41e983d904ee2c4491f8b00965b03541648ab1165a07d4657842928d60c0c182831308e61124680546b85922cb40fa8dab05922cb455880d528d551be1ec8470a8db0b84348869b1b5a176496c546b83ea10a49eb8d9b0d16355c33f92c3078205442108cff04f208ec3eb83251a5a0f64a34d0b3228a51960408244965b2ac421493d70592035456e8b35162210f459985cd25862bbc184823b28ca16442ca8b2d0d1619fc3c89179237e519e44080e9285e13eaa32c42925862bbc18493d716224c1c921867d014604249308b0107b211c42258b370f164fe2930c419064a0ee410d835124c20a9a558cab10591514687991bf2847188c1184ab1a8462ac40f88b32a84707b40fa8bc8a79f1c343be47d7887a072441b87d7105e208ca1150998df64262984c7a7105a0e2a628c23b05bd311e21493d685930b246274c2b8686075a5fac8d506a50b2606a8bf5059230e462393cf18a20ed433e842107a60f746158ac7064a086c984835110522364a2853098212044408a8b61189210a498454638f324a52a30c4e70b12177aa2fc31304360a7c1f68352a8bb10a480ec10903b531461ec8c1a989b51543b34c4781aa2fd433e8421059230e480e84750f06311c23684310892112c6288c4d11ca492ca284c4d98121a6c3c187730b963132623c2c91872407423a878301aa2fd433e8421085210945b08c1b24d2236c40d831304360a9c0538c46a8b71a44a2bc0db05f9407680e93cf8f22313280ec2c918724f3c628844b060603545fa867d0842515c46d881b203a11c42128c1b04360a7c13c831d181140761648c39279e4072a2cc42908e1515e33e842128a14f3e18180d517ea19f421082c918721e1418e8c09279e1a6ca2a9451a8a21d9aa2ac27911a6236c40f881b28a71edc170829f04aa1b0aa28c5bd188d513e40e944d8f72075aa1cc31d24ed50de13c8309054550ce34193eb8b7a1da29d1c5bd0b054986414881885230fb41488352859331340fe8b61274605ec06a8bf5082a0b2462783150f2e50cc62485c3026649840ee821b0146311c9f585b30b064c6c153543397ea31346278797062a2d8420a85af0cfa1d9c46c88df10521eeca128c1b026210b41ed81db01da)))) (q (q (ReplayFast.packedGroup 6 0x13e472640ad84e602b479780592907099475840ad897602b2a40c4f304e63d2275ec2651d7951fe2cc81cd0b4a14c4a3f8c8916f232d437181191ced51fe26f8f0f1e76399c1a6947b8cf6324275ecebd01124f4414c89b507ee102416281cf0b3216940e888bf00aa1874137947b1aea14c412c8ecd1cba3b8426f947d8a2a32d2a3dc2591d913af61378e2f05324e7475e40ad89be02b275ec64310a60fdc20482c50b3e1694750933d268a39f475e87471d5a154429d818b07aa2b82717c40907fe515c717546b8a2a0d3c6455425a84a01640268de0a84b37c40258ea4a6770e749914e2f9c5e4ceca12946aa8f33a9425d8ea8a8d737849e88273258a19247585425a67638bc9e8826504ce4b143248dfca67738bc99d8e1704ce093c71492b91c314cee4da83f708120b14717933b1b46013435b946b284a3a92a35c04d04ce093ca3584df1e5e4ae4766546b8d6e32ea99dcebb04ce093ca354e2f936a0fdc20482c5039e07340e888bf00aa4cec79b8e2f1cea137c14c947583aa2de2a35cedf25723d8299dc1d1039e22fc4da804b07ee1024162933b1ba2096470c92c50c9209cc714533b8d6e0a6499d942589be32ea99dcdf104b23b34962864904e63cba6cdc545075926d61fb8409058a509c6cd83f708120b140e783ff03a24cec6d19425136a0bf417c8213005e51aca3a8e2f0d6e2762a3ac4df28f151ae75b80e71ee3099470049b59b46073c0e889b528d651d47b882d51dba09261098248a8eb509426f81cf03a251e401785ef13aa127ca3a547989062764a3ac6b71e6d51ae4da81cf03a238b471786b705aa386410989d9005d368ea358da31c5951ae14a82991d6d4cee1fb8409058a3bfca358e1a9b370fdc20482c51b363bfc70d933b28d73a7414d81cf03a2509426f8eed090600bc2f7849ea8bf094c6f4533b87ee102416294269b370fdc20482c51b3613e41ff933b05ee4cec0e781d128be0a644da830d13b227540175427839e0744a13545f9c32093c12d8e1727b638a2a13c233042217b40175425839e07444e389c9005d4f469e8824f04ca37929e8ce9904b237829c2d38504ce096c74c53859d62093c76c4d9b87ee1024162933b039e074476e8d9b005e08449c24d9b87ee1024162933b1dba366c9c2c24f1d6d4cee0e781d1042600bc2f6933b270a08cc75b53858bda193c13386611eb94cee99d8297139219ec4ec533b8bda120c99d82991392137c1198ea4a67708cc70b49b5839e07444da89b3005d368e14b8e169b3717b411947a98a6e1ea499d4d7586ce08c20a0c14127a134b62e581c70b6a20f2153c28905f90a8615383e5054134062bc8d00995f17549c284fa83c3172c2e68c4483b307dc47c40d58592078406a88d503b1327e27e855f0a352cce184869b237123560fa81f7163d07666bb81f3166503560f082c901aa509c0ec843703ee235436c8caf082a36ac18a8c9f0146366c33f8d751a5a10b409887932866236c46f881b0f760a9c2308219076a0dbc19783bd1aad35d66578dab1b361b6433f8315082a50cc46d881b04360a9a64fccaf1b560c5436c84150c12368c3c9867d0ec6236446f88290f761524a128d2c91ab07640fb8caf086e509c64f88d51b561e4c20a83150cfa18246d185b90ece237c3dd88d910525092690c70d089e33b62ec877c993f32bc6d58d9b0cfe028c18a84150b7a1e4c3b388db11be206c3dd82a708c208641da8c97043634b264bc13106e92ac620a830728d523562a48d2c86b323541ac41d99ae2327c210868303b1160e36c851a8a1b175425884fa89cf114417fc70b0bae1df20eccd770b62173464f9427039207646bc87910b0651cc46988db10c621b427084e70a1a028c3048d7285f70bfc1fe82fa945717540b2857b0aa1182609993568a9310b464b41d9a84e07646b9813326ae028c0ef842d1a42170c6bb85b1193e15f46bc87910b06237446c88db108220a440d84e5091614bc36c8ab1076a517a0ecc1d90a1613346bb85b10b9a28ac5178c9f039235e4345879128ea160ca3988d311b6156c923881b0f6e35d42a4876b0e1651dc00a8ced08820c2413c86cb106a0a7c31886cf0c121bfa2a4cd770b9a35ec3cd84450ee24844379849b259618943a441d98a16132c6bb85b10b9a327ca1384db1af21a2c3c8858328e6234c46d855b0a22491c40d8d75286e175467680db28ee35ec3cd8c77205a422c7bb90510d22049409881d903ca13ec2a490d2a8ef1c2c9bb54758ab250eca39c5b127ee160aa36c30528d709e41514c878e3a321aa2dc14f018607aa680c1330a552ac60e180ed03b92066228877e86af20ac41241e181aa0b2455881e128b610a41ee81c903be0d5c23a846d27661e0c3cc8431089235646588dab1b4a36bc68085cd0b5e108413c83051b3a1a2c2c1868311a64614923883506fe1dc21abccb10606077c1ab80a303b604c440c8d2f04f2106410d8da51b3a1a0c371829f263650ca1abc357039220642208421103209e40ed830307ba51ac6978d9d01721a0c3df832328360dbc3768232a8d7206413c830303be086c14e881b11b636946ce86e328650d5e08481311b5634bc40c841904f20d5a40cc31d1a010d5e18181df04360a7440c881b1052236c6d285af06ae0c946ac8f730f064b921abc6e306ad519e192823b0772) (ReplayFast.packedGroup 6 0x16940e88ed905f20b549c282570c46012c11a8f1b005e11dc1b28f650a6239bc28a89e6a9133cbc1338ea4a8d70f540b5946aa90f073c0e88483009a00baa42c92512b652060f689a0a8ff012ca13547d8c2e2382a3acf371cea3c8400e8d751ef139d675d8f2105d639d2a35c7130759515e30b84050b4a19ac301873d0e621b5a306c60d26cf13d4079460d8c1a4d6c7a4860d26b637f49b38f2f27bb12ec06a53678152073c0e888bf29054d6e003934d8c2e19c43304f71994e2dd40f88bf29e3f00749a08e6c9e0f0fdc2029003284e01541b94eed9dda12fc25d8f2a9ddb3c9c2628f449c5f12ec2798f48991b09bc78d460d800e10240e783f703a20354646860d117e0afc717460d89e63af426384c10c193af66fa84b91be132360548273191a32fc0544c8d81aa02a420481cf07fe074445f8c8d1be212e46fa84f505fa096c9608de49c5f188447045238a46126a70fc06b26b532fe1338de0991b09cc054460d89e63c9a24ac66b25f502a60548ef9191a3ba430680a91df2125400380d5098632fc70f4c8d81523be400384951c5e12542ac80a91df2167c2d28c8d1d8a4d1475e855101aa12f444e8ef09d7b15640e7859f0b4a38d61ce8179250e1532717ce1f01a90da60e781cd0b3216940a283690285387e26188cf1dd932fe0268eec991b09541308e9d009637a2446c26d1d3912560548ef91dea12546468ef1111a37a402686891dd92236018826d04ea130413080651d3a3ba47628055268a397c7848cbf02f606bc740885790ae223265fc06500624cec740888d02fe215a646c0a91df2323465f8de8991b12540548ef900963a7412a8c8c997f0984646cec5136b1954962840907fe4a8a427c1e51549201611382be8f9b019403180611de23b149438e808f9309d41368ee9055e3a7224ac0a91df2001c4678eed03a2073c24a802f090a3bc4344c4b901a9125605484951df1183613a8de8892b0844109834d9d3a095476240a9815202ac0858006815b26740f78a428157073c0e8934c8153001c30b840907ee00c40548eed015637a40568ef5098a042c2f886490c8e19143448ec51de23c2415f80632692015442f8e5f0f86065c047410b8c2e1982056c0ab1bd2001c30b87470cc23ba4324825d1d8902ae05480070c2e01240568ef50cc2190c05540ad9dda012472f85990b4a1564288852b0ab2185c2cf85a50cc2191c3228ef11e12153425b85371b4102ae7818e5f1dda0fdc2cf83ff0b3210142d2873b0e821cbc3a38f070a623c2c3bf8f091dd20dcc28a876d069a34fa054c059009a015c74e8de91cbe167c2d2826904a63ba47629345267a19244298f091d020dec03087471dea154429d9375264221749a492b51de1001e20483f7058a26d40548eff1c36001c7768059009a3a746f480ab04da09a477c87471dd102ae0268de900ae397c77a819700b23a7414d81cd0b3e1694136826904a602ac77c8ee91d8a4d1499e86491e12154474088530a762df45708cbf02320f3464640ab809a37a402c8e9d00ae16642d2852d04da09a477c873d1dd1001e0548e1b1dfe26d401883f708120b1430584df015a0a6c74e804b00aa37a472f80071dea13140cb803510aa1f0c047806500c6017c7788ec526ce38f2003c0551cbe012c6f4848b006207342cc85a50156042c24a884f10aa1f243e182310c4e3c1c29885151a662f3c08880068217131c8018ef88157012c6f4805507ee101405584c71df21d1c3e683728157015472f804b1bd200c424a884f10aa1f243e1810b000f023c00380aa8217015472f804b031e37a2056c0a91c363bfc26f89b507ee102416280ad009601546f4810b0c1a3ba413a8ef9195a1f36262873b1de9183608586271ae9042e72f848b0b321694783853128f902b624580a91c363bfc26f89b500620fdc20482c5015a37a402d810b1bd23a741348ee88217137c305810b02f606d40d38ef51d02131403092f70929042e26f8adf011a32b2056c1cd16f201240ea8e5e815326d41fb8409058a02b4716860d1e662014700804b1b46387c05480e71ca102a67a6804b1d6e184c10480491ce611ec01881cd012e01ac0ea80a901261f143e68aa70f3a201c08582249c3f13cc05689b5100a38040258e1f1d6d1f2e0be87ca9c3f10241ff824f04ce3b747ae864928ae4b12402c0ad07ee1024162880504e63d72402c2651d6e187412c826f04623b7478f8649079e214a306c059009a3dc475b40ad936a0fdc20482c51c5e02b475e946b0092387c14c860d09be38d4736947509e639a2306c04d009200c4a128e670c1a0a641338f2f100a0894131834f1e1e1cf479d4805900a1f2407393dd1c8551d625b8caca8d751ac7174ebd87ee102416289b51c5e02b475e946b89f203ca75ece1f0532073402680491d7a509473381d501262a9c127826304ce05f47668f0f1e5e4cf47424ebd809a0124025829909be38d426f83f7080a13cc6568e69097239bc39d83770e8e51fa71ac1cd28e9387e6e8804d009601246d18e1704ce38a470f8e151c4216642d284f31c461cd439d8e351c4e14ac35f84b70a22369270fce151c2e38841fb8599080a169471883770a6251aa056c0ad1c5e09cc71486431c520fdc20482c504b209941378e191c2e387c429861d079e08c2056ce2f136a3af4a4080ad04e6)) (q (ReplayFast.packedGroup 6 0x11745df4ef59bb207342cc85a51c1214c428a8bdc9da3035432e80e91baa03bc6e881cd1bc235ec12a8ded1bca4a1c71d8ddd063607948158c588a470fdc0e684051bea3af4a4784b90c42148c02b8059284a38246ec8377069e07545d14e47808e185c3a386611bda17c47238ec985661a1a728ce511da13a860a38e999d4209a412e8e989d433b241298ea09dbb3c6c1368ea0869b09d41a64ed99dba3b641298eb09dbb09841368e989da33c6c1308ec89d6f011c00980850a4e3a46a4f8de49cff0ffc20283b504ea097476c8e738caa220404292ad1b3612d20b0d2871c76195444080851d1a0b2c17684b506f6393429a81e502c139a625d8f2e9ca309d412e8ed89c8f011c6bd934d0699389ea3c8de09af709ac13a8de0869b37f41348eb083d305ac0de41478c2e0ae2023c0f1069a02441a6807900e616a42cf84fb251e0ffc0a383f708da0d340e680d513ce01e403b8073008e07a46bd8e2703ca06145678aa503fa2b126bdcf1b1e2612e478749498c460af4119434d81da02a2055c0ab03de07dc4ad40ab929207c45234047839e074403a80a9008e39a4055834d0426521c0178485264e06b4a4440ab80ea02a40238d7b0156198250fc985126607f44d04a1d839e074450e8a1f005d389e73f825704a23a047238e7c828f051c0768e26828f02442d4859f028e03c4739807300ee01e403a8e7f1d02096c7284e7381e202a402380949cd30af4a3f4e519d1a515c27d4e478096149a71ec61727b1051e0a38013008e389e07880a89c47179c3424d7b839e07449ad434da70a0d3477c41e99af638f20a3c9e701da03c4054807700f207a4311823506ca051a0f4d2fd03d2368e30b8b438cc2213e2f8868683d34e1406a8ef91d8a2d0c25c8da2828f03b407880a900f201dc07389e7076a16642d2862308ee08d4298814703d2397472f825b0e8e39ba0f4c1cd0e8e03540be948b292e0754427414787fe102417b80a900ba053c0e6859f0b4a153c0f4820b028e39b477a8e4b1c4e0b4c0ea817d1551051e19d81471c8e3c9c7348e23012e4ee20a3c1471cce380625b80d4828f14e40e68181028e524455a4da39e9209547544b439d4a09547974527856649820f4c5a50b3214ac2cf814f0a9e3b547688ecd1cba051e29c851103022d0a044c1e703d24e42003c0070026051c79980d50a4e3b740448e5100fe01cc6d140898a4e3b7406a81471e66001c00980891d2201d40418da39c023d3426084bf1eba3d5499b94ad26ca186ca5340898186149c76e81471e66001c009840907ee0ffc0448e0101da03c477f82f7058a0b4c9df81e51b462fb2044c527029e001c0618089010e051c79994a31c5b191c9e0452781aa051c79980070026021403b8f4d1c0213049cf8f5c828f035400380130046051c70084c709763d747a694ab1dba4f7ca564147800e004c2d4859f00e601e403a8e511e9a12e425b8f5d1eaa051c30e888f09f5051e748814701da38b20a3ceb7039e0fdc0e68405028e39cc0d981450286149c3a38370828f1f2c0788efe800f509c00381471eba073c0e880f11c0203542638f33117e09b475b5427828e3d7420481cf07ee07340e880ed01de380406a84c71e6622fc02994a8828f051ca1380ed1c01509e0a394af1dba09641298eff1d6e01441589426a95f051c20483ff0c924b14a5780ef254552be0a383631e664f747a65339897612a20a3d3391e9a1214a578e010c8e4ad40e783f7039a10140e893c10cc23ccc2f786190c3a00bc02d80d5098a3d543a3857b0aee0dc40a354af81e2001a99cc0d5000e129499c8edd000e52bc0788e00a95f073c0e884bb1e6622fca5653398b52167c9a7933909f552b61298eb6a957073c0e88213010a00baa54c2c10181529e1fb84050e8e0dcc11a54a581020e7412254a39dba09847ae54a183e230eaa4fc2551bc152762e084230ecd526e78582591dc93c0e78182591dbd526677c84c11de1525e0548e4d01e6279c03c8e430972391aa4ac4c709923caa960ced905ba3d8271dc085258135ee726825b1c75356e6ad8ec504e63b626adc25904c23be2681cd031af60c2c762823b1ab5524e1378ec8a8af0084011864328ad5236054948d01b23752a47c8cf1d7900460088120a91b030c079460d8e161532054c0070c1a279c054493d927a07c44b9548b9c4238a425c8e22a91303547a2d48b291212e42618f44a9173c9c79784bd1e555226a458f48a6b717b42f7802e93cf18844dac04d093d02a69ad80a9291a1834a47804b13ce4d6c05480d5270a26d4a44548f93ce02a40e881cf005e17b4242935b291e1832a48ce211e1e07541b28e66a91f096c13880ab012a0354a448235292212e4766948f1e1d5246768948f1e255226133948909723aa2a47c3cd10a5279e306948f290e279aa47d35b0152523610882132709279e9ad8e290c1a02a40038409039e0fdc0e681d113ce13e4726948d29220afc758948f052a39bc49c8049005d524620481cf039a0ffc0e88623009608d4055802f12c60c3418b893d12920bdc3f78852a91f4e14758864f04c61f2c78d92bf1d1952360e781d103aa39bc024802f090a3d240248f2f012a06cc06a948b896e3d424f3d35b0c1a02a400389e701ce10241ff82fd0c1a16a42cf80e7258213ea4f3cf611e5e10240e783ff0b32) (q (ReplayFast.packedGroup 6 0xc402f948d0152020404594570152020c2d4859f00f613ea0abc3cf07b605d2091c10b080a0ffc32483b30b3e190c3c080310c2e017c0548013046a011ca46864901160d9c17586431e0610241ff82f90c8e16642d287470e860f6429684a329363bb43b68d0281bf10241ff807d05fa091a045c08b29263b12045c25904ba3ba202fc051129100c60238147006100d69518e3a80634f44762945f1d39002e003800b011600d40a380df0246011c46783ff0b3e017c01886910f021d0c3d685dd0f5a048c0ab83dd033a4b520abd2d30f59048e76a82531d59037e30b82b31685017e0a380470e62233c391852700aa017a018d28f028e00d430b808b1dbe22fc7ab8f7b04a6097429382b302ae3c8473a803104623cdc6ba833b098a3de42919474806b051c023808b1bf20ffc2cc84050b4a37940918ddd006a37640c080df1bda233c1d481bf04a20e042938157284a14ac2888b1481bf37746ec8df9030237942cf83ff080a16943988551076638341c4853b03762c5a01ac047024637746f2808b1bf210242cf83ff080a16940e288cf0e6215441d98e0d0c7e0e2429d8d67006a2874a2b8e050f0235a434d8ce701be0c0201ac0470e6238340458df90062015c6f8803503cd048e0238de50246057c46781c580aa149a0afc047011637e40e7873105d6069c7068de10c7e057c1bd81c51be20da401a8045002605cc29a81e78e7a4ed470441c5839e073402b83cf0285057e2cf85a5253205d4041854c8247011c0458df907ee167c1ff8599080a16946ec812302ae233c6f087310e7a0ddc704852d0a260d3c69e87431c221df43c28d3e82af01642934123808e37640458df91be200d4091873d119e149c00987231bda37940e783ff080a0eac7068179070618fc29a85e0824700d4023808b1bf23764021847b1bca082c30b8e090c1e15544258851117a017c3988e0d0c7e1b349b7889f069e198c7648de080bf011c1fb8405119e0dcc1599002806b011c0458df9096e38f46fa400b800e022c02381cf069a002c10c86230a4e0acc02a80511aea004c018805904620cec02f8035284a37f46fc8dd91c12181c26193d30a2221443ee92a7117a4d8c9b78ddd0d9a38341d0817102f205ec957403582ae057c7378e291eca3cbc0cb85110c1e048c01a415f84c2525470c8e5d1dc23b349a081971c4d055e7a882611da9017e003800b0c460acc118833b069a35d4045852700b2015429780310026014410c8303008e167c2d28e1701d24d142a8815f02ae017c7268e4b1c6e39547219495038a4d020abce8d1d0a39647458e951d26181c01a85110d9a4d8202fc05f02ae3d447958e6d1eb252540bf92f71e3d055e0ab853b1ed23cfc73c8607006a0716945936282af07140e68157041a083c4e58951132e107c0f38b0082af055c73c82ed1c65055e02f852f0f7a39bc73b8e671c2a525431893410a1e4ed423d809710aa31740ab87ae8f7b0bb47148e311c4252549a085238d9a0582176c18b00be025c9dc8f2f1e7652549ac92c7011d057e2cf85a50aa200c4a128df91bb237446ee8dd51c1a11ec9b1851101ee025c033853b0fb229e43ce400b869a022c0238523001637f40748dd502be37e470b8ddd268a383429d859f0b4a154410981cf03a207940c38acd133606ec01783d500ae220475e80d482bf011c291800b1bfa004c042948f01a9002e045834d008e148c70b8e7d1af63d4400580851e9214e425f8eb1006e062c03088848017022c1a680470a46385c73e8d7b1d6200dc7a8818b00c2167c2d293451ed2154400587bd011e12fc44e8f48801714ec0c5806125ce1f3c3f093491e9238ec44082cb05da0dec71c800b02bd385e0e7859f0b4a020494e8e349af7022c1368ead1093132406a434d808e21246bd834d1db935ee6f68d7b1bf921260238e2f0116086431185270566015402880130062016411888ad067603a470b94251bda37646e88dfd1bf206644248e278a22048a70bc0471c5e385c713805f1c823d4478d8e291e5e13140d08097011e4eec3de8f490f9e4e0c71d4e4180be525413a8e631e1e3c5c0cb92f7109138be7288dfd1bca097c6f64e279e4209d47b04e179c9a09d472048cf9d3237846f282511bd922fe76f82531d751eb675f82531dc9148e76c8e911bf9022e75b852301d203bc46786230a4e0acc02a808b0e8e1cec78341618f5a4dba045c23103a2073c45f81cd01aa0234045826104ea197426384c11d9a3c3ca488f2711020f3455c408b81aa023404581d1039e22fc20481cd07fe16642d28f2f1c5239bc7268e2f097607547a48e7f1e3635d40b085311eca4b041808515171d233e75b852301d203bc02385a90b3e3a841a68ed91dba22b406a808b011a233c71380571c2e058427d4e1781aa02340e6826d0cba130470b8e5b1d52075444e857b1571389e06a8e2704da131c7524e2781aa02340458ed91e5e058425d8e46919f3b641098047039e074401788cf090a389c723826d1cd13a8675085229d6f148c0098527119e3adc750c7471d413ade76c808501aa391c25d84c11e5d38e6726826d1c7139f6746826d1cf9391e7a4826d1d51148e0238e471bfa03bc6e881cf07ee07341ff81d101aa19742918eb71da2086429382b300aa22fca128dd903aa3bd4311823106ce1cdc6f68e1108e2) (ReplayFast.packedGroup 6 0x1e2454f428985123352361c7b70d85494698d87628fef1fdc1c551bd86de3d241195035a6360a9280ec6230d0d3f2e37d87749ef70cbc37686e904813de63ac93429ed31a9c35686029ecb049c1b94f619dca020417b4ee59dca0bf27aec64f10a53d6611d905a9eaf14142d54f5594d229b40174f518b9e1bec1c9855f09fa05545164f2b8dde170c79546299e9218a41b74e438db2390a7a6c44f279d3d261b7862706e53cfe216813b06ea01440ed4f3b99aa00ba79bc42105463cce98d87689e5f0dc4207821904ee0a7a795c13f1e1d3c9e2de867b0ed10fbe3fc83ee9e470dc43118d669e43072c1fd92489e3f15ac24685171e3716342704f178c4623821b3c443103e0d9a789c27905393c3e2bb92509e1310ec41a4d4b8bb21dfc35186a91a953c1e21d84431ad93c0e13591329dff11042218c6c9df33eb47cc826b1f693bd60e181b90af605e265fc3fd042a32fc0914edf9dbe43a4a168fc69dbf3b7c130826d21a93bc6a17913c9ddb143c8974ee58d5a214c17b4ee3a6fa11ba770cfcd227a094c8794edf9f3609547d54edd8942056402982be9db32f9c34d8b929dab02dc050470584de09cc12c91428a07095c7d741618a061c1437481609da31abc1804ecd8af6154a764c32f07513b167e58fcd0eb63f2275fc42b027602fc0ed4ebd91a63aee92383929d6f16442ca84fa9d4301d40b8437d86fa3a82758c23b078244b2756c403057d399e7338fbc9d5308ec6b545098a1216aa091c5d9038a048c3bf4ea58eb63f621afc35f081d3a8621d838305b24f0a74cc57b1cd13a568a68fbd04d2437a749c42b044e04ec1b74e91a3c2432c0c48ff89d1b0cbc38683aa9d1715ec0e040df905e037a742c22903cd3a06a1794590ef539fe17e82f70c9e39f603b88529cf3143c8e84e778b9e1eb273ac55f24d939be0a8838e911b170c4464e6d810232ba734d4592526091404085529ccf3ea412a8ffe9cb30cbc71792670eae3962731c7931a05397e1e483bd163103fe19880ff06dd397620b87649cb71c743c04e59865e499c2268759048139562ea85269ca31bbc09c83748c97192c38f4e4d8d564b32725c6430c05391e1458b428ce7134c35186729c8708641b84e41a25a488c8c14e3d9102154a71cc48d09c938de10b8b169c6b15ec719c3af1c764cba718c759050e103a717c42b04521bb41b8436786ce0b82714c7830e1a33b2713c67d04f20a7a710c2290dda0dd270dc55d24d938662ec877e918715e427f88c29c2f492c3b34e158d224d1a708c1cf06624992706d035209a44b2704c7832745381610c836e9bfb04ac09d802e9bf316440f14df5886a10dc6084df18856100c1af82be9bdb028c5584de9847644b26f2c64f1bc302049624ddd84760ef48964dd99696056c5674dd588060fd41b84dd18bde17b420183f505120dcc1b880551af7049c0174d75963235940a98c329ad316e43b4416186661b5a00ec1610039359e1b883731ab701541194d4b939e274c3014d0395262a5c3014d018cfa32e265fc3330dd24aa2646c5bd0b822f4a643c70b27112d0e2698672962f0cc40174b15877a289238dc6ed0e951c5e38d871694f30be44e582fc8fcb49cc3f2840e945710dc2198c32943b01449ed4997886a265a4e5c07d10a5265e2198ce88fc31f841bb49518bb21de24a4c23b2279233e03b8244917f1e0c94a48bd8d461a1245dc3ed05c1227611382c286b70d6c207488d827e078a442c3650585217e35586028e2f1c5c301485b8e1a4dda42ac81b156116a621685a8907719ec9854839827214ba120c6030e0e09041d547e188060b1a388c35f058d1c1e38387110c051f7640d82a28fa310b492147cd888640723e4c42327d1022e1c88d4a80830104045429188320a423e1c4c326a51ef6312849a8f5b110ca1e420f8b92083a3d0c44f190d1db62828a2a8e0713fc68041cb885a506a021c04327a503f60e580fc850309ac45d420d841a0a02268c47f09a1198e23f88388c7f11fc41d43a18ba60e821c9c43f072507162ec81c48c6716e4972401d808600722f1c4212865178621791bc8b53170c9b6459f8852077a2ccc059277d149e042889c8a47016498c44a9a5664e4c15f43a1888a1dc21c9c5cf24a50e4605e854886d31c341d64367a48e1dcc3b7858b070e20d21a6c42d03bd004604b803b00210bb618f8472841f156c93641e788564e941b841c58d521c243bc41bf8e161d320afc70b0ef1048e351860282431c2438140df87260fa41c8408f87ce2192045c513069e0482023c1ef1b0100ce0fe81f7154900c60f88aae8017001c0058031008e356c045805f0152021401880470116017c0548d5b00fa00ca045c08b111a3be2045c273290500ce02385a90b3e00cc27d40478062011ca468de91bfa017c65f40338cd600c420285a51ab6193c04592bf011e09cc1328f491c9a3a34758847d00ca188c02f80a91c52008c0098033012e4bec11a836506ce39bc36b80f727020b2c06687d1264a1e8442d85e326724acc797408f8062022ca4c8e811de23be43e6826d0c663a74254862300be217c0548e1b0f86004c019808f0f9205fc72f408b811609d41398ee88117323477c4031806219140854031811600c402f80a90026185c11a8047291a048c784826f04b23c8c77194570c920f3c06f408b808e))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c18f831d1e0e1f2476c8be9199a34646b6841b043609e4192926d8cfa2c0276cc33f06060c7c18e8f07238249b45d78b7f17263b6420c9482a4db0cfc181831f063a1f2493693e919d231fc1dc821b297a31fa9f4c33f06060c7c18e87c927d249b29fec81f10564ff2a45c1e507154fa6783834719360ee4173526d9e0e4c2c9368be9199a2d4c68c8d6d043609e419293e8a4db49b45b48baf16fe2e4ca458325083209e43eb54c397fa520c619526da98a49b4a38c1ed15ed49b61a38a928f932f9c6358ea91996345c6b5841b04f20ee419287d6867f0cfc6a28d4718462e843e4933703da2c223e4cc23088a1dd6181831f063a323c66e83478d36107ca38433f888e47041a383b50f923dcc23a8411084e0c0c18e833f24da2fa45b48b7f172611142e98774a4db49b46668d19043609e42e0867d1dfe20de713883710360d0446d9432a4db53142e9844524da31fc3c2867d043649a446d881b0542029c683526d8eea49b43d688e5249620ec65c47758d360ed410d8d0104f20a7c580887f0ee90cfe1818dcf17ce31ac6658d17088a09e42e094c9067d4ffe9ff829ea97f15f494b81c28f930d1c1da844728a21f242378427078e2b8c96a88e08f930c0c18f831d078e2d4c3e48ab6a8a30f1c5a8533787a211d279dc21b062643ca470c21b11c12a4e5fe81ed15c5238618988e0868f0d1c1e9847491c33404a284347a3820c0c18f831d29860f447b9841107ea2a4c4708d1917d2333477f82790436170433e8e271602207440d87b911b650cc1a381d7014e36ea470c31f063a530c1e88f7307ea2a4c3c294bf11c243fc99b908903aa41da470c21b18fe34044704a9397ce522454994c721fe422483b4a93952e2a4c08481191b8615f40de81c302c6059c07280eb01263ceaa63d489298e0384a11908920ea1d6c83954c9814e36e2a63c68b1a0243eaa61d4c317d231b40f68b52a9870c7ca6194c7297f52fc5bf54c7a9860c7418f8303298e1f2657187c915ed531e181831f063a530c0f694c597fa30443e4c21b04f21f22a61cbe718d607b45a854c18cfe029c15054bd87ba52f2173c3dd05cd52fe10d83d3297b1e1433e85e8906f106c2e0867d106a2c04469834b28650b9618482790836072421d8325106e0b9441781e5071d52ee3d694b9a4f620eaa5bcbaf03da2c62a5ad27b0ecd4d662bd9358a9671a443bc423f82ce08fc1d74dd9a63a42240ed4d759bb235d2381c5c30e0552c62e19306a697020494d5265a696326a6ecd2651bb13aa67548d16a95f170c29554ad817e04bc0ed53b588964ed219cc339081d20662eb8818a473106c2dd9238a957479ca179144a95309144678081037147060e381c916d13bc68e0823b1de1529e1ed8d44a947076ca4fc6e302124ea2a4dc3bd175d211e4238392a933105c1db8633292f498c97642e3a4aa0b8aa4ac6590ea1500e3779402a9270ee4173c23b0f0a0b9ca17914ca9233af4934548f87b22c22a46c15b022d23863c282e711c247b23d7c16900e6070219fc1c70f5e0cfc0eb4fcb887e3f2aa45cb9304762eba9e7c111279d522610d8cca8bd347b4a1190fe85271064149834b067a17a29e1c44727854d0e20c887f104e4d0c15054878d36520e13c93e2a8ff104c1aa547980aa0afaa3ac4170ecd1b4e32886d28eeb239441087750de64c32a2fc43d088a35b2a2bc27908321e9a737c325077639baa1ec6e31ac150ce20e8768a7d70f8c19293eb1ab950b69258763284f21fc3d38345053d4b0633e842124964b042c2876691c3238433593c0a58309e4210887f0f4e0cf47134d01a58219ec68052c1a582332aa12c2bf0cd6188c34253df889e17649ef86a30f014ee638593b8a8371c343c04e29889e38a2a0cc79927ad501621d923ea7d3044420d81c727274e4c1a853df8bb2180c38b86a90f014cd638e93348dab1b542828338a7b30c941a94b11887e2c441ca53d38dc616e408a93a8a7a30eec1a84fcb8b9e3f2a9e7c11517b54f2620e883aa7870f4c237530d87da0c8c98653c18bce1ac29dfc155022d4eee19a83aca77315dc99953b5884e11ca626cc4d106d4ebe2e88dca9cb7113c72d53a58c8e180a9cfc3f307590d2627e8518867f0d2419f93af05391ebe20c87aea72720a441b4f079e0e33a421f8d18a723113c38693898f321df29c2c23901860bda676c44f0e1a1e64676534b84f233a23f4c43b0d36173c9a547af8fd21fb441a881b0f5d4c361d5823905c11ebe1f6833d0539045e21f86fb261a0e4a086c10d022e1eba9c1c2bf0c464d6a9bec23f05ed4dbe141927126db0b0402893658c3a08d29b1c2e927354d866a287851a8d4d6e025823485cf1e1434d91f085c70b9c1f582e29c6b1c4c0b58e34a6b31b643a6535382d6175499a5345823250629a1c75b06a5272e32489caa6831bac3a947f58b8204643fa5339a846461299bd019263a43fa98cc05927914c2e9858d1d078e2c62985c3c107722c2297ed2fd1a3a0f0c6a852fd87720ef469452fb8dd6180a97bc051009e0dba42fc6a510bd4b9620a82a28cdb19b427d52cd885a18a2963d1bd00960dba314c1310c521522907c4e5241e4e8a72fce5f1aa20f0459352c18d0636e2957c5651b1d4aa636c9404a517187430c8374a4db33343c28ccaa4cb05540a88c64a4c3020417d5253948e) (ReplayFast.packedGroup 6 0x40de0fa8984a06745a4819904b05aa40da8b4d169235644c28a4c4210ec923d60ff88f4928b07dc8a4492f925e25121b0c22706c1385e44a84171c2d53562bd84b49ca30f6c7284a7d8ac2159c53e530b824e4c2aa69c0ab130a07f449945038a0644fc12c8fce8a0709bc2814fc19f8244bc12e917ca9a3172c2e685c918d1533e0409316a99b17542a74e818b363a02a65c6550c05532694e854c9fa33f3c25c8fd0a98f464c25d919ca98b472c25d91d280b3016424e54c38ece492c21c8fe9908a11827e3d1f51fbe3fa47f94fc39f8e3f0425c8fc2a96f179c25a54ab87f60fc41b854a18262070aa43c211290d4c0e2129302911b10b444652d788560ac41b681da8a13142496b51f5a3ea47fc25d921aa90f08541605471a3ea3f7c7f4c4b91fd147d626084c723e950fe2d885af1a09222e4458700a87b19d4005530b8a0a4c2aa08c48d225d4ffe959849b259e18941ba53eb8c3218741b847058e0a12729d3c43f287e0e529bdd37b1646158c6c3537b8ad2156c5924fb5888e112494947e18b6a16c42d78bce80b301643f04a658b6216bc5324705885a04ec02981da8a131c14284825b04e23eb2284c7051f6a095c7ea4145828a46f2198c331080e0ccc2845361885a38dc1b98371042237f29a2c24d0a994d0e5fd868318a921663118858a6170cc49bd4945930207c44a2492f83ee07f449752fb8b922fea019c03329422eda019c1f703fa2d8a018c033006200cc56281fb16bd00ce0ff8032806307d401850f98c42126a6bdc0491af602521b0c13500b50d6e1b0835aa1b71d5419793a69f4706ec1b281c09df33e8c87c90db04aa09b477c50f99f4609d412f8ef8a1b73e7413090d69f473e8c86d825104d23be286dd14304a63f527d1d0f921b609747d152d9a5b24bec12a826d1f654bee7d0826121b14b6688b8ff304a645923f0c42b00a6015c3f052d7a5ae44b489982751f554b5e96b8fc704be3efa96bc26104ba460a936c331024e041a932c07b00fa3b2258bd273162e103a8b4c2d705a645a28d5c2dd235545260fa890c9e0f492c9d14ef188660e3276cc991274625b2754c43b28213a062d084fa832b065c7e2819520c9065e8c08fbf032e418a6a5c5c928e514fe2e4853e988f2b6c9d18b20906f170c2f045e9803e004c0a5433f8ba2056c0f542ed8dce4bea173c439086e31b2172c2e705ca35141768c8f067e2e84214868b1a023764225842908e20f4c2f442ed88960bb2413c23b21290cfe94a8cdd0bb24b643488f4d1a3a308c220823b11c2208443f8279061a22440538d3485cb0b9c225833f05ca10a4948831f1bb21a2c68085e9889610a423892951d0217643be82ff24fa1cc40ba8d75212e424412a90cc85cb0b9c22582ed05ce4a542ec92d90d464704225833f188e1df434892df05ca0f7423a84710606104475485e907722ebc9328ce919361704220821b0cfa20da2f4d295238217643be86f31d520bfc6a58b9319d231fc6898325087a086c33e815b071e17a44168827268607541a84d4b88824a5474085d90efa3b64192823b27c64ff48a68279104a2dfc6a59345198215f437587532292185c3ad94aa9db328945108baf193604842e0821b0cfa389c40d88db28661b64a1e857d0ea6400c30b90fa9d532ff46088c33043609e433e832508762c02172cea905ca51c45c942e58de64c2c75494b708820c348e0841d05ca4f8c13c8b7e85cb0b945494ea9a3822da45fe8c111866106c189843b2985311e17392951a2e176496c8c6b0882112c3be86f30d220cfc6b58ea907720c94a0888311046238466582ed884e0bb2470c30511c10cfe69082e7867e10a41738d451a8e308c96184450ba633749eb8d1d188e0c7c3c28ef0988f337468e8d451a8e323c6cf882311d24d843d646c38d8623a2173c33f08520b9c6e78c6d2586072468c8441188e3b6468c8d6d064a0c3466687758436106413c926c85cf0cfc2148ed925ae1dd419f84292586376478393eb08ea0ed49ff85d3298e0c34173830d290d4ffe5fe831327fd4fae2148dd925860c0c9ff81c90ba6531ca4382e70772499464d8d5d0436106433f829f1602206c1a088db27d50b9e17394c4a90f4c2ca4354c798fe086c63f8d070cfe1a2c3c29126a90f174c0e494c5064a521c11d8ae302a20e2c41788e7297953169328c9b1aba086c20c867f053e205492394bd8f0a1eb29ffcbfd182230cc62b821b0832367c13c867f27fd521e21f83130832521aa41c31f25214b5e623833ea5ab1074a5c4775867e10a463592c30392111468b8c471ad60c943ba8ed9817a0c7c0ed929107fa0afc3e4c2c500aa50823bad4891996106418282791a022c0219fc7c91a8a351c5d0833f1846517c3ba8ed928162c2276cc7c9174207b46114d9f86261a6c6cf48e184f20b823e4c7c911c22fa463681ed28162d4a470c7c928164b5455b88e1067e2ebc19283b91db21f243c293d3277e2f6c5f085770baa13fc96b844901b60a0c17b8ee5110202042a752d7975e3bc45c948e1a5aa3b643e48b7f0f0a238296ac7c928164b5c76c87c9067e520c96a92ab297a3bc61868ef0a97b51c46084ef18d363bc2a41d4b718654b5e3e4940b1db21f2496b53e984360c4c82b52d7a5aa238454952d5a5aa07b496b4ed98f922f9c63581ed28162d423e4c33f2382)) (q (ReplayFast.packedGroup 6 0x125c2aace7923e5125e394872f0e461cc430b861b22da0e342ae83570f1253d48e7901729de446a1c6c7230e621ca430d872f0c2e45b41ab838d29ea405c6d9438da3e647448f684c523be36ca1abc72f0c36087c0a087230e6218741ba813f1ca21ca430b916d071a473c1ab84b7098a475c9988fd8871b1cbc30d821f02821c8c398861d06ea04fc72887290c2e45b4a49838d29ea0d5a1c6c35506af2cd40fc8bca86ab12dc26291d926623f6a10fc72f0e46186c01b821f1a560d5c24b838d06a9125e29783c9161604cc5d181fd1a890e3639787230c36087c69780371a561ca4398861722da524ca7a84c523da477c69b4357843e00dc69587290e5e1c8c39886170c3634f41ab838d22da143ca49438d9a7a34bc1de8d1f0e26350c2ae94891ff10d5e10f8d2f006e34ac394872f0e460d541de8d1f0e261c346a194f31a910d5610f8d2f0c36185c39887230e5e405c69b421f8e521cbc39187310c3a185c30d80370c0a1bcc20e8cbb1af20f0c8b6821f1b4a1b8c8e790fd23e614443c48daf1b521c343858d5908660c941aa88251056204c1c6853904a6475c4718d9c843f0f0c8b6841d0de6142c29781090aaa473c87e91f3043e1e543c484971b5e36a4428870d254e35642ba832502aa0d541ab88128aab142c1e1916d29fe53dc3ad90ff043e155442892a729f615bc0ff8570a9f714bc6d58563166a04cc0fe8bcaa9ef0f0c8f687951b5532ee394872f0e461cc430e86170c3600dc65d94fb29fe5404a7b83b90696354c88c871329f953de8b690fb098a086c7eb8ca901da53daa80c7290e62187430b861b0e5e1c8c01b94ff0eb654048b684c523be360aa80c7290e5e1c8c01b83b90696354c3899114a9ff524c1a5910b0eb6441aa7dd4f90772354c389870d1b223664a7d92370f0e3652a7ecd9129f715846ca54f9a02e360a65dc7290e5e1c8c39886170c360f0c8b68cbb202e473c8f984b7098a1e248eb8fd91b7a1c2c4714cbb8e521cbc39187310c2e187430d83c322da53d48e891ed21fe13148ef821b1fb603b465d94f781e20b0aa7ac7290e5e1c8c39886170c3645b43ad87950f12473425b84c523aa3f5c471870b1b9d445630d86170c3a44748859115224e131447194eca9e715743c49236a9e3473ca49d1d10eb647328b6d16d23b9477e3ad84df1fb603b480c5017a3d2477c8e784c509be3f640769016a91334f42468d36a4ff52246a2511b9b7a12346e34fe5891a357a7e7c3f107e6152c29383a89b3b3f3c2878fd8996f086c1e390e09963446c128916a995b156c3c38da898f331e43ad8fe5221209a48e74037a92600dc30d86170c3a1cc4391872f0e5249fc65b8d01196e5384656878719621a0c6ce8dbd0ac253be3858db6996332c466785610e163322656d4e108ea0c7c18e8cad1b3a1a0c6584c7998f23f9a6d4cdaf0e1636a2a75d4eb29da0944752cea51fb553b67d4875b1f4d53aea75875b1d2a3f9c29384b71fe153ae7f28fb9096e149c7f7527f8e621ca493f54e9885252c2a73ccc30d0636caa49c0370c36185c30e87310e461cbc3948475063e480c93f94e7292653a4a758b352232441c2628fa4a92734bc585808d29263fdaa75d4e904362b92a74d493078e4772a28d4511a89539e0e0929d29b7536c7d28fd704a23edaa6dd4db04d2097486e54dba1f6094c8a25493833a067c7eb5283968e2d442b38b34a35b09bc13490eaa2c70114128916322f6201c28792b10931458e1128251069645ea803d11522c609448ec4c99808a143c1a58c989dc71d6c35a8fd91f4e401c12882ef1f7132b677184c518f3442c13491d0806f46b430b861d0e621c8c394803718f232b2771cfe71f523f6c25b82511fe238ec7de4cad8cfa19ec7718cb7195a15b456f4ee39a0232de18f8ee299334a0c24c4c798cfa19ec23a94db063e0c746808cad191231e42b08cb70e261c2c64c9493197900de8d6861b0c2e187439887230e5200daa72d1cd04a24552a71c0772589537e8f6912704a245e201bc0371f2a49fe0788474806f00dc893910721f6448c3c884c50072068493f403784d2094c01b91cd23d247b48a284c50f224a7493f818b21653e5680290011fc63e947eb8791008a09447db929d1f2a063493f84b71fda4dc69b88526a4ff143c93f51ad8c2e187439887230e5e1ca4a6f91ad29c345b488d82691fed446e88d875b223945b68f0875b23bd45ae8b6875b22d5537e30b861d0e621c8c397872922324774a6e825104c63fdc8b394df235146b68d6911d23c20944131916d2362537e03b831d275546b635f875b01e246b2a6ed11904d24772771c4271dc5481e919850f2421480e21294ab08e13fe690192070eb648027fbcff51ff21d6c7fb54dba956492288ad115096e442aa6cc44707a611b29dfc325277d535e18a8460a98f0edc230545588a21dea476c27911da1eb2a0ec6330dc633e203ec07d25714f8e22281eaa357531c26384c1231d3c8611782310026179c4294e8d879e3a32723c3d71e410cfe21e833e991b16cc646428981ba0a22353c6a71c8d1026204800b0cea0fdc162408983920222827c5d3209d45a621d93e2a0970c34a2a4e85885e5072698c0831a6124ce4998d730ad22c7a499c56d0ace2c8a47cc48d22a123ce479893303f623e2479c1f103ea23ca30cc6191d09) (q (ReplayFast.packedGroup 6 0x1cfc7b3860f00be003474787331ed6220476d83890816100427984f51ec60c049b98e4e801b1ccc200840706f60ecc29384f509e614d47b18211100e188c7af86650e663dac31b8e4f1c760b2c747873f1ece1b3400680cf110d00367b58f630c6e393c71d82cb1d1e018400680cd11161f5202fc7331ed61cfc7b386cd0c1e11ec04192ad0a8e4a1c46b862d09ea3b6c7b18e4f0416018c16e880b06f608f4406880f11424c943328f5f00be4e54715480b835e05d23aecf1d10164ab432a875c90173c74200840710161d7612e8eda8ca31d5c3aa86510eb9202e4408d9b0a4d201e3ac8757090a532a401c7590eae12149d2475f8eb21d7a3e7c7590d66380c3afc2b320391d762a2871e8e5f3d4c2608dfa8c7f0e2429e863e8e473d0c25d8e128d7f379c76984bb1d9d1ad635a8dfb1e8e12ec79646b58d6a37cc25f8f288d6b12dc2628df68cef3c6425e8f148c7f0b54673463b8062229c31cc63903e607b45de4639988207e45b445758816100417c840707563d047678f111dde3ce41c186bb05aa33aa2a5c70f0a9914ce29984b9097a3cb2299cf4709863ca224ccf4b1e6212ec6ff44978f1e261a1abc42903b50d56287860f0dc908962259388841b01d4024853284133a5412e82511f51050607b801081f7094489e40d185622872044c641260101b601b80458c8a198201bc0d50282186c30b861d0e621c8c322872f0e52022401b8497008a131425b8f9529d653b4389826304a23b140368e951fe20214429406d8eb63b8c7348fb8808b5384a6e8ff6806f02240a080370c2e187439186450e5e1ca4036804501f639f438680d081f732c407cd11904a2459a068c79125a50116394872f0e46185c30d806d1ff211ec04481410c3a1814322911d246e48cc104826304a201141a5867b0cee19f48d8916b044a2cc473e8803100e48d438992b111c6126490f86db0c72227a036c0890282186c30b861d0c0a1cc439186450e52034407c867d00da486488594ff04c609448cc9159269e03ac598929d1cfa4114810921521821c4c033803d11c608948fe88030a7218e497384ac80db050407c867d0cf6034404480d50c36187430287310e4619143978729096e03ec3898e7d200e458c86f854b01da13d42798357201a40bc849806d225200fc1c082dd0c761264405823c81f712dc30288e3222a326491540f981a2035430d86170c3a1cc432287292422537c25b807710a6489438988e281a302240a080370c36185c30e87310e4619143c2879301a203e488394e5253a01dc42990bd0e261c346c988e30a7247e207cc75b0d6a1afc884919724260944598915681a305043c8808901aa187439184b701f21d6c35a86bf01a2444c8d0922704a22cc48b040f981aa12dc0a087910112185c30e80d12222098c078919e81a300dc471870b25a5022606a81410c36185c30e87310e461cbc394916d29e213142ba80890f26204a044c0d50e521cbc39187310c2e45b430d94f1096e11ec0a0861d0c0a0d548ec90ff23da47cc27a854b11c603b410480450cf619dc33e875f0eba40f485b84f30e26406424c8067012e47c4440884b0f3a45343e7863f01f603e416e80d1041a0222409c7290e461cc430e86170c360504397916d01aa53c42628575096e00dc3c8878510264754471870b1b2d204e3ad86b523de13cc8eb45759d4a3e522aac04504490e36134900486af442c895850f22390d562aa91e0843f1eeca244141806e18743988723043e0d540a08d7907922cd464b8bcb03fa36aa0a0c355043e1ca439787230e62187430b861b006e0e347fc835702820f242ba88130ac22d44394872f0e46185c30d87310c3a00dc1c68ff9043e0d5c1aa8141079215d440985611ca2370a409cdc11ca22d322bac5670aba37220a0c1410aba36421abc7290e5e1c8c398861d0c3600dc30b821f06aa0e347fc871306ae05042b38d9486af0ef41ab8c97176215c60f78c34892f31e488382691fc50e361aa87310c3a1c8c10f8dd506ea1ca430b861b0bde17b41c68497096e131428785711fde40047d394eb04a21c4c4408fb88ae315c403b807922c2094488945719af615be076940c892f00dc394872f0e461cc430e86170c360d541c684970ade1c342b8879525a515c691b9207223a538413180f1236115be1de8fe4871b0e3425b84c50e521cbc39187310c3a185c30d8037043e0d540a083bd0ade358c72883568adf1ca439787230e62187430b861b006e087c1aa814107921c4c386832f06e23f3c2b787891b8e39445aa456fa22a3fc413180f123490e36394872f0e461cc430e86170c3600dc10f83550282105c1ba81090de60e3464b8e5117ba17041de8d630e261c341978dc11b8e38bc3c485cf198644549198987053623943f581d6871b1ca439787230e62187430b861b006e087c1aa8141077a0d5c389870d065e38bc1e48b5515ca1e241889115246646c414d94e101d6409a1abc3c916350506a558d8b1ca20504594808d0782354c3898d910aca3fdc04a807500ee3b221aac21f0e521cbc39187310c3a185c30d803722da53c41ab838d096e13142b78d8b1ca20504a7c83550eb63f5c99891d48adf53c424bc48d1b050d5e39487230e62185c30d872f006e45b46bc83571b4a15546568daa871b1ca439787230e62185c30d916d071a) (ReplayFast.packedGroup 6 0x17d431f9117204a093c131916523b6214c96281ab07a20b2c04294d3019118fe25c82672205140e2fa85ed090a120c28186610c6d18363068a4d0f1e2a8a306c7970c1918de8fa84bf099213148fb46358bae16aa317c4b7097a3f82316c5fb0bea17b42ff85751a061e1454f46278bf617d42f685ff1a0619ec536460d8f162942281c50309061214a388ff30c0f17b42fa86608aeb1e443c38aa28a0717b42fa84850aea12dc2814575890612142fa85ed1fba3f7c25e86611fc1151e53e8a8d0aba2a0a2a2c48509124eda22dc5d708b514ce2618fea8a07130c3308fea89bf006c016802900463d542fd85f50bda17fc68186610d0a19ec32e8ffa89671704a20949c89330c743f7445b890a122430643b190da13821cdc5cd13150bbe2818fc0849b1b4412683a70e3e1c8494a42eba35e14f485042af83ea07c455c423d8c62130c32f422d87364e2a102c66b0cde0bf2101c07726b901860308856821b46ac7e140cf884219f42d98766819b15f429740ab8156287a064c17b2092025c8f590c500ce03243ea87fd040608140ea8459210606c48ed408580ee41240668095009202141f881da819b40948d3854901260334742822f222e098c8ed935d0356420c3e590c4819b0fd414181db1bb206c488b826323b5021603b90252092469c0258049222e420c0ed82630f960fd48ed90c5073a3b92039c66b27821a12034c30d27f1018e37d801480bb11ac3cd40358816100401a40018a6e00043d440519dca233a008c055055d003606a800d0022014430e92b30d6a01743a0872300c601a4701875b0e76382a034c7590d09018e00892b300ba014400686b50e821c8c30e87590976018c79e86850eb63cd2031c01125660144006873b0d690176028861d05720044959800d00a21ad46fb86bf0e8e097478a405180a2004400692b309310146008805d098212e4028405d801a00446fb84c725663ca2008c011009603c407680ce80230044039807500ee003420583f900d203b4078808500ba12e4031859913ce0b12031cecf04b63bba02ec00d002201cc03b807500d203b407880230eb2169c3ab859d042201740318e8e80bb16743ac85a70eae084402e80631db50176042840108160bdc3ac87570b3a101c2d1821100ba393c71f861d0c06191432183b30aae395c31f8e5280bb1d643ab821103ca017416982dd1df63c1430e8e4a80bb100420582f700ba033477d405d8b2e0fe49838b59019a38ac02e81d506ca39c2066c59d0eb2169c3ab821100c502162cb83f9260e100420582f71c923b4c7448e251de60b4c0f28b59157e07540c2825b1cd63c541758f4a80c71874031860280d3024400840638c8613ea02ecedb04ae3c72008c04b001a025400884830bda17d411982350722017429986611ea63d2c25b8f3080bb025420080f124ee039c07683f9080e4ca49b581b700ba1cdc39d806300d212e478a82711de501a62418e451dde3c4474381e508b22612031cf6d1ce23c747478e2b1c9e3bec22d81e503aa2d7a008c40b0b4e004402fc0ed01ce0282008c04b012a05ec006840b07f2100420385a3042200bc07a80cd01e203b407380cf067635ec08381ab02c64b1c77282c52952279c0088ef71e32095c76b401180be3b4c7128e491e5239ac105806908f61444008405f896e3b3c77782571e210036042806301e20034042806300be012c03c8095090a102c2d38401080e168c10880ed09e6039c17e80a11c7600bc0678d7b2616041c1d881ab256615d2067c40b07f208bc11a862305890336994936b020d017e02f80cc810b003402f8085019b4acc7984085801a132432e82730cb609d413092b31e5a3bbc7888ecf0ebe1ccc39f8e3b1102149c79a8f411e7a0b2c177837b0a6a1b3479c87010cca228c4624063801a01469598df2801b12143ac87570422014430184b304221d5c3ac848500a2180c326862d0b3a165c2d3840d0da6201c00684c3098e181c23d80631bf6379c7078e0709ea375c16e808504161f3c3af8e030cca1a8445788a10d9a382c12f873f1bdd021612d8dea80c7084424288070816101c2d1804b0466018c994936b020e00bca15940c80c703c477b825b1dad01769b581b706e5014600684c3098e189c311860708f6100420384f500a20174041808500f2377c6f38dfb1c06382c6eb863509e6381c33282dd00c6383c39983a90ca1018e10586cd07121794408823c80a3179c27a86270c46181c23d848b07f2165c2d184b509e6018c025805500a208b46fd8e031c16375c7038ddb0a62078c6e992ad0a8a18bc332851509be025c6ef8e0f179e34cc53080670d9a04342f240638bce12d427984f50c4e188c303821100c637ec7018e0b1c0e4ab42a286b30c5e377c70786cd1bae019c33284850816100406680ef254637ac16b81e5182503366eb847b0816169c6e980a1007e137c04b802f14de03d49784063890a102c2d383f9042203b404a80f101420b14017930b045d003602f840b07f210040068dff00c6188c7af84f301ce03b40788f631c9e38ac77d92a3058a0a6435b82d71901018e02f800d1bfe01e402584850422201c11a8edb04160cec04a817b08f6102c2d384070b46039c0768e4f1c560284034802f1af603d40838e7100224ca42888f5280bf084430e8802801b131423d8f530eba)))) (q (q (ReplayFast.packedGroup 6 0xc347ac42378e4627bc31f829d08de17b400d823713a6282c2fd85f50bfe340c34383090cfa1d7610d90ea88df0a742e0863f1416106c26f85fb0bea17b42ff84270eba028c0eb87f111be340c536883b0f0618b4225846e8ebb0a742fd85f50bda17fc6818475053a1c8c4f787830f322a7c34d93c70cea2684a4e927b18ed0a7618f89d3053a029c536429d8e4627bc13c83030b8218fc505841b09be075c3f6881b04360a72391c723063a11d41ee948112491c8e2f6801b0c7e08d450585fb0bea17fc39183d31a0600244e9868704360c4c33e831d21d51c8e2f6801b0c7e08d4512863f14160ee4192878303a6137c016801b090617043fa93a915061b6439183dd0e8a050c29747238bfe17b42fa85fb1a0600244e98687043619f487d463f8c7e1e6454f85ff0bda17d42fd8d030e460f642128023196627bc96286b11dfe0c3434d834713a60c7c06591370476289231fc72307b210942fd85f50bda17fc92492c308ea10c422589ef06060c7c54f863f1a051c8e0e981408c7f0d1c4e944df89be18fc011801b01291c062418489295d1b461e593b089bf1b4426f8a5c8da318fc492808d14b9199621286648c7f1b44523866f0ab204242f685ff090615ec2be8a8d14ba2a0c27e863f07aa1c0453685b9091a1c8c50586f10dc6473c28b845d10ea236472e47238afa2a0c52e8a6d091a0f542fd85ed09060cbc3e883910396164432d868d0e6e3d3492992108e031b44055463f8cde15f45418a5d0af62a343688a470bda17fc512863f14161bc438086e30afa1214241875d23f606bc39990bf0a7a485a31fca250cde29743688a47090a120c1ed879d035a1e7c4ad81d50f8e1d7c391901523961d048e880ef0c7d1f1e3688b15148d1ea641d867b11b621b4272479f87b61b4452385fb0bda120c1c8872314da1a344e98683077a47323cec3db0cde15f45418a5d0da2291c2fd85ed09062c543ce895b072229b434689d3091a1a0c8e6479d821206e424181d50e4603b480a4369865e113c1b4475f9fa2130426391c68ebb17b42ff848306760edc37186f1239d1c8e337857d15062974380c48d14d91b46368895b038e17fc2f685f50bf6340c33781090036108c2be8a830232282c1eb842528721b4c4f787830af61e6439b8a8d153e0dcc2e7844306460fec476846d063e274a369c42507ae492423a83fb063e46f2368c5ff0bda17d42fd8d030212008c241859f08520d5c5419243014616b434286270da23dcc51280bd2586274c42989ef062609e411d8f370a2a4552368c1090c4e29b41ab80a30b3e2a0c3c18a5d091a139443680bd11b64e8c4e946bf882e2f0a35ac41d0f3e18ca337c03b14b9199619783cb06e5197e12c900487530cbc1e584470751196e34189d28ca30f6459646459eda09b4709454784aa3b9a2a2c94312ce0e4c4aa4503889e3a3224bc5cb092d11e611d915085d7491c92582eb18ee3b6223bc31925010bae53b93a313bd05760068eb91ebe099c780411f864a527a042c08514e61a0c4ec40858cf619f44e440678076035201fc2eb233500ee042803f0ac2019c2a3811f0076167c4aa81f1133500fe042803f097a12dc2fd85ed0906181c31386852411047e04b89250aca2a3204bc5610ada2472033c48509125334281845b007615142ea87130bf617d4242802d0046121c07880e709f605c435883dd089232cc1fa8ee4807700ec0428483148e15842b3856d147e28ec4888703015500fe3038503090a120c7a2803f090612148fb8f290bea17b4011801b01e2463c03391012796096c8a7406789061214133918e807f121404284c31e96120c7a285030bea17b4011801b007e474c078919d04c6095c88793cb22b900fe04284c30a061214078919d090a039c076803e8077021408f84bd00ce140c2fa85ed090603c401d866108b2464a01dc0850bea17b401d866108ed00ee00d80230a0602540bd80ed01ce03c4042811f097a019c2f684830c0e4e5c9ae91932082407c85d907b00d6025c29c81e501ee07543e5803b02ba44143f182330f8e4e3a08fc0670a0617b424280230036120c04a80ed01e2039c08f901b231e40fc8e3939726ba42e483c87cb22020f6c11a411f890a120c0788459231d019e03380f10a05019e04284b7098617d42f6848500ce1164330919c80cf019c04284c3096e1214303919c80cf140c07680e7010a130c25b84850c8a181c01fd047090a408c04b803f0bda11e4011801b012a4e5c9ae90c320fe047c03380f703aa1f2c3ec910f0f3a08d42a488ee8c8b130c25b85f50bda121433091d28c7f117422f917c88ef120c23b84b7097a472a23bc4850906474c26191c684174674261918e828323cca4240858bda17d4330863f010a003400d80230bea17b424284831e8a4f2c0a091ff04b645420a0c5030036008c241864501ce03b4042800d0bda17d42428f45279618fc04a8235067605ec23c84b922ca4094824820b00e2095c8ed81ab08ee0d94862922f210614540a046458036021400680230bda17d424184851e8a4f2c31f921b04b6456a31fc503090a120c303863f01e2466a042c5f50bda121404286450cc2486a322c485010a443428180f104ce466a042c50309060214303863f81e2469c064c4b9232102162fa85ed0cc2140c00d80230906039c0768303012a) (q (ReplayFast.packedGroup 6 0x2140ae85fb0bda1a1c04b828d005a008c00d802901e20c74077823304920d5ca6d83d90291057611b815d012e10a414682eb090a00b4011801b090e1224a6c81710b8e13ec071835700ce05242bf83d9270e155a2e3c2370b66171c2ea87fd0afe225401d924b102115d6a6d8743224e401413291be812f08dc04b815d88b615d204bc5c3039a057493782370b66171c14685d50ffa22549258ed91022025c0fa891728e623fa403ce6704a609b48b9462d916618b41318267049e450a316c80704a23c0a1cdc44311d90a36146839b08d6008c016801b00520c7412480f10bda08cc2fa85ff8cc23be21cdc23708b60a34011802d003600a418e82490c5a0f742fd85ed0d0e006c119808529bd0a36a0580670f0608dc2ac828d138a0e6c52f85458b660ce69fb80ce851b1e0c11b85b3010a0a3446d88dd0f6e21bc3fe85cd12da26a432e83130d950a36042800b046e16cc2ac85ed0bea19843c1801b04663b642e685df1126491c14683dd0af60ce4303880e867308dc2fa802310a6151477c80ed03660d5a146c01b0bda08cc0ae82eb0bf612140168023090e17fc014844b0bb249dc27d80e701b60a341248ef907a211a419c4811938a4e8c529454583e21512407c767293a108449c460788524eca0aec59d05d6121424384fb0bf617b43438607010a03a40ae44838816120a406c5b909fa0454a0e480ba1ae438412c8f9c900f44b412a91828ffb177c06a855900751f8e1e880088da3109436847d9a1e6448412d90de89733f9c25c8ff08f3b52d463b44f78b66177c44a924b0f3a3b64a3981f7138512e625c8ffe85d71cfc1754483801a0b021fbc44926a90bae2fd80670ab217b411b82eb0c1a1e6c34280d529a61e740ec84830cf6021409e879f13510bae03385fb0bea1ac417583f70fb10bae2fa85fb0d621a4403384f7046e16cc2ac85750fb20fe4213842924de0bac2e285df11e615e4a6847d9a5861d1465947d58b9617344d842eb91260bac44a47cf885232cc3a192c28f8f10a4236473f846e116e22d873f03b31f1c0ec89108f8f07fc81b473f88b600b43cc844b19da1d542fd85ff00524a5447981cd08524a44238831f07b20a3419c445b80ce15f42ac845b01aa1cfc313879d0f8e26a40fb8a4c8f8f16c43c8867b0f3e266c4ca89850b92385c96e479f8b6217340fb85df28e628ec44a89c324960e4431989fc8f3b28dc0fb8990890717d42f684850906484491284b90cc248ea313c44b0c4d1cfe2be87550156112c3cc83dd08e20fdc2e293688d1b26a40f889628c4f1e6493e445b8af6116a26fc86d113111be3ca8e5c869344ac8e1824f22f508de26f8a47046e256c237859f150600b4011801b00523d542db862711b221d41a48a5c8c4f006c01680290046137c523823712b63d54237859f1506189c4e993a30bc61e0c36c86e31c8e282a313c4df148e08dc4ad846f0b3e2a0c18f83912816282c3c1863288df1a3423784df05ca291a237c46f0d1a282c3c1841d0c4e297454b8a6d060620ec393c8db0e471edc3cf446f8d1a282c49284df148e08dc4ad842909061224a6c8a25064a0eec391846f0f061e6454f93d3277e2a0c54685c30aee14a2237c4df148e08dc4ad842929b2289434689250bea00b40118473134205c4224885302a227bc11d909508de0c144e9472389be291c11b895b0852536451289250bea121401680230e4611d4239873f0e4e26840b8844b0892214c0a88553153e27bc11d909915191c8e492868d1416137c523823712b610a4a6c8a250776121401680230f061e643908737153e4efc54681710aa51a3649284df148e08dc4ad84290bf617d4016802307b21a34391847529b211b498187990e6e28943bb89ef152e2a7c4d081710d360544864819f21691c8e26f8a47046e256c1ec84290bf617d42f68023003632cc18f86850c4e4b14119809529b51a3626f8a470d1a1e6454f8a97046e256c2d48a8307b210a42fd85f50bda00b4011801b090600a46598f550d0a189c4f786b10d3648342468a5c8d1b137c52383d90bda006c23a9203063e08ca32dc6ef0afa20e226fc5fb0bea17b42ff8e6309be1e7449244df8d1a116432d8a0b005a008c00d80290e463d5426f8a5d00761f1c1ed874120ed1f1e01d8483027206d4541848d0e824742391c4590cb6282c26f84850906297401d87c70e4606d43af472389be1f1c1ed848509061c8a3e3c03b090a120c0db81b320d641c425c906c869300ec2ac84df0afa15ec5418a8d091a0d223cfc65d0d951a3600d802d0052008c7aa8a5d152e189c32e868c8de33c6c28c468d8b7a105c92687668cdf1edc365465b8cb6256c0fc89250d1a1b8c337468d8cb6256c0fc89250d1a19be541857d0cdd1a3632d833b09be17b4242802d003617fc241850b0de2052c337908120fa0f0c83a8a5d0e8e12e4842465b8676137c2fd85ed005a008c00d85ff00521e7c54186f10dc61f1c0a4846f0d1a3d5432d90868f8f1e7c54185b909be17ec2fa85ed0bfe19bc2ac857b151a13f4731941c8f3f1e7438089248f3b07cc4d04701826615f4380475f8ebe53147ea47238ebe41c231fc2cd106911be016801b085e02f441b814903b50a7644293c6846f074c26f85fb0bea17b40168023003617fc31f872313de08dc14e8d0307ba0f4c0a192c5144a) (ReplayFast.packedGroup 6 0x6c045406180364c12028c01b0c0500be00d802e807300e425d80608087175c0af403580a2010c0a380d500a2010c01a8407040603c429684c1095514b60068de304d637ba294c4fd099316e4a0e404d809a1272203c407080239ca255c00d0a5a3c52243d3ab075a091201ac0d500a2010c2558487001a14a4243800d097a14b42648487001a00d41358de2890f19dc01a84868a5b09ac755403581e200d2294c26b1d5d12ae0218051028d121e78c84c91bdd0d5693d83a0828f00341aa81471d450d56006826b04be3a6a0a3c26b04aa3b2a021c20301e2010a02ec05d28f6322202ec6830cfa34da021c05d0086014400683f90b2e101c2d184871bde378c3a08dfb00da1cd470783711c160d2c2558649028e1984701861b0a5237cc2878354895700346f18def04a2379a243c05d008601443a0800d090e3abc06a84c5097e3a9c7168eaa890f121c30d86610c9209a41298eca890f1d0413480d51e323c442628dee8407010c028840107f211b43aa879a8113192473e405d80a201740068eb31e3a098c77d405d801a3acc0288f1d01e209a46ff405180860224028805d1bfe03c402e8dff01ce3bec02e8dff001a3acc20583f90b2e393c0768e2b057e4c1c14a805f001a3acc0d581b11d1e1f2c738405d8eaa080c02e8efa80cb019425f92f8840700341328eb280bf00ec5498b7e80a3017c12d805f00860144181803501aa121c1018df6890f132426087451e8d080e25e848680a30c0c3aa80e7115601dc205840100a1017e02184ab0a623b1c2968deb00be06ac99d939680bf165c2d1859d01da169c10192a51cc2101c083801b1d0601dc0768e1d0426102c2d380e700be38fc01781e503aa05f40498aa48a5b09b4296453184aa14b2255c0430a5a0954021872d0e8a022406a859d0b4614c476b80f10e5e12ac7a345318b3a168c25e84c90a6203c42558df68a6303c46f3452d801a3a7c3a28eaf01aa003426480f11bc514ae74f82551d8d1456783884489574a1c25544a184ce1282255c5510a4d096e12d800d04ce3a6a250c24f1db5121e3a28dfa81131d0c021406f898a0352021c00d1d82183428a8f4f0a5a3db42fa8e7b00de3d0c30984a11eb612dc021884b25ce121c77385310111121e30685151e9e14b47b684a11eb617d473d800d1d8201bc7a18613096e010c42592e70a8e384c28885a30b2e14ac99e84ab271a3a5c2438da08a8f4d240368f7e894314b43228f6c80df14b47b6860d0e8e006c28a8f4f0a5a3db4306861b0e623dfc31e85f51cf6003476087590eae16742d18f5b0a9a14dc250806f14aa217430193210c923b9c12980711c2601349cb8e9707124dd2250cf5b0a5a3db430d85f50a2a3d3c30685970b4612fc709804d24d61282298c7310e8e3dfc29b8f5a895716742d1933d0aae1ccc2a7406f811212ac773806f267a3a5a296c00d1d82099c13685fa8a2b18340068ec10b3a168c2a385151eda099c12a8f0d1dce149c94385ed0aa114562fa8e7b0a8e3dfc306800d1d820fe42cb84070b46191c39e8f7d06ee0d3c2968f430a62145450188030c2e3ddc1aa87471eb50d56366861106aa23043d88d3d0cfa1552296c01b1cf600347608f7d069e101c1fc83770eb21d5c2cb85a30c361d1c3018f5b0a5a144c50146458e8e18322a3c54700da3db22a3c60d001a3b043228e13271a151a322c00d04da3b02306c00d0c1a3b022fac00d1d8217d4306cf2504d2098c2fdce1301e23c322fac01b001a3b043ac87570b3a165c2d185f51e1a03c4709826d04a63db47738213267a192474b86030e7a186c7be8f430e8e3d6c294806d0a1e13147bf85510a7636822fac00d1d8209941278e1304063b9a2f6c00d1d821d1c078864483a3006c2268283065e499c70881d108124bdc017926526f9171e01b866080cf019c7b88b7f09ef07bc5fe449584360a8222dc01b01722322175d0531f0a05f47c640aba6f602aa11bc01b0c461252055cd891b1e157c59340478066315c0238bd280cf019c0f881f716e9019e5ab81fd17e500ee01d8b5703f62af201dc1f103ea2a9a011c4132891006e11b803b03ee006c4cd80670045006e11b803b03ee116c4d8878f015617d44ca855b0b92299400d82eb1352177c44992470726171c4be80db089a122427b403b803628c401d85590bda008c2be8237015626143cf8a368157006c05545f58e02008a2f6c01b0bda1cfc52845ed80361dac306823689130a0c18d82fc890f14f47bf41d98b960216a0987ac804708dc0ec801b846e116c01182370faa006a011c08505d6121c01185ec8037021418f85ed00361e0ca05401b8bda08dc00d868d0bea122444992470b8e1eb40f88966891308dc24487fc8bdb08dc4798085063e17ec2f680bd06ae1a149e380110585006e04285fb0bda006a3f1c5690bbd019e2bd80668beb25cc04282370bf617b40fa893d1206006e05e86850035171e4d887ad12e5006e042831f0bda006c9e382c307ae08d2244c5b3046d09262ec84fa82bb111c0ae402d8796220a014c5cb0f59008e04282eb0bea008c224831905061f8c53c4023805a008c00d80290491121e22483191171121605e82be851b0a0c53c41418f0e4e8a042c085051a05020aec3cb0495025e04b90eb21f609bc7d24097812e3f5c1329184812f46b41318fc8810b))) (q (ReplayFast.packedGroup 6 0x4c322cec30925810d1e1848346880b11342ce4059a1f20162198c405066123b621d8d9e91af108471344ab879e12aa382c5a90e09186630b861886b700341ad48c987b6500a462c43d1cdd22e6225879905fd22ce72885990cb522be46c88291021229e45388af042a08441818485015922be2138303102522ae10a82170eaa112c2074485885e1212453c303004e26fc18b89d4914b07dc4e748138bfa17bc40948a3864a52323ecc2130fb2228c89e8255236d228e127826722e5227e10982111117202c12782651f592136426802690230edc192947e901f0fc410a82110f8203bc16347fd87aa38d23e0c5fd0bde1a12361c6c318ed1dde3c383928bcb1b8436e85e48d6304e41b74677862e0ef4230452ba1560e248e2446f864a4f4a1c0c5b308dd0b5621b843312f10b462098415136d0a5e2e58772805700ac14b867721390a5e1c48381225900ae8c583812151009e013802b07e2084c10b821107b20dc4452862c81f7084c10890f301f64632015c02b004e112422584310a560a5c4ed89b712d226cc4e7841d064a07242e985b30f0e08ec3b286b111a6491c41a82d10ee50a5e29580270892112c16a8a11052e27ca16ac4210a5600ac01384490eee27844f5832504360ee45fa82d48eef14ac11d8297140e1e1c18286b18056009c109913d08c644e4109821108e514ae01580270892111c2258213042226e451489f513c62884182821b0f0e43cc877846308e71cd431642d58b661e1c8a4429784260844182823b04364352015c473004e112c3bb852b0056502c0fa892a805714ac3bb8473004e00aca05844903ea2402015c4730f0e14ac2e687770b66009c2238431004200ac358877118ee1f04a058171052e07d44834297883a084c1928297227a0e2485542978392084c10882d505a2437c84d883f02a2237c47d82970ecd1f0629587770f8211ca358c52b0eee11cc35887c1a81607d448246b191ca492c01384470d6226e40a08a148d6323940e4802708620c94a2b940b03ea23ea295c473004e1124223844b12ea26b44bc85cb0f0e25bc4d689690bfa17dc2f786870d622694295869b0cfa3dba3bbc0270892112c2fe85f70bde1ddc34387c112d226944d6896f061220423e0c0270f0611cc224844b0b9a1f044ed89b71366275420e87ad11ca492c41d89c68f8317f42f786870bee009c3bb84730892112c3fe8a1113c21f045998a0c8ffb10842e681c90f061b640138449088e112c21886e3101e1ff44f28a19150a0c941cd480f884228a455089f3064a033c401c27925dd1ff62fe85ef0d0e17dc01387770892111c3fe8a2711162ccc4f147fd8b9a072401384630f06112421885f70bde14ac4f880cf11a6491c3b883930de627a42bb86610e9d14ae1928421086209e41cd883511a61ff2239c0270892111c22584310bfa17dc2f78601139e2a6c4ce8a2113d6281c0e485d3064a10743718a7f08e61e0c1cd8d0288e70c940e49457105a11cc4ab859f124205441dd84a184760e2a239c1ed28162482234c5d30735009e01383f908e611a4013825b8e86096a234c02707f211b212dc2130422096c2958efa84b7084c108825b09423aca060c89f13aa19ec4e340a987b211b2013c803004e10942148469101e200c01384692815009e00c82150042085c013840f039a03040544349842608441a4489f8d0619f4538488b8cfa289a407c80f111624fa407c89f005600640a185fd0bee17bc3008211101e24844ab8d0302224fa2407c8a303f6257c3c8880e9147084449387911e75227e49a89cf03f623ea3ecc21304221f62445ca0703f62412442c62d0bee17bc330485f84ba435242ec80b10af3efc129912c90a341cc843834b20b1213610a8217084e521ca1e840e815b24bc0568956832721340c9819d033e3e12426c84d1fa606447c3484d8336063c83742eb909a414c17581851f2121360c9819d030e3e02425c8db11be206c3dd92e507d61182407c5fd0bde1a1c108893f12be203c49a88398436449a409c685290d204634d867d2371203e33e8934900717dc2f782130422198431647fd93aa4e8c53847e589e6154a3eac16b10991f2e2eb93b88f8319f450647b18c5e3f723cfc65b256639423c7c5b9107915c63098bb10ae2354a309cc351ad6184c0fb8d528e7f1c2435594548e6716dc78f46a9860e4bb2309cd6b0e66167c6b18c350d52184c39f85491a3e18cc46e886f25ba356239fc7331abe30d4354859f1ac6184c05e8c9d28e6159c6ac4733963630d40fa8d6a8e5f091c77c46139ad630d43c38d6f0c4e07d458d4025804a007c30947158e321c540284717a84e50ca11bc28305ee49c411b82be81bb0a0c05b80dd19a91c1e24684e08e03175c3bc46a98b9a35aa346c6a90d460142156c2ad0576103a1c0c385070244ea33bd0a90706425204ec5d925bd013e389816b1d99006e04e804f003517ce2128cb2848317c41e7832f0be6179c120464589fa17242a0401b80361f02309c01b26c1183600d8e368c07006ca5f45fb80362c5a2fac01b1af517b600d8dfc85db006c17645a780364f7a2cec01b1ef5155600d8f688a8f006c42f41238036048a298c01b197d14b600d87e48957006c72c440780361c5a090c01b0241090600d82408407006c383415f80364a5a096c01b0259051e00d942a8117) (q (ReplayFast.packedGroup 6 0x241c51a46d382ba1b4c50b8e0913751a362e881c908f6120423f89210b6622ac4318715085221c4469815b124e14642ff810913ee28040ed93d7014602f43c1868c924f10a40bd8a05109a107450d8f730c0e1e0c18f883b29ce1d9a490ca810bfe2822484c481132613244bb48ab839207dc51c85ff13f5203e2dc880e8bff11ec240847f0b721b8c2ff45fd8bfa248c47885b3124622ac3c88928915722ac48489230b92120423e89210a82056c47b48ab915624b449188f703ee243c21494189243120423f887b107a072447b48c1921e07dc47b48ab9246172447b81c9114a225e44985de8bfb225c0a989311156225c2fe815311ea054c4868993131e170c41b928512d6028c23d8934912f22ac44b88c1121b1e444d348f583fe260a44bc8ab08fa12042e485410f6a225c47a49078d0613a247ac5c90b66177a460c5c9039216cc38a48ab933e07242e881530e2a229e2de8a6a90d716bc23d848106ae04243c3851926fe177a2fec5fd08f611fc4cf85c90b5e263c43584e10cf6269a435c47b090211f4433886b10f221d42a0817d0a312296240847f0b9e218a44fc5b90a310e5e240847d072d22162e78714909b298c2cf8914902711ec23f85bd28824e8a38ac48108fa1c52407c47b090218cc2f7c6e325e90e5e2f783969017174c43147df893a126c00994b68fb34f5428c47c188f611fc20b85bd0cf61e4ca20883a8f430cbc1e687a08e2b17bc43d85408dcb4e8c34186cd91b621b427445fd8ba20724240847f0abe1e3c43d85fc8d1b11ec240847f0b7a218c43388d309d24e8c33d89d68cdb19ec54346038cf652722ffd3510b1d17f6240847d02a615022fbc42525fd12ee2fb920b097648822fbc4c7098247f22fac92b16b5134e5bf93a317a500664a185d50b8607342bb84ff0a9a12c401a931309a6135400c45ef88fe120441e45eda9563b222d3c07926b9155620a94d68a8f172c2e68c628a2b3f3412e913c81cb039417c44ab862e1e348c640e581ca0c02129c4ab1fa6094c87b44ab84a209747d04467a1b209a48a04465804e050c0a480b72961118e02a936488b716e4203c3b9189504b6335866c803300640964405803225521a4c019124d006e00c801a85db006434642d580321c52120c0190481074600c81d085a3006422d425b8032180a10bc0190be9085600c85ec8427006417642118032169a101c0190809057e00c8554828f00642a341238032048a090c019095503de00c84068183006409040ad8032080a045c01902bd014600c814680830064045402f80320142013c019005d0086228844f048d006601080ad0032084402080270e86084c06085ff114e009c10a80f6804f096c05680c10426085c01383ab05a217dc1a44027815a119406083f11026009a168c0c1015a0064010846684b7030410982110c5a1ca402040ad8182084c108888507b6085405688a701ef03dc2f742158082030412d82d0815b01043a180ad13f2010439c82150182084c1088edf0bfa06ac16a834f0e5a0f5486a908d21e20e2450942d58182084c10890ef227209548da42d180820304231884c842b01040608213042206c43a18ede815b114c05683d5076a01043c180c1042a084416a848505a21184422924b00821e0c452851512c518461328fbc8c0309647d445ff812a3b7a2fec0c10426084482b905b04aa419a020c0c1008217de0138427102503ee12b82631f31010602080fb114e17be1898a4881f7010407bc311114d010602080f7018203ea233c09510150d264838349142503de2ff80f681f717fc07d43498782243207bc0c104260084108935d1dc101062ff80c104260064010821120d243cc3ec80fb1dc21cf43988747069247148d8834f0a26184436686e511821f7c04a939702f642ac07b804088cb203c47a899d101e25140f9892081831f0423285fd0bee17bc30080f10bfe0c7c23380c1000e22ac44f8a9b0f0a340a2ffc5fd0bee17bc300895a88cf17dc2f782130422119c2ff495b92b6398c52149579036236ca3a48f5928a23d2407c981128a290a232c0f112d217dc2f78213042203a43308ef908d602b43cd875512be11944ab832088cb11944078320841308248a690ff04a63f6a4b4c0f10bde17dc10882130cc2201a28ac43703ee118428a8a68914b22944b4496788424e8c34193e6900f201c73390df04c244824b1c98d274625a24afc213042a1144768495b8f2a1e445244907877a0f244834957839a10bc939489f8f221e1c55048578b664fdc319480b84260844405889f10ad04b6176812c8b33166402a852e92ab057c94c494389fe15dc2ea84af0a9504b62e1812d1e1d24fe44094c8927b50bca2c8778874b0e941d1840e927316ec08c851a806f00dc9a049358d06483a497c74d00da1d4a495c63316c9249e0e78147081112ce33d848d0965249608481d6920b175c482491d8e264d4a1a3c443068d10161e78404922f0e44742489f8606227a322c55b0c890ab600682ac849b194c126462f897e18ba488c3bb277d24160b5933491af0c2446b4903801a4f32014c78b00511f561ea87d4804b005c012402d888e00b21b4c3cf06d124062e993e291ff184c5d848fb8c3a4d6a241c3f9090523ce0068e9e819f1e44067437d88824ff214dc419284d0a4e14d829285bb0b741be48ef87d2) (ReplayFast.packedGroup 6 0x120423f80bd14d6229c44f413f801e267c11280a3001e25640998923027e170c23d848108fe07240f98a45072e178454e89d114d6229c2e986e4872f1e641724225801e25642e18225250a2912112c00f12b204cc4838922801f16cc112800f07a1089600783e712ca17641cb80050ab2138c4a3844b11720f743cc822525be254c091855b006e253a271c00f0bf90f9e2e5800f12c211ec240847f1262072441e886311ca219c3d6893b129a138c27081f7014619d433f894708ee24da1cbc00f000a23c42b6894a811f12c4a66400f800a003c047839707ce13a42b48563151222e453d44e9925a246445c855b12350f9e1cb83e7121e24a43e0891487cf15a427443978bba0e5c1f3892d1172246c23ec56101a90f9e2b181f5133222e44d743978bfe15b423e408f800a003c04783970b3e28d40478864872f023c432853e811f17742ed85b308f6120423f87150cf61f6c047886310ce138c05186090a922132047c08f0bb617743ed85b30e2a19ec1cb81c9102605644c985b30bba0f9c3b286d90c66283c09887d8811f176c2ee87db0b661c5433d855908f6120423f880f0146138c433886d10c6023c3b286d9251a11ec42681311cca144c543484d950e18cc507480f8bb617743ed85b30e2a19ec2a4880f0ace18cc4ff480f8c122a1a3edc5b30e2a19ec1cb847b08fe236c43684e3014618242a48a870b66283c336810903b610bc4eb47d987b60dd2336c47b09021b8c3198581a5e6147229fc53f14ea22e451a453f8a7e189c547855b1511003e002800f0b021f642ad85630f0e172c2d9866d0fb607dc4074813827a25aa407c787131e0e5c3e089d7106e2a1a336c59f109a19b438a47db947228d409e839713811f662ad85630f0e24642ffc915072e17fa2c0ca670f0e0e5c2c089cc8e2b11ec240847f09c221b446d808f0ecd160641b8a7b0ace295a29fca3d0ab628e2007c00f0f0e172c2d9848108fe16042cf81df027a1824461841101461b643b288d310c6072429f4581800a1b342c046d382624c2c2a482d102d202440dd46cd8ace03522c0c5cb0b6611ec240847f13260724431886714c650d4543400f800a003c2b685690b0207d44c945818f0e172c2d9848108fe26240e48445107a2394455877088fb07fc517400f8f0e245400788fd072f1a0c409400f800a20dc48c85671225001623e8397000a003c36685808b1f172ca3945818f0e16042d9847f0902172c44245818b661e1c2c781db014602f42c0853e8b1f10a4216858f12ee203c4c946cd8f0e172c08486cd0e2a1b4c4078897039223dc09889768e2b04cc46046d3947207dc4c946cd8b661e1c2e5848108fe22142c045ff906e23f2007c00f03ea16062d9847b08fe160405180bd131e25ac34186cd0281160694285c30b9621ac4c944e983fe28e2007c1f511e900161cb847d09d2248c0028a450f1229ac453800f023a249c3048a80823b028c05e87150da5003e09881331149001623e839709d2248c007800508a6167c4cf8a810392174c10387fb0b021f6c2ff811c89d3241c52287d913a2267c23d848108fe07242e98a6b114e1a0c431886709d2028c94283570b8604242c047d9920e29144cf81c90ba620dc05e945d0b0311ec240847f150216043ec490783e6267a455c6f30031227e43189d110ce241a44bc48108fe16e49ea847b0902227a38ac68313a1163e2e185b3106e0774051853e872f11f41cb858f112e1c5454588b914891c5638a8a3d0c4e246c0fa89988e2b22e452588b90b66120423f8791130607242e68714912f225c53587c115292296540880f1411225e0fb88650f82269a432c1f7131d163e23e8a75153a16cc23d848108fe225c52789af03921734432858f10da21d4452928506ae170c08485191511229654e85b308f611fc05180bd09d21a0c4ee4897953a07dc4d74877a7460c1ca4b43b1876221da23ec3d112b216cc4ac847d0b96120423f8931110b072438ac863112d17f60fb893088fb0e5c4a9896508fa22e44a3447d926207dc4ac439788fa0e5c49843d192b21e444b0439788fa24244a388ab12b217242fe81c907a225944528885072e0f74469814f02b61bcc4a08447075a0fcc4ac93b3063e2584067893687a311f448489470896072445589590b9217f438a814f02b625041e883970de60eb41f987991ee51c5623e88ab12b2172438a490988fa25640fb847d126122ae23e85b312b11b4e23d847f0d9a51d223ec5fd08fa167c09e86090da6229e2d988a68da7028c23d848108fe1b4c535899f13a207242e886e58d06218c43384e88da7028c240847f0b921b940e481f710c6219c455468d82c6059c168447d8bfa1a3423e45818da62a042db8a6a88fb11f42d685810b0a16cc92f892088fb11f44cf8131021224243ca87871306189c4d7447d932611f44cf492788f612042a481db141210bc37189d10bc7145c97985e288fb11f43728549130625dc3ca880e8dcb028c05e853f88f611fc4c1896b131e1e54372447d88f6120423e847f26560d5c2c880a3017a25ac4c7868309d2219c436887911b614fc0a086f3044a26ba346c68d0bf91b4e2d785b114c51a362e881c908f6120423f868d24be04c42a483910b5a028c05c8863072e1c5443388d30de6053c0ad86d3115607dc4e8890714d522ae23d847f1382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161c2c586c9085e02f40ed8109187212341d885188d9330ec621867b0ed625fc5f9868b04f24e8c210830912e6005446988db0d221a5443687b70f0213842188491106a1b3c36446f18b6251cc2ef8bf3112a10bc05e886910e6076c08486f1187125de4b6896f80622c845768ac5088217344b88977165625bc5944977958a17344b885b10e1600645948b230cf625d456d842f017a076c08489330bbe22544348873163e1bc624686f092eb24cca39497388420c2496d49718f222ca24b7c67b00d125b60fa884c92d703642864969885a04ec0ed496586121b1a4b1c1f51875258633d8cce92ab0584376802e92471e0c39681038e8a040a28ad29312aa533212cc515231a453412c8fda8a2b1454137892292bf1ff474c495b8bae4b8449e49599c764e041ce855292ab4a4c9a246578e1e195a254d2b309520b02320c61f06ed12b632084ac8aaf12c42ab49538356069c02d80be86b70d6c15f46358eaa18d23f2c16b0fc9253e201810700c125362eb8e5a8fcb175472d871d0fc9252e162891b0d09251e58581f5184925169b682c4925346048d3825f2261119e3c38dc684a724a412984668b8f1c3c2e34197a93a1d9c20e8ba2832b06540cb81a103323e0a338c5e70ce125061e9872d12774afc71e418d9f8a06347c54809a622223a0e7c1cf101124de89282c292634a4c826942f048a5164736492d8f0e3052495caf30ace2bba494c2531f65249e48d82c5025a1a12491c2571f7924862c987d327de153248dc2c50c460afa081c5d5020600d420740b7804e02dc05044d5850a135248cc5570e56153a36ace3b0e8219246f0932e82071b542a685510962040a48ad2930e821ca4324934b0aa51a3e5fa94328c4b0124347449b8f2a1e1c3c88d9880b3126c3128058922713fc2a680832665243e2da85af177124366248569158d242637582ec920f073c7ab48fd95a215a463048f780f64a620b6c16f02da009a47ac8f50e051f4e2c987d291eb50c4461471188061c42478c7370e8a0dca460c7210e5a0dca1afc00d06bd22ae03080a0914f12bc3878552897715b42b48da6897312ec25c48899d02533205fc169111102de05b80be914b35f43198d22914316bc2d88c52913f1b8c629489787ca0b82444c165004d221e3c38ad2910b1e1c435c79118dd21960b28125037921363c88c42907b0afc161861721a113262c384c890271074a5c80288c231e1c3c88b5488df0eec23744ab878612aa23bc61121bd0b8e186869b05c600a2111c01f00260522110c289004d02fe05f8026827f0884111866c81bf037c473401186320a0c2138477057e188c008813e86cf1a6c13c836711a51fd619287f4901f10bca56480b98421b8c62e46c98cca1a6431886c88fb70f7400447d9a4d21f0698d88908cc7198c37f466d8cda1bfa3d5c12f017e0d5a2f2c5b928e9152e21b854a800b00142f247a5800a1e9238ac005110d1bfe00288888dcb0014450466d800a1eaa332c0050dfd19462dc86e328651616925947525d6161414d44d589aa3b522ffc7910bfb1e546c845db864a3aa22ccc7870f2237322a5c43318610cde21493f2855b112c3cc946e846f49c415f8237066e0ab229fc5cb0f22495a274c21b077243fa271c15d299e00b2240d26924c6155223fc42927e111ee3cc940a87cf0f643e3439784760ef4185912c872b0f6c71042258de61b643a7421f845e03842cc413fa63214ba091c31907b24c0a007c4170f260c3c96d4005827e001400781fb03fa07c409185b5038e120423f8983135e23dc4d383dd0b9634b443088e511ba1eb44b8800924d225aa09fc005001e07ec0fe81f1038e17644c188f708961e64924940b2722386494a897706060c7c4bd869112e2108c4b5827922d1048e002800f03e2243204ec6ef0cc900de2ec809d024600dc3be411d871e097c1ca400f800a003c52281ef133d003e00285c1023a2a7410f8923133e174c00281c7090211fc09f886111a623ac1ee8a950f0a1eb4934800e843f00140f6899e827f047454e8225133d04764cf8115148a07bc00241158f32112c3288396801f274400489ec800b003c002811d15020454545855d14b504560078005023a2a0408a89230ad6296a08ac1150f06003c08e8a810b72267c4ac80050ab204fc54e822511a618cc1f3413f822a1e0c007811d1502267c45c8a45152a10dc20b813f141218cc10f88de827f003c4ac80050ab21b4a08ac00f023a2a044ac80050ab20454491813f153a22e417f92e1148a11445118a9513da1e4c187949907cf1b4c504413f801e047454085b9133e07240028559090211fc2e982250f1e234c472813f148a105c3c486330eca0e8450486d90de60f6c3a6413f88fe1204007899f0392047454085d30f1e23944ac83e724f90456007899f039204745408959090211fc08a8a09085a04fc54e85d30f1e23940f98a4507b211c41f3c44913da52f454a413f801e267c45c81f3148904562dc847b09020454371866d0a3a21c41128a9d117204fa1e8c5d5095e152c2a9945b1d0108960e4848108fe202a09fca450f262a5208ec00f133e04fc00789590b860f440f9811c83c710bc05e81e2823b003c491800f12b2077c1f886090b3e29140e4822514d6229c2e885d3023a2a2c54e878305fd0f469958a44844b028c007895908f6) (ReplayFast.packedGroup 6 0x24ce084944c8dab03741d881f70daa1e0c4998b290f16139c5954933876211243c182ff0c211b561d8947703ee173406e83b10daa00c45958b29132a2b6ca3980cf11a6491c1d086f3003224ca4cac31b017a10bc06b892724e217c433580db12470bec73e80f28dab0ec422480dd063a26540e687c708524a441e983d90f921a2c6ec89230d061b545aa875d16191b561d8844508920c743e392910e8a1cb42e693a311a61fcc9238c770d22036c1e886d505f51d76189875c924707245738ae515ae2b64222841d064a20ec469883504ee248a4cac31d089207c42e689951572111433d810300be033ca3988d30ab21fcc9238c7707421a4437980db07a20bec17e83f525861b5465941038016112414192ab084e0024091872d29b2040a4dcd4770761243622692fe81bb0ec406e878309ce0374486835a81bb07fc06e4927885e02f418d92710d0a12162178283017a246a232c283090903760fa890d07620374a3b85b103c2177c2b68c3881bb119448681f5185226e41d88893248e51dc1d88c4503c210fc3b886f3003224cc61e85d501b625fc42b842f050602f418d80dd1832249c0ed84b1042911960ff890d03ea0ec44dc80d70d1651dc621867b17e607843cd897f033a401407889b081af11340e6842f050602f418d8121090a08dc0ed800d00aa035c0e78464937f034c06b80269377036c11bc44d039a10bc14180bd063608dc24449b9921a00c24dbd3a316ad26ce1e781d092ff51cc5f9490d8762112418e897f08524a443e3878329b20f643a2872d0e861f246ec868b03ea00644db89b30ada24324dbc613184a11bc63049b38cf64464916826723511f2618e82830f910c6605e831893630c4c8df497f917225fc435c78703ea21aa4bfc8b907620c740fd81f516da2dac2e5867b12fe017ca39899f8ada03524bfc00b0892109c141812325560024a6c8922894707ec0fa8b6c87630ec445c84a2925724ac56481f1156524ae0fd81f516c51f8e192858b1e1112ee21d87e28947128c49584bb15e207d4605492b89462d04470c1f518b51f8e11d88e089771e1c25d84a3159207c455983b1167e00a4472924b019e2b7c41b8b390c6625ac58144bb8f0e128c0fd81f516c6172c62c802911ca23ac925886f18b216cc0678bf7106e1f8c62944a3894612ec4a08afa8977128c4bf8abf03e22aa425d878b0b96267c56a80cf28e6234c92383a10de60064495499f92fe128c1d88abf03e22aa425d878b0b9620dc579896b1256215c574497f894607d425d878b0b96267c5f6897f28e5267e0fa84a3076207ec5ac842909761e2c18f883729b23034602846f12d6300a25dcaf903ea304a251c4a30c22128c4d88b5515a617344cf83b113662b9c13c8309019e51cc46d881b1122028ca7484ba9367128c4d88ad30b9a0ec44cf8837169225ac25d8857161926c63c385cb135e128c22185cb133e26c44ac8ae511a651cc92387710de6006494149b18946172c1d8899f106e2d1c4b58b0b2506215a4b5c0bd06ae17842ca831f1d7e0f6414e812b0f8e01cc1fe940d12d6009a251c1f5094621ac251899f13620ec2420c5b110de2104a3049b183ea31bc2d8867b132630044c282790612236c40d886d1122028ca748c630ad251cc270c58909c226b624680d4932731bc214831f017a20dc1ab94d9186e264c1ec829d1be238bc34285f1048e23f61868eb089471e1c2e581f5133e16c41d884a300521a6c47388e911d620bc3db886f10ee177c2ac8569030e067c47e8bf9122a3cac20e8bee91fb110c214831f0bc202f441b94d90b220d5c6178921122a1bcc93a44a38886172c0fa899f09462ffc4c188d3248e1dc4379801911fa51ca251c1f50762267c214831f017a20dca6c835718c2184c2378c251d7e0f6414e8df1094638bc34285f1048e0f0411d913f091a313a4cfc99f0c2226542e589ad157226be33d8068935b172c0f88ad11353108c48a49a78d360c2429f49a58d3625ca4d0c41d1229267e0fa81fb16d62db433d878b0b9601a24cec56710ad266e18289998436259a4cacabb03e22b4a4c9cc63184e11bc61b49918f0e1e4468d498f8f2236f23e4c429017a12143e483568c9b1934017498d884e262e18f94d89313028ca744985a74630024c1d3a317fd260638983d31c6525fe55f856d181125ee211897a92fb021c028497b883a2d6a4acd3a315c924ae495856d0ad233ea25dc4bb166e159c5a4494183ea305248ac78529751b563a28940816f1b5448a406180c202da240c793090120363c9897a86d72564734435f86d60d7a388c42b0e2117de22385f68813157c406435b89364b4a156c42505590906226824086330024141844906321024213835a909710544254069888601a2000c4b70001074621581d092f719eca3a488d817a2232249c493092219b24bcd3a3192925de2d885af167125be1838ae492cb38b429748778cfe25921d8c3b103fe07dc5648abf0f2a105c43b8ad30b9652ec5684877882e1e5421a85d515a20c3c41d92db11be1a443dd8e5b08c20ef456146f1876e0c94a5146cf8d22003a354c4150d511b2620b8876876300c44b781f5180e30ec2d889770762078462284430d9230f42b4808518851b2641b801917e61bcc91893a2876330ec2d885d50a6a1c2c00c8c43187a19ec2b486f10b12)) (q (ReplayFast.packedGroup 6 0x75c13b83f5106a0a946598343291d0016007845303a6081c4008115138e1e0c18e84490f8e08dc5a98b51167a2b8c33f891f159e1a2c2de84210f3a0c4c1ec87390d2e1a4c5848005237508de08a9463001d05363cc89c6822b2b8c5a88af7167a19fc007811516a61a6c2de84210f0a1e74567400f8c76003c0a6831b085e02f493889270be219ac06d82371245003e5938b5115ee2cf43c68b530d36003a3c6caf70c762c9c20b8b51061e4b4459e89cf11be1eec97688d3103e05340e6842f0bc2164472f878d03922b3a3c6c3b5082e10d4187844f0e1a1e0434888ef107e09dc86d83c3161105365938b51167a2b8c33f8315029a275c5a9878d087218ec56781cd0ba6273c345879b11a6237c7bb91bf248e1eec4c385550de60ed41e18e5f26c62c24216890c93af05345718b51167a19fc108d29528ee4ddc39683790e1a1a2c6ba8e5f216505365678af7164e2b8c20a8b51167a072431d814d13aa2d4a0a6cae315ee09e45938435082a2d4418a8b3d0cfe4b444e7868b12ce1b24469883504320ed419e8323161210b41b886ed0dd2084458c837f002a1c840a680c084231c3410849d58ba624523e8c42d0fa204ac168930693a70c6c93847b19f8e18dc3d8486b888621aa320c937080619024e8d27b0c05273e5a88b27139b16f440649c98f2a1e446c149c3a7f612ea495c0f712561ed63da8963855a0552495c1ff12c51ed63da80f701ba07fc0fa8c55183a30ec62c840918a620dca748bf70146238633e80cf263612523dac0f71255055607b88e101ee07fc0fa81551875122e93d80ce82ab07d407b87870b9603744958c55091630b41c9891102aa1bec4738c1d0f6a16a473a8c52891710a462c898b17ee033c46992470052122c605486b8d36412a3e4c39302aa1f2207bc0f70f2a21aa4b6c791177d21ae07b886b138625b407b844b0f22037407b81f50f0610a423883d302ea0f644cf8c250c26520c0aa868b17fe3764341821b2121271e21492c2938703dc0fd81f50f222daa4dcd2bd0a0637941b4499f8f22319a435c86b01ed25fe21293d68dab1e1c5f5451b88961c349eb83d3273d10361828f1281ef07fc07b43b198260c545f641cf80aa073c013424387964eb207bc0dd03ea03dc1218c3f0ac617244bf424387620ab406e83b1048617242b181f5081a158c6a5440d8b622fbc4e18bfe84870ab40fa8bfb081a319c33f93a311b2237443a899f10de16c42ef88410b0e028c1ab94e902123174405851a81ef090c36a80dd076218ec2d4937b03ea16c461f85c90bbe224c44a882b2496512c07b89b88dab090c0fa863b01ba20dc60c8c3f081230f2121c3b101ba0ab412186d4938b225492593c893874fdc9e446d583ea07ec2d8840d16d617242b193f70da926e64dc815503ea301c621883b07c621de21d887693831d143a192d8937307d4614447f884e4fca121c44b063e11fa07bc3b1089e1d54215832f039a103c14280f7079e0da4281836f1bc2090c10a40f7817a113c3aa842b065e073420782851c6208a407b83cf0496220c6f082430c9e08546fc8780936705dc2f04993863e1f1a4c2c427063e1e649e143b183fe0ec24a0c1cf029121de1e084a08f931bec516458f885253620b9c15d005a02040b9449387a6002207ec0fd09250ec61d8858f0f9207d462247c98b620374a6887c90ac6177c44a924b12820c6443b4941a9a216c43e485630bbe2254925894103ea264c43bc1f513091f260fa8c688b1f03742c787c90b9616c443b856303ea177c61489959d76224a3e4c58f076203742e585b10f9221dc2b181f50bbe224c9238029180e036c11b897e892b0c4c24a487783ea30fa3e4c1f51885163e1d881f50b1e172c2d880dd0f9221dc2b185df1126491c0148393180a0c64a398bf090ef03743e4842910ee303c18e8cb306320f645fd867b0d16265461048778b9616c4014869b11d223ac3db886f10ee177c5fd8569106e31723e4c61318ce0e4c37d891102aa239c4a387b50b52083c630458f83ea0ec406e898b0852172c2d8858f0f92158c2ef8893248e00a4245947317d91f2621485cb17f619fc3e6848b181d163e4c58c670ac6163c5ff431986321f224c5c4291315128e4d9889487630ec425149b3a496180a1d8c0dd29a2103401885b103ea158c0fd8b6b0bbe224c44a924724960ec40148b59063a1fbc36ac97b1075122e18e94d8881b07ec0fa8b66876307d41c98b5c81bb035c06e83b1164207dc5644121824210344d943b183fe035c4b180dd81ba10a406b86d5167e0ec4224831d0f8e0f6458187c91bb2122c56f46d581ba10a40fa83b10892035c18e87c718b20f643e48c1d1bb22fdc245c68b0207086c189867d21d5037649580d781ba1b540818ac501ae1e5c56840d79372037436a810307622b1456984390b96035c55e86832746234c46d88df248e1edc3dd84970de62b443cd8555062a51cc1da86cb0ab2525206bcac50b9616c4568880d11a62374018924710de02f421785e1092e177c0ed85910de6156406b892082071b5406e81031172221a081c8b90daa037456883b1063a112433d8103157a1a2c2458aa508521f1c1ec8ac1132b37643ae448b95a2033c46e87b915a6172ca398559084216c4053893503ae122c084851115961a9c29789430425040e1d8831d0205) (q (ReplayFast.packedGroup 6 0x2ef440e80e5072a030400a838501e20ac21c2cd511262091c1228d8f0c9202040ad8d770cba4332158d14529b60e14158909720220754830836d027206a48ba8d8902b2459c2879154872b179c71783950452091c38880eb29b52076a2582b70566215440e86850be2091c078810b1df120762f383950c2e091c48f80911df11a8e6ca944b19ea0c346a8823b188234a497e841d064a1a8c8a287d7209a50bc81d82db23cd1a8e6a88d29064a107497e8d95289633d4186823b1882207434285f10d46091c8a387d705b603a4818481d99ea354411d85e70c2e091c8a187098cba35da339c855017d072e22081c9105a20cc3d387f9067e0b3c16d9186823b512c67a85d91b2a0c3438683d51a4215c412587830d2234a420e92da81cb0a1c33940259b2e3654653867f0d1616f40e5885b004a2ef4400845108421abc9bb92950d4e1c24396872b0e4203043c1876711b6237440d87b903ae042424a81c31a52024473e8dd101c9009621085bd1b2a19fc6208d51087a51dc9bb92951b1e1bcc39687290e561c843c1815b004a1d9c69492fd11a60c948f1882b02391bc62be860902661a340de41cb9b2a33d43788d51104a1e0c21d8ca704f20c2421085bd0cfe31040e481cb177a20044488f370f7e205440e86d906460c9440f87b91a52075c1ed810906e60fc470c86910975072e21085bd0cfe22bc69483db0a92028c79b87bf0db20c8c0e548af884219fc19287bf107e028c46f86091e4e1b8c6c448258876329c13c84210b7a19fc3b388d311b6206ca1b80a31002152462092411a511bc66538cf504f2365418484210b7a19fc2278c41039211042ec870d07aa34842b887830d221d9c469881f08ab23bc41a437d800a1154457837d0cf6373a1bed44b0cf61bc43ad8c6b0de21e0c4f28d6b1a2e278c185823b077a17842178391017a076c2c88d4502120c94408882510563bc437994b306f91bc663589e51ad616f437889e293cb38a46358d17086a0c2c4f189e1906e0e446e18d45132f0f0c35a48af915e0d6c4cb8c6d06360a0c48b81ef17d1265e20b8dcf1076237c3dd8d19086a265c5f481ef18d9265e1c880231a8d22be4cb8c6b13c21e0c2de8d211ad622bc4f1c1ef17cd22be20b8837085e0e4405e8dc31a8a076c3718109115e1da24f0c5bd13c2512c68b49e1882e10d41859443078635141c889df97ce07bc63546f1906e10bc1c880bd1b861bc46a24997a896265a4edc417086e510c0f7949a93b310dc0f780231741265e4ec8793062e105c2de883b11be1eec4ed8997288627761de8c3293b70f543868c11086a008c2ec824b184527663c98437062e105c2de944303de276497e8391293527661da8417062e1c344ec83c313ae2e824ecc5e10b2215c434892da8ae3113ca0d4455800a340422a8dcf06b6105c2de883b11be1eec2b88c6c917f0ef4a214571999a0c5420b843703de510c0118be9076a0ef46a384571ad911566808455199610542de857118d610dc4ec8d6b06220ef445f944288bb117c22e496b92d646fa4ecc85b0ae3115463584551996345c13c8307082a340434580050cee1e0c6908571064208ec1de87d7230a0c94a534677839209e418384350b7a1054364947512ce07bc46988db17ce20d440d833d1562255c6a2445588aa19dc94a445d88ba46124b5c45923d919de22a8d010f0619dc5fe85bd28ea237c3dd885b145630cc1de85548cef1e0c680843713b2105c2de947511be1eec4b5867719352766002845512d634043c1843726ee1cb439587210b7a51d446f81ef0f76155497e949b004b152401294a11e7e02cc4e8c091004d25ae42d845488af0cbc966445588aa1a2c68087931105115622a89971a021e0c22b8c7f19d210542de947511be1eec1de89ce88af1e0c22a80051a02115c4e88bfd061e105c3c185bd28ea237c3dd92ed11b6206ca1b80a3014e25aa4e8c30f082e1e0c2de947511be1eec97689d1077a326a4e8c30f0f0616f40f7841728ea237c3dd92ed11b6206ca1b80a312d70ef468e8549175d255e051854888af0c3c4cb84130b7a51d446d88df10361eec97683b7193650dc46b8293039230ca22acd211a021e0c22a81d30b7e019c0f780a71822255c55844558f06340434580050e1a0f541908317230a115c22a83c30b7a51d4469896b172633744e88131085a0cbc04991bc92d70c5c4b58c8f13af1764125496b903e3bf4227827912d620d24e8c3d517263374a508131085a0cbc47849cf8aaa11841878c7e92df1524346836892d73854477488386420c5c8df424b889e220c1258de50f01248e49e8de8923f049c09a802690ab0a14a0646798af24e62334c4cd0d2a19e413f86689003329c0538bbc8f1b056c34590d287c310742118aaa85fb1a0c17e93a286873af49d142fd90aa236a14ec4230b9e245211bc4b10129045634d879c80e701cc4b78b2880e70c3c1848ada801f05d48554005801e001459e807306322adc955878316a2512c06d8acf16a613ac34889d118ed01ce57b800f000a0c7c5a88b3d159e04545a9869b0ba6245420e842316122adc3f780bd06ae0a74039896b02ea35d418690a6822b003c1f0800595c62cf40028ab7014e107c2df81c7046e2d4c08a800f063a11245a8867f01b62b3c222878510761e7446988db11ba1a4440d87b905fa) (ReplayFast.packedGroup 6 0xf7c386844f00921d5431c842f106e178426a81db0b2616440bb82230f021ce43a283b30552073a1d9c223058e100c14383b30dae4c5498b80570a9a18ac32643998cf6351215ac56b0aca36fa108c025064234040bd821085573e940ce91188483090415581f30436329a155c21b17f908b65fe821b184505260ed85c480931d5433a86ff0d160ad415582b3004a19c40bd83df0016113c386822d081e0cd41cc8d210e861d142ec85710cd61a143108639106e17840ed82230fa6052402489c1033a061c06a84b50c5e3e3a37fc67102161a2c338802502f61c2437f4711878e0f246944709906e18ea37fc31b02f60ad437f92c50446076c31d46ff856603c477c46f7a55e35da362c0bb11391a8e35186b1862e0c2c68b46a399ea0c346ca41438026050a34bc0db02be0bea349c16702c60142253c4a7046a024c0e142b7861a08ec15b467781020702336c31f2765188e26887a48c2b4b1c0dc42a7a4aa12ea069c0d3054d140619a81290a01181606380c50cd909061208d2889a74c749de80f2891323b492a8ce287470e84473882f1189047e1ea811e872b107c6d6438d86124a7a1c2cd19047635b2180d183200643820a2c01f00260512120c1f3184508c623092ed087234620d4c5d3275d009600280250352315a103c31b0506245a0d4c1a9040e0a0c18d8917008d081e1038d350722011a103cd81086e011c6dc8d07061e1e4c09e89971b6106a66c084371b721e4c20b8cb90d16340418a804703521e6c1208d5d040e08c469a42419b0236e43c98047048234d4144c3cd08ad09061e183d523d906a66dc8d81008e10dc68081a91aba32e41038d35062a1e4c20b8231a4be16b445f4207862a1e4c20b83b709021ad42308bd31b622114304887f014612520eec417076e16147f441a990b6113c6dc8d8119723404683804707aa1c344b78d351c2a09e418a843703921e4c20b85851042211447789cf0f7e0a4c580402583523104012876b06b606a46ca800503ba20ec46992470cf616f42e9879d122a1a4467a80db040e0c6c24482fb089a35441c982b11b1d081e0d480251b2a00143b5835b0cf61e6c653868b062646fc103880101de40b2103c5bd0cf6077441d88db0ba624543ce86970d26234c92383a1194e33d406d905103ca434c52081d3040e1ffc1208d5107261bdc6c786ff0af6181410e86d30462449a120c67b148205ac3468d8f0c12152437a8d891a5235dc37f86e304361974246861483bb107421184211a522ef41c88ca6835300943b5879b06b600140d481dd18d610e4120831b082e16f433d880d11be1eec18b802328863c3461183b503a22772120c4390d16340420b85bd101a236c46f881b0f760904a2183b5237e2ff44ee80231846115c5b480a7205a0a84075838c84830c545fe41dd835231ac0d4802508721dac1ad8005062e105c2de867b101a510c46992471822277473b87fd18c906a601284390ed60d6c002838503520774141831b122e278a0eec5bd082e340466581ef17ce0c44a2183b5077a0f0c6b584571a8906a63b5879b06b606a4141831b122e16f433d880d0016237c3dd89d9062e10ac786890d13b506a621c876b0f360d6c3458d0103de0c5c0ee841709a6036c35385bd11a6237c828944313b6491c3dd81e5076a0e844ec90d30de60904101874d0e9606a4945866083bb0c5c8df8439082e16f4406879d2886234c348924707421bcc0ee80ef0a9107761da92fd047e4d8c22680db20a20c040f290d30d1a05ac0b183a3051234c40138eb7025e07721c2c0250ed60d6c00283851a2e0e544f18439085e010440780bd03b6049442a802701b203cc18189e0872b340433b8cca870b174c3b5835b072a188c0f783848c47174c21c85e1072216b418b84170cf62454a2183c319b917c606c8026872b1dac3cd835b0d16340444143859726105c48a437d865e1ac215bc5d30886056c37d8fcb162223a41f693e085632204740857b0baa24fc44441cb8872211a0d8c325076e523208fc16b1d15047602880f2804b0df46ca867b000a00946cb944b188233d408e8d5104760c3408f862303963654a258cf5061a04746a8823b0bb206c40968709226504b68268e3b048e04b471141b18bb21d0c3988617117a1de208fc00506fa365c0128d950cf6512c620811d039633d46a8823b056e0e1408f81b1008203ac8308bbd03aa404208fd44b19ea0f6c69483b5047619ec7db8325083a310422082b11b1e1c2c2bd811f002a459c3c18065008613cc8af42b78396512c08e82b7056621540788d5107b634a4192841d076a33d411d8c410882365433d85bd0562363c08f8783072a22f4021411f8af60c942de93c911a620ac1c5814f0f96047c0dd42b1847611040e4815b05624c221cac3db1a520c9420e83b5061a08ec620861f0c2e18843eb82b11b1e1c2c2bd89530e921f2c0dd8783023f047c6c442b1861a08ec220815b071620c441987b70ff20cfc16d8d770cba1b120e5cd95289633d4186811d1aa208ec620867b0562072c2f883950c470e1489a45f199ea354411d88cf1aee1e7c02c94111b110e561ca86850be2091c0858508872b179c31186170e5d072e67a8d510476110469492fd083a0c948968e0d126250bc0f28d8f03960e2a158cd950cf6512c67a811d1aa208ec62086a30722)))) (q (q (ReplayFast.packedGroup 6 0x18ac2d983910a920d3433d8ca50146361c13c8309084251cc3d4850f1e6d203661f8c550b6221f433d880d03fa236c5b3881b072215246f68bfa90fb24ac566483383e22eea412c1fd16cd19ce339882503ee20ca435cbdd0ace2f2a423c093004d20ce06e86d303fa2daa412cc4301ba1b4c0f88bbe8ce719cc0fb80dd0b6620940fe80330cf6203446d88dd10da21bc06a879f16ca20c696e85890e0d209636980dc8ce7115c33985cd01ba07c436980470cf620940348bc0904b037436980470af60f6c38587a1174e03543cf93ff177212342b391c9240a0e0c4af9150903b144449a468d8d361b0a08ac67d08420452339c5b301ba30ec369867b16be527446d88dd10da03543cf8c3d0ace21bc27085de8c5724ac5924487890e0c3c1838bfe890f310c1848bf288af089466f8225180607dc669848703e22e142cf8cd908ae336c2ad8cd7287e10a42e6862719c21e2c2ef8893248e0e4c668866d0dae31c222bc225180607c45c281f719a6121c66f84570f16189c6704457844a300c0fb8cd303e22e1424383dd0af6115c05e80410f5619cc0e04457844a300c24381f1170a07dc6698cdf0b3e33642e687a518e10896243868d084a0ab440e81f108ae0e444c6831f172e2e1c93b83fb11922e3c1128b910eee1bec0ad862a844b115c1c8881d03e21a34212831f24ee0fec4648b8f07b638bc1fe82ad172e2e544c885cd0b6615ec5c68edd0cf603542b392dd091a224c44a9201248e492c33883a10ec2042c11244578d1a0ab44c8881d03e21734459845716de2e545c787a58f6a035222bc8b30d1a0ab44c8881d0b9a16cc1ed86d308ae035441285610f4a20c464094731a1120c62b085b30a8a177c4ca8c728f4b26443d28d1a904b31f468a87b51a15207634682ad125a2074212831f24ee0fec4648c0d055a30541c88b591826172c60587f711ba21bc96e8c08903b1a3460982ad182a172c49688b317da303460487b58ace1512346c68d0b9a07dc0f88b89069a0e443698cf118ea33bc679855b0dae33da314c3fb0c511b5e3c894728d1b301c0fe879516b20d341c886d3181a2fb460586d7181d185634686148137026c33141bf8af606fa369c57b0da51c4607787c68ad34b1c92c4487890e300c0fa8ae8890f121c2b487110f0e2072388c569090e07d4156892c8ad3121c3da8abf0b9a03745788af50b6207c41568aa915f616a42b494730bbe2b54449898b248e1c4240ec2ad15f5121e243881d0f2a2bb240ec79503ea301a243c92b15da07dc55f43a9890e0ea23d2c5c919061e9468847ffa7ee180a3fbc7910c051f463c38d488f7f18b49de85088f4b156c19c47798dda0bb2198c5c50661092e1e7824a8e9b110c5df8b75134e2eda38bc3090e2d1d2e4498895248e492c1c989791a991cbe2ad85611ae5158e2b1855b16911c5e2e5869b0cfe22d2388c39315d515a638885630ad2342a388caf30ab62bd2384c8bb10ed1bfe01488ff07262f8a36bc5c90cd7156ca39464d9d6e1f4231cc6fb072618ae43e820e8283050493d87768b0b4fdc406424b8e1a092a2b5c3990acb1a2c87544d5851e46fca118f3a88d7174c0ad86fb274d0e762e08419014e0e749d188d311ba20d43dc8c2a88d30c9421d9392873b1a0c053903527450e662148dd886030c048708659277a3dd4284438d9e660a7a1acc6330dc604641ac4341883609e4934821b0cfa4f9a19ec41d28590aae40d88db24d10aa60ad87f7067d0a4e227870d07aa09b60b193ba82ff107437185b902fe13f42ae8cf884c310749258716846308c4611417984f219f40bc833d05260e32120d295064108c60f78ba082ff1b8c6b4417996020d04928829e809316144224025809205fc012831f063a323c65c8c7f1996333420e89150ba62ff2012c17900920c0c0128711046234d46948d47082e16f41cc94c284630094388817f02f2012418182310636340465c8ccd194e10741204231804a05e4024830309aa009438882a9083a16f43b388d311be491c3dd823119ea36546cb8ce3188105fe0bc804906060a3c3458d0102fe0c7413682611a6a33746a28d47084221ac9d14261863a0a3c680868b0606086c75a912704c211ac1e3800505561cd4891834108320e7462b8d071b7211a46dd439d92ce1b8c9d182791a1a236c68b859f103653045c942ab81e20842136d3bd1eea0b94801846b039d0986893846b21f505fe1478d010d1600943cd817b0e2247b41ef817f224e086c69a8d291a8e4c7c120c5bd298505fe8449003277a422c91d900502fe0984869839d22f105e6024878305ca0d6a00bc017002605e2111c1ef1865012602487990445073e0e7824104be09d47db4241a2de09747fd421184220904134826b1ff509067eb826d23c5088e1728048842343ec88f82751f490126077804882ef0c94580404982ee00940248211055219ec111831b2006090438890fb0e8e03c41554223804a0aa4108867b0c7205dc0bd80490aca00940bd8321085e20dc0ed846304464ae407894da8acb1cc43a1832113660f7a26ac2110cf60aa20bbc0250e2201240bb8211055219ec8f183b38cba0352154cc5703e63602108cd9503e631aa0e7d1e31fae09848a24177842200940bd83df089e1c340bb8639085e20dc2f081db0b22088c456878082ef03a4108802502f6) (q (ReplayFast.packedGroup 6 0x16a40a08adb12ea2c820a0c53f0b52122c0fb854305121b4c31e8ca31afa353c0a08d868c7b14fc24585430da60a242a480a3026207dc31e85cd0f361a2c37f874b11111bfe6bf8d910d061b5c40e908a8c7b325431c8ca48a87152405183db026216a421681f70b9a07246558d851b1a0a2436993a31aaa364c46988dd087a056c2ad84fd0fe621e4437896f11da07ac322854325ba09ec31e8e1e8a7f07dc0f8848b0c76137e4598bb900ce17343d28bbe89170cec21283d90a7e122c1ec85a9084a17340e4833b02620d5c05194390512089431480d50882158426f80850c2618e4661896f1b65137e05184df1b8e1f0466244df8146137c13c87c111da36f226fc827197a4b7426f8e388917109419d83d9091614fe659812c891707c419d9439116608942458bdd16f604545ef448b867650e41128629116607c42e6855b0dfe22fc29f848b0f5b51cc5ea448b89161eb229fc0cb06060ceca1c8225088207c45c0869b0a7e2de245fc8b3117e2e0a37fc53503e225c44c189551766234c92386fe930707c42e68639117d25c65c18b730c73056c31c4963819e2efa4b0c7991371255e29384fa92ab033c47f493591262254923924b274630b462a839318b523e6067888793063162435c0910c1a4b1a413c96119791aae651855b19491a96630855b18cd051e1ed81610af61c2c64386ab0d4a051c4aa928b0e9d18be0a7862e900b35fc2ad8d7c8c5f2204317885280f701ec93047b1a15646c429d91c48c6f18dc5698ebd15851e2e565855b1599194e2bb92b68c6f2b249d18abc8c5f194c2a945f3801a0dc2299cfc70f6218dc31785328ac70f642f942b7a7d6359a0ffc31b050610ac402412d8c52115c435888703e20ab40ff812d15762ae43c5869b1cee239492580cf154e263415b8aac825b21ac15681ff0b9216a4308812d0ab6158c59c89af168d04b643581ff0b660ab430888870b9223e42ef82ad0c22224c44a9247249604b473b839312b2263458d412d855a16a41ec853516aa203418f898d0bc202f40ba8b1d0b224f1c0ad812d061a209a47cc5b30c2217245a08b3f282639da45ec21503b5221e0ff8ad1055a2b4c4438e7711ca23ac925886f117a2a943018ac8917b0ab444385c90b522b2c2d988898ab6177a435c1ff0b9214d401885a90b6621ac0fb8b2101562c8c27e81f70b522c8c216871116521b5c2ef8adb112a02f443981db0212146424688d490d707fc2d980310b5217245628ac91596156c56885858f2a16120ffc96303fe07d407b8c3a8bd717ac2f3871e901b17245a085630dae2b9a38bcc61019e2fe2388c79512e107ee0fd81f503e22ad20fdcacd03f62d9a314c0d7037e115c40685cd088207d40f88629063e1c441c8927717c6112c5f2869b061a14fc5e84711969a2cec33d8791055a01a45a74629901a07c40fa84410392109438b83d7111218a46648be3026215246db80a312dd18a640681f503e21c5c444862916fa16cc156886a8c530f5c21286290a920f5c388471788822b845a68b3b0f221c5c1568b4e91131e0c924844b0b3121ae08a8be4901b319c62a880d10d62fec18f839124ee2d9c225893518d121ae45e8b670ad3029c3e040d7837e115c44480d707ae10944ab81f1115e22e42b4866d063e11b41fd83fd0af638bc464895f1dba263c47f8bdd0476035443588f8931f035c4af857b115e07c436a85cd0b6226bc5ef8bb30cf608ec186912f225a44c4288850f20b644e4971836d050115a606b83d7115e255c0f888b90daa11042e681c9084a263c5c093a3084209e446988dd106a21bc191856913222f724c7c0d707ae22bc4ab81f111721b542e688b3131e2e0c5bd802911d626564378991a5ba03524c7c0d7115e07c436a84410b9a1c5c45fc8bf01a925be13c88ec92af035c1eb842512ae19b418f846d07f60ff42bd8e2f11923b744af896f18c230d411d80d5091a159c8a8496f81ae0f5c4ab9407084a0c7c236844b115e1e0c4b786030cf6236c3db830d12f30ecc365496f96da2dac2e589ae92af035c1eb88af084a22e444288c5127e249421d84430ffa30da49fcbff180224d6211892d8b962452492c1c7110a16c413c80a7083e1f044c188dd0f72249447648ef90360e52476d3a308421a0c15248c596ae2db44d28b6a911306fc22b888901ba23143c19249089622ea462c1f1084a22e44628bd517ae338c472924b019e2de4336831f175649dc1fd830d047623242bd895f22621b345e748c587ae22ba45fcbeb0f6a2f7a45ec9570f8122ee3c3898e8dab1e4436a48b5a81a02fa457d30b0262152405980b905a202fc04881b888cf1e44233489d975a2dcc47f87b5175122260df845701ba0f5c2128c591172316c014878b11ca492c0678bf70cda0c7c1c88c2d08da2d8c11d83fb07fa496c186857b12be2324717913118a63b7477645698af204e42b442a788860a9c14b48838cba1ece3d980ce90fb024c4e8484d95a207ec5b547c184f20c243e080ce901b03dc56642a591a6236c41a881b06463814152477992562cea2fec423014e1a0c9d188db103651b22d7c279060a31421a6c5b50b5e2d920dfc34d0f2217f43c18161037d19ce3ca884c837f03741ed849b00861de40df434d8ce60d346c881f718cd0d363398457101a0d34419c1f710650d362e681f71afe) (ReplayFast.packedGroup 6 0x172411f8213003a2fbc2098bf70b622ffc2a0883b0ab6237c5fc87bb07022fc418b85f2847f07dc00e8213047e0bf41f482fd0b62105434183c30622086c1f5d44307d6259a24bc5ef27450fa69d1868311b62374436886f01aa0d4c0298c1e86a716c441842fd8426007411f81f705fa014e099870326ae014c47a42fd983a314c17e88d910521b8c20a831104360f0c1a983e90d6908fe0fb8213047e007424b8c5518420e049d1854b1862237c1db87bb0aaa319a24bc5c9092e11f4a394497803a3074109823f02664d5c1c080a3185a0edc62c88f9062a18da11fc1f7003a08fc45082fd11b621b49a18c5518ba138400e823f05fa2374437899118b908fe11f8497082a00742fe855b0d4a307c18a82fd25b6237c34887bb0be6162c61745fd9a96125a2f9c433298d125e2e4801d183a14fc629438187aa1bc217ed3a30702227c60e423f83ee084c2f9813326ae1e6c34580b9016623e44699247014607dc2fe8c5918de319c17e84970eee304c379823f186917f618a867d01de46fa2f9c1f729a217f42f989908bfb314c62e8c610beb11f436b45f39142105444a924b09bd16361dc93d88ad33034319845689bf007406787650e2e1b8c61242138426036c2b484df00ce07c401985fd180d15a626f8b750426036c5c48279176e00744cd8b988a03058c28042a7984a309c0148456853717643678570842715a40e484df003a019c33181f108322efc1098b89088209e4019874d178217644b1897311a61a4441a83250ae22e9a109c58d0d56019c26f856903e22efc019867f0b1a156414d8bc101aa158415389630d161e6c2ea894311a61a9c8289247042607941d0892f21a61bcc0d3874912ca19e22c6c4df0ad207c45df80670b9a17ca2b4c4df16be310c5f9858d180e15a4019458d8b1a17d4355c0d50ac21aaa2fac4df16be2fcc00e8c191886163401980a70cfe106c06a80330d161e6c3d4902d098a03b4802458d89be2d7c6218bf3006619fc053884111ba033a2c5c44f0e1a4d1a2c2cc1b0ac2308226fc1f7097600cc033831503fa07dc00e866309be008c369884489bf0fac4cc44878b6216121a6c72311310a6e00e8663053607c41a6848700cd0a6e14d834d1772172c033890f00661b3437e8bbe853700743318067069a243c2c581c90b9a07c45dc8bbf09be2e2422080330d9a09e418485df112a0a6c06a44df869a162c0f88bc11772173400e866309be215a2c5c067003a198c1a6848689bf156c35544878db600ca1d8c48707610d360fb84df0d9a00cc0fb84df069a019c20a81fd003a198c2c684bb0cfe1bfc5ac88c504f210d42fa85df0b12162c2e482a701aa1f943838583247e219a37fc1f70dfe177c2e486ab099d1bfe0fe81f7112a1b4e92589b6853719fc43988690535163636987e1003a019c33180330db617340f886ff177d0a6e383848d0b1a0a6c28b46ff8ab21bf62ef88990f6e19fc18989788db72d7c26f84bb014e48f433f87ed10361252369c01d0fc215642fa85df0b9215ec15346aba8ee0a9a2fac1f703fa225492585f48cc7198c60c81f117310a9e41982a6847f0f5411f844d04da009a331c1f703fa2d6a31ec279038e0e720e5c413076e072a294c55b0a51150e19288028a7f156c42b401d8b6614fc06e892b010a007455e8acd159218ec2e485a90f1651ca29fc01d0a7e16a42a480b90166150c04286d301aa18f43318c5318b2315434ac5c90f69198e05193a30d06210446e463da5f6150231bc67d1095150e098842d0ab20f6c43594a08a832fcc5fb858517fd14fe00e8085067614fc31485430b9215022f9c6d70065150e2ad88b309bd14fe06a853f010a019c00e84bb1166137c2b394770a860a9a2c1cc2903fa2d722a1c5c90a8915060338545097514fe00e80850976007404288b309be133c3d2806689bf2d940fe8c3c899f172c0f081fd16d912ee5b581fd18850a9e4128c3e841f036c07940df81be0e4a042c33b010a158c09640a5925618da04dc5f31e5d021600e833b2872089431485350b92026c2d48289055a021406a8935041d026e19d94390c5208941eb8425003a0ab4459809b065e032c18180a504f2133c2e480cf0f82234c46c88db248e21d440d94bd11ae2db4631821903aa156c27e858306e1029600e8b57127e2fda04dc8b3055a0ceca1c86290b9208941eb8425003a02142108279014a268c5b58c6f18c230d40e3844307260a9c27e892511ca23a4475869f0d3a218492587a71046527419685af0d02026a052c2790842172406787c111a6236c46e9247103e206ca5e88d716da26ac61b8c63043a071c1ca80a5087612ec27e88350d321a54430832d0cc502162e48bff18022fe42ad8084899f10844438c5911b61a0c81587dc8917180c33d924c82831084927401d8b9a07c40fa81f70282007456d8aaf0b520374590937b0dae2ca200ec14103ee173424585a9003a328c6be93a30da623746c384cd81aa21bc107c5610bbd00760a081f70b9a007406a85670f6a360c07ec5cd28e500762458549014616a40a081f7067626f465082890da6325465286ab1952056c27e85cd039219ec2ef88411196224c44a88dd099e13343f9887910d220ec974833f041e150471c84e507c61b6c00e86fd00d603f2245c1f703e2137c0a0c2ad03ee07d42e6848b0a7e))) (q (ReplayFast.packedGroup 6 0x46e03580990b3e0074067857d04fa0f7410d811b172a112418e83e907ea23342b08be3123a04da08dc279060a259c5ea40cf974609f45cd4037819e01ac22580370131033e067811b013201ac2cf8b6b038e31bc17e8c13088609e41ce8c5885fb046c03583e907ea31bc04c82fd0afa0f7418e84490b3e313c2b08c67009e04de09b80e71cfd04de0e181c1026e04a44df8f6085fb172ca398c58854f14cc06a427d8626220a11fc3090681033e0358099019e07a6225803787ba1e642be8036819f0074612806b0132033c46992470b3e2d6c2da8c27054e172c19c806b063a112400e80990b3e0f7423683f503d2305c027858483d30c7421f82fd052d026604c81e917f2173400e8c8b00d6330c20e823f196a10a41ee86271966331448a8c7a847f02640f48bf903e22dea0f4c099047e17340f4827d003a01ac3138c93192210a41ee85cd19660174034845683d308fc0f8806b071e22e404c823f068a17340f48856871f01ac04c823f068a0f742e681f117022e0c31988d3248e52f463b838f16dd08061008cb2880f0fd49444345803a07c45b8423f81322ffc11f806b17ee10a400e8bef07ba189c6598c0117da172c4d0423f813201ac00e8bef16ae046420d81c70c6614a44698bfb248e013c45c8bf118020c9421f85cb297a20d414b823f17d90b46264885684db42249de81c2821f1b8c341821b0d1d03e613c89988133026407c806b08520f7465986270ab20074366810f1a7a371c6308da51b66343c2108445039215849d182791b82237c41f83250c2605ac4c0410f80d603e4313801d013210a41ee8cb30d9a151c34585b3021e106406a826d05a20d1433e811508520f7465983990ffa339410d83b921f50d162b081151a150b460e484191b6a344433e80cf04f20c2422088df107e1ecc0bc8967068a130c8f487bd239909b62a38c5318c62454606410f803a017469f87cd08ad03e6168826d021e03e420c806b07ba22e42d981f117be2f7408a867d171e1e741c7c31d19661a44100c3f5040109b608780f9083201ac13681c705a2318438b88d3248e22e40278c63185e00a4192843f181a20d414b823f863a08fa17ec69104010b46366809884db02645b2856716c1043e087809903e207a45ec8561178907a62b3855b178d043e04c86cd08fa317207cc099003a0bf460f8567183502660358099117202642bd806b07ba043c345840d03a600741cc87fd12be03e410d911921ee19f41dc88fe81f31a2c02e80f923b9043e168806b0132013c0f4806b0132013c08741e98b66123c2e5838f185a2d8c2038c52809f15ec1ee811f02d61c4c3ea804f088e07a4049826d1caa4aea087c5cd03e215145ee810f11fd123e5b68c63186e101e08c840685a3007416885cd03e22e8c36b8b9c85a3309460e8c270b961b5a11fc69104ee080606d928881fb086c189856a813303f42e69473013103f607e82d1013201ac31381d30b62114c0bd94d1081a4e8c36b88d318de319c4d18c611826491c27e820108861dc414b84970ff61bd437c869d09221b9207ec01d013203f411f440d88520fa61ee8cb285a3007404c82d101fa0e3c2e48b6728a631721c7c38f0dae2daa1c7d4530dae3182168c23f0b9a07c436b8ba2847f30842e486d71849084e47f863917d5026604c8213003a01ac11f85b308520b446d9862707ba36d465981151a090b462e68856847f16cc69b84290c4e0f7469c8cb3022a115a109c01d183a314c62a85c910ad026603583dd04260b441c78447047e16cc0f88bcf0b9a18cc46d881b11b221d446992470dc610640e4854501aa2fac4ae8be3088a0a5c3b884fd0dea1be443185170cce123c38a88b109a2086c350809908190e3e0f885cd113a043c2a28bdc821f043c31941678e1a4af428d83ab02ce22b217ec5cd03e22e7c5d187b517350b46109801d03e22e7211fc70d0f324af4a05851b1ee6059c1f988ad0755084e2d9801d0426106406a84df11b221d411f85870b922d9c62e880b127108fe11f854518ce318413dc1190a5108fe5b587b516c9084e6108c1f184a1a5460d406b847e01ac5f985cd003a3214109827b00a6328c13ec633132a237213dc06b047e32a4035823f194a2fcc2e68ca10b62007464293c9099a2372110c5c90b9a30fa03bc56128e501ae109807700a608fc03586830236362c9d1813391b62374436886f06a6035208dc31307661eca03bc68b042601ac11f801d00ee04cc1c0935701464c7408d857d01460884341827b1a56354c9d1843d02b60c941dc821b11a6236c87d912722324164415886d0e860e3c272823d223d09ee2e485f4844330644708c428237349c4708d9080ef08fc03b8c3f1b0e36442e687a480ef08fc03585c900ee17d46c540778b9219ac035c01d047e084c035857b023635341ea87d5023e219403b895f01260b44110411b80a6348c6be88a5021f1b8c46c88290832086c2c6406b847e084c61d85cd003a348c0358d4d070235f4402885680d708fc109801d1a4630ec035813326ae028c4708d8280d735fc0ad8d23064a10f42d984190b9a07245198d7d114a14a427e88d311ba046c08788610fe621e441a81eb0c8a09ec13e806b0c4508fe0fb82fd047e00745f7841317ee2ffc33d883b11b62374436886f17ee084c06a835300a62fe217ec23f17f6) (q (ReplayFast.packedGroup 6 0x1ffa014c03303fa00a462183031876122c32e8c38805307f401b8c3b0052512c0f08c43006630e40ea8c3d0443128c96e41d583fa00dc61c8029188630eca2581e1188a00cc2da860311a62374923886f0bbe158461f891d185210fc14b4029806607f461d8c430cf6180c46d88dd10da21bc0148c3d06a630e2014c57d03fa00dc6038c43187600cc30188d3248e00a462285d911ba21bc33d8423019e16d40e3879f056230642ef88410442075448e87cb09fe30a428a8169080a10ec192905f0c7e4192158c5d9019e30e42b08c3f0f961c2c05f86790176024c9b341fd83fa00ca154c42b119107461e681d08427104c1858a5883ff0c941dc82a880d31e7c02c4033806e00cc18f842703fe00dc019833900d223fc213831f08f60f746598b6b08da0fec1098ba3064a0ff45ca8beb077208eca468be30af6257c8a08bcb095244fc26284c31f5a450c07688fb1079084e0aa88c904262f72034c033006e109c18f806903ff010405e81db0f5604ce079812500d5035e18f929107fa245a035c0cf0be101a606b8069067600dc0198339063e11ec03581ff0b9a04cc4d08bb2826701a419d803700660c7c23d806b03fe17341ee8133083a19ec9e4891511a6236c3db81bf17ca257c18683b91bd107fe5b6897b125901ae01b8033063e109c1ee846d086211ec2d8806902660ce45c38b972792172c46988dd248e21bc3bb87710bbe033c5c886f30ab217543b6806b1226211c12d40d7806e00cc19c8bab006e00cc034831f08f607fc5b18bd719c6239c41780d685371a6c19281c90fd211ac16c8adc83ff04cc5c64069853604cc22b803700660c7c23d806916b619ec2e681fe80d300dc019831f07ba109c23683fb119204cc0aa847b0536115c33d85c900d219ec2e485b117be0c342ad85df11321edc365865d17990a6e01b803306722eac0998b63006600dc213831f07ba11ec23683fb17ae2e740aa88c90c722f3a0ffc069174904ce01b87db0065035e1928441077208eca4582e2806700dc0198041101e02f41c8842f03b604f4084812501ae04cc14d82b11b1614a46c8845b03fd0ac601b8041101e02f41c8813d085e076c0928133056200dc067802701b203cc18180d50cf61c9c9e442b18b9a35f44ce8d70853700dc0198041101e02f41c8813d085e076c09280d70266042461e82d10ace30e2099c0371a4630646958d250b9a19ec067802701b203cc18180d5069a4b7206bc033006e02f421781db021204f41c8804103ee035c0998c610c661b8c29488d918ce20a440881ff823e23fa099c037017a0e44103813d085e076c084804103ee035c09981ff086a0ac20ffcc0d0c661b8c29488d9181e20a408f8811180904ce6058c530a520c3ca4c8c55023e30b206bc1f7183a307c612867b02662732019c29b16be13245c4844101ae17340198bbf03fe16c401b93c911a62374415886f0bbe156406785d9099a2eec385876d01aa4b745dc87cb120a244c0a780bf080a2e9c0498ef5064a0ed425041bf8fe611040e48325067e20d416782db0d8d035e01b829b17322efc0ff944b037e035c2ec84cd16be00cc33d83db006e10ac2e685b10bbe2254434887324964ba436c80d50f3e2ee427e848f091a132c28c833128010a6e0fb84bb09922d641878435006607fc26784df082616c414d44c9899207fa26fc1f716ce16c45ad87a10b060c5c1de843309a3105ca22429b8536160c33d83b72885133e0fb84bb0066172426841ff899e00cc5df81ff178207845af84df177613844098b8889c32d7c22289c501aa4b745dc891d25aa0a5a0ffc4cf00662efc5af81e109be2eec01b80cf173206fc0ff930b017e009c048857b07b6070226fcbc10b62137c5c4802911d621bc27044df8b622f0426f8663138a138626685de89bf00dc18d8121174e18e43cf8bb8899f00cc0fb84bb16da133c21c82b18046211492589cc852f036c01b831b052e1a4415882fa899f00dc06781f7097600cc5ad842b099e2d9c0df930b06360a0c0ff8027017e0c5c04884b101aa12a4086806d1d99133e0fb84cf09a3121c2b08b60899b15845da44c9a89600da03bc5c900ed122e3c8848a81bf1bec06f41158f0a045224bc2af10990aa621e82a889230374315448f8b6e1c1a1acc41b06b112162e787c888fb16e462544658e224b42206c4130be50f4606e8778873b10ec2d742b58ada0ad21c7c391051107fe05d81fe868b25dc0024341885232ca06bc53501ad0ce6213866c835317340d442fd8636121213ec31b08c908962d9800483d3115c66e412d867604b20aac33b0c5104de19d8224823705ec0aa40e182f624aa067c0b510a902c638783d0815f164449040998f0a2cba001c0b1000602ba035cb8f0ace2e2a01bc0d500d602640f4803700d602642cf80e1003a046c0f885cd16e22de45c18b810cf610743ce89150d222dbc06d80ce823700dc03580990b3e03845ab8bf718022ffc301893f0b96234c46e8bed248e21bc06d85df019e15843488bfb0ee6013c21f8bf081c316d42d88b78819f112418e92a107d1033632e8b76806f00dc0f880d50132007406785232112038406640cf803a01ac04c859f019e086c01b85cd07ba15f413e811b05fa15845f1891d11fe0ee4274833908920c741f483f5026d0ce65ca80b70476435a17ec59f0f59) (ReplayFast.packedGroup 6 0x50ec341848d01c603bc07681c5208646540dc82d32696455201dc9c9005200ec09e857d0d160c8410f879500e700dc031868304361d74875830519ed00ee3ca8673039227242d880290f0600dc018872f09fa38a42ec943b091a00ec03180bd085e203c0ed849d02121464438893d091a13f42d885c90f2205fc4318cf70c26137411d900e8077272401884fd0e5e16c4246803a80c71e44654403b8dc6178a014c783252a00a201bc7911a5500c63c88d8a80531e0c4e3849a803b00a406e80e1003a0f445a6867b006200dc22581fb055a1e64583948307321a2c41c8ae0803b00dc0188063029a018c014801d03e2038455982af0cf600c418e80370f324aac34589b10075018e00e81f1006200dc225802901ba0384096806316062c2c555867b08521e649eb948302ea1e3457e4063806200dc225801d01c200a4031842900e62bc420e879927ae520c9488b1315be0c0c13c946680e700c4014801d006e018c214844b01ba03843cc93d729064a440ba868b060601cc33d90d301d207948284073818a2be2031c1f101c20abc5548ab30cf64f2420e88d311b61e643db81bf014900de018801d0b9a00a406e80e1006e0f440fd8b4f169a19ec031831d06820f6418c8b0701fa2b82031c12d15ea26845834037806203840148085085200dc18e89c70682536439683d906321a2c0398b0d15fa01740314073876a0074070802900e62d044518b1280e700c41cc83b5003a0384014807316aa2b9c33d80fc80e71a2c0708077114619ec3ae8ad8806f021401480e1044a00742e6812d006e2c0c5868b0b08ae111467189a711d62b5c43788370bbe156c5824037805203841128031003a00dc5788b41167e107408a829b15be26345894037810a00c40708029006e01cc5aa8afb15ce20344c487c080e700742e681c901c200a4222841d00e6031c48a8b1b15ca150c4ac40c795aa0d0c57540738052038400e841d006210a42e694d9060601cc48a80c581f22b92039c0e115aa2be436b88e1014653a40bc4037810a00c400e80e10052263441b80bd006e0d5c08480730a522d22039c0e1044a17340398e7711d605e49fa4085803a07c401480e1044a00c42e682af15762acc06280c71556048c04240c7863a19ec9e4841d11a61e74923869107262ab406d840729b103160968aa907c22452052cd21155901de070894711462c6a039cb1b0c722d1a01bcafb15d618e45794031806e007401480e103ee18ec590849100e6114403b81cd00520a0c05e842f04fa00c40ed835f15fd01ce01480e1003a07dc5908b290b62124431d8037039204b45768aff088200c40398adb083209e433f85d9107625cc13088d30d2222dc2b881bf161d00de00e80e1005207dc31d8b2109222cac01b80a500ef2b6c03b88d4814b00a4248801d01c220dc4dd8b0f0c722c8a01bc02901c200740fb8b2b0c7600a4070812d15fe2bb400e8445164216c4248890b0b9a072420e803115b6311c13c868311a61e743f99247106a1a7c34e83a106520c9c01b81eb0a7651ca01bc279018a031c16b813f12cd00c601480bd085e20dc0ed8b23021214a200ec0e100520294181801d063e0c7401b8ac9157e03e455e401d814a0c0c070802900620c6c00e8ac9158a2b4455e8ac10b62104c33f821b07860faa018c02901ba03840ec8031014a20dc1904031805200c2052c02901ba03840528345044207542148acd0f16172413d92c30bbe224c923858f15860e4c3cc8ad284f700a407080dd159a17243c58acb10ae00da0bcc41d01c205e42ad8b47122a2bca0eac02901c2029406e8ac9159a1e2c55285c903aa2b42110c02901c2029406e81d995922b34562878b0b92121c568417981c214fc59c40a582f2076411088370852271c3cc802901c20374052422182f20764a31802903b2038455280dd159a2b445648ad3084619ec41d88d311b6491c40d8393158626343f78abd158207f6053849483b300a406e80e115922b3431d8837157a01dc06a417980520374070803715922b345688abf0b9205e49e488db1036076420e8915154a0cdc56941d9883624545698799276a0e5455e41798052038455f8ad1159200dc31d8ac5106e10d420983b1157a19fc3458efd02f21b22052cacd29b2029201bc12d158100ce0de81c10122022a014c03303e200dc014831f08f603540fe81d90b12172c2a38c6f0966316a0ecc03700520c7c213847b07d207f41ee846d07fa12a4a0583390066088413d8297119e07646098c5918c230d42b3848d08f107660ec88d311ba491c43794bd25ba30320ecc5b50ad21fdc0ec856718a508866378c630442316a14bc423006e0f742da827b038604240f0889525ba3184606891518a509ee01b842707ba11b421883fb0b6a15642bd87370bbe224c44a9247249607843b9856902121a6c1b98c6718c209ec61241fd806e00a4213831f07ba11b41fe84a9019e0fec23d83e928160ce42be82a9052e070412d816929a200a41ee8037063e109c19c940b07d211b41fe80cf09520fec15481fd052f15f404888cf011614bc37584a708e507f62be8029006e0c7c06783dd006616d40e081c304b6042406c816901e6028c21181e103ae22543f885df11be1584a4e8c670cf631520f0d24b0fd6108ca4e81d70cea028c9e34029805207c401941d58b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x162e00e86b08b1300743514385803a0e12012c01d0049161e00e89dc800b00740024585803a2002032c01d00c9160e00e94508b03007493f456d803a35d22b5c01d25f90b9e00e82e68ad300748e04567803a517a2b0c01d1a01156e00e8e5e8aab007477f454b803a28aa2a3c01d0f85151600e8d648a8700745674541803a2b8a29fc01d18fd14a600e8c108a47007457b451d803a2a6228dc01d1521146600e8dbe8a2f007467444f7803a2eba274c01d1a39139600e8d5c89c300746ab44df803a354226ec01d1ad9136600e8db0899f007462f44cd803a2d12264c01d1ac112ee00e8d888967007468644ab803a3712253c01d198d128e00e8c64894300745f0449b803a363a24bc01d1b91125600e8dca892300745b4448b803a315a243c01d186511e600e8c2288e700746204469803a31aa233c01d164d115e00e8d80882700746bb4407803a3652202c01d191d0fbe00e8d3487d7007458443e9803a34ea1f0c01d1a810f4600e8d28879b00746a343b1803a2d2a1ccc01d16310d7e00e8b5286a700745a8434d803a2ada1a2c01d19350cc600e8bfc8653007465c4327803a329a18cc01d19950b9600e8cc085c700745bf42db803a2ef216bc01d17d10b4e00e8bc885a300745e942cf803a2e82158c01d17b50abe00e8d06855300745c9429b803a344a14bc01d1a2d09ee00e8cf484c300746dc4253803a370a118c01d1ad508b600e8d96844b00746364223803a373a110c01d1b7507ee00e8d1883ef007466641f5803a36aa0f8c01d19fd076600e8d4483ab43dc84790f483970a0ca129270837f1c6472641b18a324aa428b417f8eae1d640174179847644d20a6c3f1278904fe00e8023177a04fc00e8cf51b1e31046948d95029a35440bc87831b02106c301867b11a6236c3db81be82f300746c0801d1a5200940a68d950bb219ec0aa801d038a363c6208d5102b6176467a80250d4624f411d9095226a005c0d5942102163b7a0aac01d1aa233d497e86a31245053600e8d950bb2106c71485710d221a8c96d8d80827f00740118c4119ea363c2e88bbd1a52106c6cb813f122a360209fc01d0046365209ec2db0fad01fe2e081c700fd008e00e8231003a055409f813d004a05342288023289605e2011c01d14561e4c5f08b69175e0edc192817f00ce0a0c06388430045031e0ad80c682ff056c19283b70f260c5433e81dd0aaa09dc42180c78fe620ac0634179803a28ac0bc83b7044505e600e848109ed053600e8155145604f40a68baf17260edc1878178829b07bc00e85c114563044619830f076e05320aac01d0462007409f813d10b637d40aa8b93061e0f0c0bcc01d0f26105c2308845249627345e9415583de170400e885b18220c3c6fa83c3029b1e4c20b94430cf6011a09fc01d0462007409e835b004a055409f814c82ab0f540aa4167803a31946368e771821055600e879b02aa12ac5f44155803a1e6c0f784ab18d9053600e8be117d22da40d88bae827f00740f78c6518da30cc18b81ca827b00744ef4137860e4a7a097c01d17cd04b632e92e2823703b49c1407f823213f431988d311ba218c3dc807f2471043e00e8d291b1211f46a840fd803a323c35a8cc081f30074653821b1a5103de00e822c81d350549e340e1803a34a46a8841d064a1a3a06ec01d2306418c8be87c323010186097812500c1029600e841d1936330466686e30b720292063c33f018b4e141c540a59d7a1d92042c1c9083a0c941f7833e80e70074039407f8b721b8c26d84dd0b02194203bc5b90dc621cc925878f0a3a136432840738436326a031c01d05c900ee99c8cb6805310bc4e9401d8052007201bc9c30772176a014c0370f0601dc23a803700c600ec014807280ef00dc031803b07b20212039c31d02aa0212031c33b00c600dc3c180dd28160f742bd831f063a09b44af80370f06018c06e940b0af60f742ee80f104a5018e01d80290b3100ee01b88b9005200ec03180f70f222d3201dc037117200a4313803a80c71e446db403b807607c44cf403b8f222f8a01bc0290f060d6c2ff84e7007605540528797006d00ee3ca833b0ce6018c01485ff00760d6c3c182ff07e2139c039857b05fe0ff438585e1017a203c45a87d280e7272434583211bb201ca014c7910f0600a403f8077063a502c24b40a58f2a34aa042c7910fa101fe03f80290f22125a03fc79100fe00a436a81f1110901fe3c180770896492403f81c703e2304c612841b0f06112c9248c2528160f74181831f08e22ffc1f9808502ce30d2042c21b04f210ec19283b916021d6c626407f8f0601dc0148b9516d6112c9248ba328160f74181831f08e22e041f9841104f2519c0b388fe80ef00a403b81f10ce501de3ca896c80c707dc0f8896c806301fc0794029806200a408d8610805300c401d8429005204b43c1844b2522520c2388303076a1e4403b894700c6170c20e81c9265604240fa878315ca2be49eb8279043611a458d40778b6604b43c8894700c601dc0fa8b3e80ef107407b8ae515f22d1c13c868304361b8c1c6406395a203dc62c403b939203dc38840318f0600c424d842924fa167c7b980d707ba22ec1fd85b308ce4b343c887870c26352466783250772106408740318c4e00a401d85490b520e3c1c88131026e0f6c9ff87950d1627243c1803100c6) (ReplayFast.packedGroup 6 0x1fc3ce84bb0d2215f412d807b0381015e2158047006a00cc00d804500ae0a0ca2584a90f360d6c12c80d50a4e01a425c4057808e016c01a801b008a162402b80dd01c603cc3498059038203d407f85ed0e76142207ace3b021a01a630c82b880b310ac959837d00b1015e00d8589008e00d402b8e3b048e01a4324810d01a9015e00d85890856011c02d8035008a03d407180f30a1203fc9a686190cc20d8c447865b03ce0b0432387350a620d6c02b40ff808e011401a80e30036016c28492b304521984447865b0c8e015c3c181c506b5015e284865904b21e6c2ec805681c710ac06780d909ea038c48f81250372070c013860d01fe0dcc959873b021903d620981f1072e1382023c02507220c6c00d80470f060d6c71485d9038a01a432d893d017e1e4c074c27b09be115c25d8413047619ec246865d22a6042c8aa4047804a0e44181801b017e0374023865d191a19ec36588b7249651d430182da81bb0b4c9f682c880af13ec265804701aa02fc646867b0d9622dc434924b091e51d425d4041858e1cec6ea4035819e21f407a809300820244019801b008a015c149833502c614043cd835b093a03c401a802308e60b6c24d83d108ae12ec0d4807e806b00d41bd817b0856085c1b981d1037a162439d8725215646648db83af238a4cb471d91a480af03c402b40bf88d204bc0f78406811719ec09640578126010404880330036011406780572742238c9a6808b027e162410b860d085638bc1b986610e761cd40e2835b2362469470091988117022414180db1dca0bec1f886ad25920b0202bc041019e21f404880330036011402b82832896036c772879b06b60fec1f880bf011606b43a9875111a2093432582fa811749b408380230ad60424045810e817f0a0c2cd85a10a0e02fc076891a817f036c34b815f12ad015e0498041012200cc00d8045019e04fc2c488cf0856085c306837300ae06f4392802b09be121c0f784f680af010400d8033027e01a432d80450122033c10b88cf035a162c2ae4033808a033c2ea805710fa4c2c012803280af01147458045019e05a40b580bf02ca024c02b8025026a3bd202bc0cf008a05a405f8093017605940b5811d0af63bd402b805502920b0a00dc01b0baa0c7c213804508da0ff419c80cf0af603740de81c10122085c01940dd82d202fc0b28093017651e477a401b863e109c022846d0896016c659801b092211a429484a3044a0a74245401b863e109c022846d0896016c65983390352006c11884e509ba13dc4d485168037109c18f804508da0ff4254844b07f6016c23a8cb30672033c0a58129003607ec37d829a8037033c0228339063e109c659847500b611b41fd844b07fa12a40a581290f06006c71d88cf048e192406a823b021a1d7c186837f0265006e11d8427063e011423683fd0952112c23a8cb3019e037428482ef10121d049a681c3038225149e3801b123e40cc04180d5098a12dc7d840dd863e109c022846d07fa0fec23a80cf10fa037439a934d1eca251206ec0cf10fa024c0228339063e109c659847500b611b41fd844b07fa12a40a5812901ba03b407440dd84761e0c0bd812711e2066406e9143227e450482e830d0479066611d837f02660c34494905b226606648974133892e11ac11141298f0604a4099414ba8b217ac39485090c5a02440498235123e2302094c0d5025238ec46782470c921d7c086826f04e23ff2099c2a9052e0abc0fd83550c0504a611d914b22760ee41378271061a3eec8b881d90122085c39a837282370f6c09f406184f608ec26f4045808a0ed408d83db07ba0f5402d813f0046512c23984df09360f44116835b1145016e4078041017a10bc09981da80a312442348603091501162ea80cf02f601840b481ab034e06bc05f816500a2046c079811d01b613e402292b304560a9c3a1866100da0f7402186710b120d6c8df9199234a471483491b10c1614440004045835605940b48051034e05ac4a982c300b619c43108679253624dc02284270e1616d2092c42b0d8a089c8bb836080c3018408dc3db0049018608d85d5019e15ec0dd8125096213b427a811d0692022c48f80610a0a171431a8907006a1e0c031835a824b046c2bd81bb024a17542a794090a0a4b3c09481490586038c4be41498ce2042c15341298baa153c2828553073e04a4028820f261d04a62a9839f0baa153c2c985e10b4a168c2d09409037603642f4850d08564974179942e80b7014401382c321f2016a092c11b0baa0034094801f024a0af415d80f309de1e8c48381b50af20522094c11b0baa04742bd81bb1f465334a0480550296164c2f0411d896213d408e41258236033c092802700aa06ca092c3490906175428282c5025206d409285c5299a0fe627685aa858b046c0d9c57b0375046e067809110fa4d749858025058900ce0678093017e010401985c5019e21f42828093017e0b140d994cd09da241c1fc840b0236120a162c0ed0a0a024c0489417129e0fcc08d82c4806715e401945c78b8e1db21acc3b906b1172e1f98eac8abb162425d841309361574494458b82f6162c06e858703de0aa46ee84f68b93105ca2145b586b61e6c40345b381224b122d8c2db0f120b5a2a3c3f1056d06660cc85468b5f0ff49c1814c803b00746fa4599803a4f3a2c6c01d0ded)) (q (ReplayFast.packedGroup 6 0xe9c37981e504da3f3c06a80cd0b02075424b40cd819a197425390b123a614e48ed41118a86079c1a9404b82f607b40d9805f01ee11a40888313009643820f8c70d000107460e8831d08920ed423a878300121f1c00086f309321c34394872b04da079410481f106620804234420984da07dc1118201819a03520f8c3a111ca492c0f882e327460b420f8d24b0ac252720f2c1d9059e11e420281e5079907461da831d08ea1e0c00484490f8e000437984990e1a160c0e881e7078e06ca0f3c34d0a820d7c0f2c35524d1074623c83c70a85012e14794232006422498e822f0096402c14c9062838b074c0e281d682db05b4770824f0c01071608881b280030f4c18e8201063a000423a41c187d615040818352837b04d41a941bb86321e140fb41b388f207b41674001863a06c40d98cb3084e1a2c2b08015093211341f983ab05ea134c1d68001036b06d40dd90eb04e2447a0ddc26b04c646ca000c799012e1e0c34887c70e6a1d04000918521f647a42c0831300be10140d2834f10a100069d086590376441c89191190c1e067c2878005000251ac95a91108377160413191bb01ee0d2c36183cc836b46148f1826721f506ce2269428809746148f1826704e643ec0258fd683630bc49cd41af806a0c820c7c1e9078609ea0c1c18f030641520d6cf8902fa3e5a064d1a70192466a0c0d0ab2362060483441ab877e0f1427441a787a212ec23784de8347068c13d84430459068e21c843503f5066623784f682f3148c03484b28227044c1f4416f8cfa1e141b3876682db11dc89e416b8b7a0aba024c43504f201243544169885600d436282270c820afa0b2c3c307d5053e01a927881e3174ca5e40e58b725112047c79b0bb2092a043c5030f35020e0ac83770c424cfa01ac0350106033c00d831f004a10ac31d85a91d7e178405e88bd0b2616442bf871302da155a020ce2906b500d600d831f0c760094215831f0636058c0478083019e006c2d48ebf0bc202f40ed812b117a165403580f10e0a15fc49884b10a1a021c0a780d50d2204242ad80050ab20c0c020874706ca02340d187e7103e20ac01a848d1f5e3f8412a8f9e808310ac3af934d0ae60102047c01b000a023c06cc1f30915023e18f8456810703c400d8005063e006c31d8165004a0c7c04192d706ca023c3cd892e811f00940b2808306ca08a415985e10b221c1400d831b063e092c072808f02ea05a2047c2d5015d020e2f085ad0b22164c0128165019e0854382842b00360c6c18f80d9011e0204041816b04960a9c0ba806d015d05ae3cd835b0411023e38285a90606023c0b4832f04960dc43cd835b0db23a440b5858d030a007435f41698ab615b47c690af00de42b206cc0bd02ca033c012821501b217842ca85910b2616a4215801b06360c7c0b4808f02de05e471d84fb079e50ba0bcc08709e605e41fe82c7269a035415a92d882f31e04396877e82df1e6c1ad816b079e15b20b5d0cb056a03520b4c165019e009410a85e10e0a006c04182a700da0f3c057815682cb0094215940f00360c7c31d41638a9609ec2208472816b0e94a3240a1850a02d405084d71295024e21182610b7a158418c949d04f2029c46e893305490246048809301da039c455887c82bf11744b5402d83da07cc016812f080e271c4bf829711fe08ec0a883c107b2049623a831f0d161584a34402d83e6101c09281ed0f06125c09785a904a6109413083d919660a5c016898d13260c7c05e88ff07f60ff40a68e2f1dba19c412383c1047644fc24681f4805b22e411185d3088a10941ec8cb3052e09842de812f0392158418c868b08424e8c13c879d11a6237c41f86910fe6491c1918771005a23fc0a8838706fe51a2016c4450ba61dc437984251966111c1d6802d209e05bc71d80c30c9904960f981ed039209842e8815f0f06101c212812f0b5216f412984fd0abe0f641568cb304460a5c09282310fde262c1818561063210849d1827911a6236446d896710c621d440d821928da136c0d8415f83e6101c0a9853503da05ec4bf817512fe23fc13083d908ea0c7c18c868b0d060f04859414b83e600120a4c31706260c9a099c133064e0c3c29f41358f0a0d7a054c425015104ce184831504f504b696381c282531cd4a5541279046225a092c4fd090904763c28408821f39f433b885280170c740054107821211f207fc61f06e103d620f944f0545022e1ec806280170a5c00582a9063e14fc045867d0f060a5c18180f48117022c00582a9052e0c7c29f867d004a10941818471089607ec3c280f581ea19740f8408b87b20092005c02507b2009414b831f0a7e19f434581070a4614a421280ef03b625a4095800b0a2e0f040a890b31d4203fa005c025084a03bc9838597052e0c7c29f867d055e16f4005830312fe17dc3c1827712ce08646ea86d9011607c207fd46501fd041e18f854907ae04c414480eb017252a407fd4db27b6073a07ad24d2939038e2f3884e802f243400b85fa81bb40e40f290a680ff1e6403140698a2e11bc0f4405b864a04449e84059865e15240988391085a185202bc27b02f2137a023c451050602f421781cb14f100d626484b304761c22019c5892319006e00d8045019e00cc01a804700b6015c011813f08e60b6c24d83d108ae512c0d485bf0846101c1ad822d0cf6) (q (ReplayFast.packedGroup 6 0x12f48c940b98a5202e429181ef05520e04259833b003a114c0c786b50622006c29f40b983e614a2059c30d0ee902161978447075101ce212824280b3087436f86810719012e2c28456808f43ac3ad90ee808313dc11d82a8806f105c2108326805b01cc2744017806e00b419d8063005a012c18c8419008208c42348037002e0d4c1dd832506761e0c237825303da04bc21485c32486098408493a311b220a4023404b802e0d4c234804b03da04ba025c04b0f060104118801706a600b41dd8106809700dc016833b00c5011e2c08350806f101c234801703a100b60ec802d002f00dc0598025002e1e0c0bf8043008e02cc00b87830172018c09f4047806e02cc012801702fe1e0c23480b9008e206422881d505f20fd49614017808208c405981d9004a00dc023801705f6012c23480c308a210f417c8277010a51dc24b4017802e0a5c02c8041046210ec05981d9064a02e409781c7002e0ed4a2b88450d520f7420340b9802e02e41ed81d8817300dc023804104620cec192841d004a02e4129859f106e077c304840708d20c641f883f50ac2028c21981c905f204dc14b40b9802e0ed405f80b901ae1e0c08340bf817e0a5c00b8045080e0104118841d063209e4183946708d102fe10380b98dc616e420e804104620c9419d8017076a16042b0868e806f00dc357804a806f011c00b804104620a5c01b80b3004a05fc1ee879b0b122522059c3db002d00de05986f3052e1a4400b804104620f6c0ec803700b102ce3b5804104620a5c21d8691008e005c1da851b01661e0c1ee83db0e861d1439c840703b200942c48417064a08ec10991391d8644ec898913310861b7437091690c6220ac13f838b0a761992059c5d908d2072414b8017008208c43be844b080e105c1ed81d90b1245a413c8059808a0c62023c04700b2257c24b405980b2101c20b80470b120104a17904d002e5294234829704720ed411883db03b2009419281ff027a0372023c0b3002e010402385d7037e15ec385893a808f01041188469087a08e400b83b5092e02e402383dd07b607640ea8325040e0e2c18c882d249603d2023c783092e02e40598469002e01041ee83db0e7e101c01281d5008e4afc18c8f210b020c4484640b38472005c1da80410462088c05984970172037c1ee835a81730104118815b08d102ce025895e80b30f7400b404b802e0f74111835b080e105c0208231087e005c1da80bf040e0c6407a88df0f760c44230401780b2057c14b80eb01a20ba405c8407009611a422880250eaa07bc09781cd026210b42a488af037202cc040801681d702e402c802501d6152405f40d18172016405f8035004a15242b0868b29b603440e7415f8172016401a82cb064102e602c8025055a012a02cc059017e057c0ec8059080e0e442d4854904a609842b0868b017207d424e848d232a11648e6415f80b2101c20b8041046210cc0258325076e065c097815f0f06041c18c80f511a6236446f88290f761034354829708a211a40e4883504ee0a4406386d90dc6125c4618252820f010411880bd106e10bc0ed810704a5057e02c8407032e04bc0de82070d1615840af41bd80b2101c0208231076e0a5c00d83190ac21a2c1839184832f074c05f412d8dce242202cc47b0097088c02584970b9e010411886fb025a01643c1817f0606002c012803511661094924825308d20fec0ad819710f6386c0fa41978b720c6413c85610127492c43f84210ed2390c14f405980b2010411882230096024c24b412d8446012c24b804104620d6c00d831901270d0c130404b808208c4111843f00960a5c23481c90ba6024c203879b06b6105c05f88af040e07640128319064a0edc8c680f511a6236492388351052261c14886f326b103d69d182608127088c025829708d2174c0208231087e50e40058449068232cc004817f07ea15ec04988d30fe6491c3b9869125120be406187af0c5e2402049c12f0b8215840cb404b80360c6413c8093009606f43c180630af622cc4578253025e16ec03188af025e109400d924907f604b4084831904c2158405380f4837b006c18c842104f211a40e48041046209842b093a311b6234c40d94050546076405388af025d05fe3c1940b06b5024e00d83050631016600d83188097101c0208231044610fc1ad801b063209e405f88af03b215840ee404180820d4c0bf804100b200941a981bd088e1f1c0254059808200b61a9802d08d101060de804103ca1e0c00d8059025e02fc2b48001084a1e6414b82230886024a020c1d9037a006c012841d08d20c64020812f017e11d423d80010f06088c14b84450c7a0982020c46903920c640de860704c21584345840700824e8c0af843711a61e6c40f844f10b617643868571052e1a44183827908a907960de897f00b202fa0eac407025e008c0f68352836310b40e6832f089e436c38e894d27360eb432781b11bc106f60de83d302ff05fc20341d183e60d4a0dec3d506a505fe0f9846882a7244426f41118d7a433a066c17f0a5900ee20293a307dd000618e858f092607c40e88499063a0f4c000878303764cdc0de804b0f0a0c4c33e803b0799012e09781ed08d10006000849907a60c740e8806d0f7e0e9c38981f10de6112423a846d0e56033402f81110096124409784a10626054c84e40cd8f7e) (ReplayFast.packedGroup 6 0x24c489e91350e7219c404180e8805f22e479584bb0b7210b40e68017004e0f3c1ed85d70e161d5417f87810e8a015c348802f015e0d742f0930728ee027a017c42d0206005c0ed80bd02820c9a013c8b928ee162438580330e02175c3c083f1004e0fec1b987350dde3d241b788f107fa51dc0358161117203540ac863b000a010c0178b430d1600d474980bf046e0652021c94d095e229c06b8656806751dc03588b900864b840194043802e51dc035802702c2175c45c824b035e0bb4945804301a901ae01388b9028e162445c806b0f42009c0a3870b09be22bc16d827b0ad2040c00b81630af639a40d7823b225a44ec1bf808b00360c9a045c423100649a2035c0171172009c0a387a102c622bc2bd801b00d607bc0338587090101ae00b8133115e0aa427b8e69035e3772013d477004d010e02b855b0cba460a013c111117218ec0218111004e1d0406a870b03623cac05792cf0bc21d0434585610115009e09681110086005c45c802702661a2c2b081252309009e45c81110e16194c31d813b025610b4967812d01aa058403580bd014237c40138e2f09620bb465793270b120432096c8b9035d0496047855a8223006c09c857b008603540b085d70e161584967868b01161d3c37682ed0f020ff45a1802f095e229c0d285328117005c45c81330bae1c2c39a808b0f020fec2a3408b89e606bc045404382c21c2c02182ff07f60fc408882ec8067040c2ad81af006504469f5871a8207011400b403f807e14e429b90a881c3427c01f853b2345034e15588d681a3070c0c98004818306340d081892141022e8ca919f096e46a203dc45300cd015e09b879a808b1e0c045835b018209043c1808b0f260304193867d006e0d6c02292bd01a2034c21e81c900f6015c07084510e7e0f6c53c83d101f209dc189817681c301ec3c1808b008a0d6c02b94550e624af402181750ada038202bc78301160d6c02292bd0086040c23281750ada015c07041038182022c099878306b60114021807b07b604fc70c83f11bb2158434590eb0f2603e2060c0c10f0600d4045835b008a4af4228873f051903063c1803501160d6c022804300f6030423283db027e178448b859107fa1dfa060c783006a022c1ad8045257a010c0bd81750ada0304070c0e10d820442070d0a70d72428a069c08b0f2611ca060c78301160d6c022807b0e62254202bc78301160d6c02292bd008605ec2b681750b12488c84a879300c1011603d878301160d6c060873d008a139c970895b0b12015c01a879300c244e43ad928f2269015e3c1808b06b601142738321018251f42c4895b25c21e4c0698056808b1e0c045835b1a421e4c070815300f6022c06083d1008a51f48018103064d011602283de81c3054c045807b06b60f3c1ed81570ada1e4c070944b0b1250bc030909481c3022c03d83db0f260f3c0a980c128fa0c9c33e83130169030603d80e1027a04941ed8793025a054c1d980c082a7022c3c1835b006a0902096c08b0f060d6c273895b00c206bc1d9913281c30494096879300f6022c1ef83b507a212ec2dc86e308ae19ec070804501f104b6092813d025a1e4c045807b07be15f402280250d1603e410f8046825b022c096835a827b022c1ad81378b120c5c189944b064d034e04587930cf6115a068c08b0f26137a060c1750ada428a05ac1750ada429203dc08b0f060d6c690807b01161e4c0688327062619f405a832100c250bc89a947d1e2e18b203dc78301160d6c068824101161e0c3c9847306b6010c24d92bd09be056c21e80d1064e0c4c33e8037039204dc03d80610bb224f4345913480f74af426f832708a21cfc53c80d328aa09dc20183f50516030403d83d101f205da03dcf490dda247c791807b214904de04587830f2611cc1ad804309364af426f815b0ab604f2068c78301160d6c3c980d1252a09ea068c08b0f2611cc0688136827b1e0c0218175213a1af485a40d1859603443c1803506b6348416585d902a903463c1803506b634841c884df08ce05442ad8589213a0184068912c826f022c09ac01b0c7504963c1808b1a420d6a05ac78301164a541ad4093855a0092045c78301161e0c23a8783004a0f64212800b08e20c343c18063084a0b2c1fe83ff0802111c22583d90f0a13741c282250126502c09b8135016a05441e0909c81271e0c2258785044a0b2c223838509ba018c1ec8093026a05441e0812481df07b416b40938f06112c01a81bb04f219f43c282250596111c1c2806307b210c420083ff07fa0fec186842511664b3425582d70b72024c41082e105be1ae406180ef048e02d491180e319f903be01a868b0442029c0779010826f1e0ca05912d078204d2098c3cf04060dd2046c08d01a904be06e816508cd04661cc83b707d5044e1e8849b02a608b2024c67d0091041e07a8016820b0cec00b833108520c2433e80f71bb200942b240f581ea14a4005844907cd03d619880f5090e0c242d484cf084216e40b782ad044903d64bf8783065e0f2c1988279061216a426784290512150c245856112ce4e8c10c88d911b60dc443a886d0db203ae39980d481bf14ac89e40dd87920f1c1e840c981920d341f58119099903262cc8113059d02fe05f820b0191035e2eb80810a2a04140b840d181023d7494e945528c902fe25280c9096e)))) (q (q (ReplayFast.packedGroup 6 0xd401d8f9b21ce2124874804721ca191c085873d0e86010a023c03b008e3e6a025c03521ce00ec7cd804b00de438a025c04b21d200ec7cd803521ce028471690e4809700ec7cd803521ce196476f8275253a012c87090f1250e0194872404b8076012c7cd403b806a439c01d90e5013e43a470093a121c500ee02c90e9009a13b403c84b5006a439c08190f30e8643840cf80050b8e0244085803a80b313cc876803521ce02e487189e721d61acc00b404d806a439c2f3864721d202e44da90e2809700d40ce90e6808f00d405090e6807715848754035806a43a40238f9b0096438c34490e5007606dc870807929aa1954140404b8076011c7cd857d0099011e01d803521d202bc05f90e521c6011c2bd87de808f23cc74e85210a3e13c41fc403b808e43843a2803a808f00d487480050096439434490e30a4a011a025c3b5006a061484692ad0caa18b2023c19120ad010e02390f28077040c8794035820622a2012c0d90009001e003808b0a16040c01a8303002e158402188db076619ba003c02500760cbc0458103006a0c0c2b0868b000e0c9c1948331063a109400583cb0b722584220801703ee1a6c67189d50d1a239447483e52496208c3b082e10db2097c6b3931123cd001e01a8561002e009401d808b020616e4210876711b6206c003838f00b20b2ca1b804b01ba04544b08221072a0b5a02cc0250076001c1c780350ac2040c04585b908421d9c46e87b911b6206c3458303001609ec02582db03ae0a8408482190d4e04c2003c0350ac2040c04585b908421d9c46d881b0d16001c012803b065e0c0c02c800b04f618ec226842d1ef20f3c101809a80b300d42b08103011616e4210876711b6206c00b802500760cbc28582cb11ae50dc10c8059009610941e580dd00e60514220904b010a0274348894d262d016600b8025006a016407a847280b3009421680350ac2040c04585b908421d9c46d881b002e50dc05188d704320b2c00288d910ea1a2c01d832f022a06bc1e5844700e611c41b88109027604ac94286d9193e164c2c880590e6e1c8439a8551264e084202cc1730e1a125201dc103011600d42b085b9007610843b388db0f6e005c181897880770164045850b020600d4193803b068901660458103004a00d4181800b002e158406e844101260164194834503ee08ec34d8ce313aa049c4744059807a16e408a8220807b108413c8441039216dc07281152746259c448851d09ba0164469904b007a207c33488350d32034a072c81b11b64e8a06ec01701ea01442458491066223bc46d40d3873a0cac1968604813b412c34d80dc8117009401a808b004e0274005801701d622cc01285a900161554081803501ba035c06940dd844a03bc1af40d78846108417140d3802e1a6c2b08c8d0f3a1d9c8258330813b022c0128035013a037406b809d87b622cc45780e48117022c04e8103004a00d406988b30976132401dc3bd0075034e04580dd01ad022e01282ad001600941ec8425002e040c01a855501d616a437788b30ad2034c10c8371064603a40fb808b05ad03a60748331068e1242074c5690352017c210839a813b005c0818025006a03a4000800b12c203ac2d4809c81d70b9426784ab0842275426c409d884a0cbc1e786ef116602741b884e304321c34069c0d305c6124416b88d7102e338a069c0d300bd03a6012803501d200942d4838f01ad03a607480eb097503a607480eb916618ea074c4cf03de0ac2072c2b1097607bc26740d781ae133206ec0250b5218ea06bc4bb03e6133a06ad3a10a5d02fe26380d48173130c06a40af89820352050c4bf01a9027e25e80d4810b0f2c0424097830606b202dc41b00b5020e21688bc8047114c0114029817a00a203dc33b09a9007e00f814280a7150c0fc849080930f4426f84bb0fea0b6a01dc037002e152c02188df0f76511a019c1ab023100be0d38466804f51dc017801b0066105c013803b08f2150c29483c5002e040c18792ed108a492c4e6848a8077052c019c02f004e175c45c870b07a2005c081801b08ce00cc4a6803b09761b8c31988d911b621d443684570cf603aa01dc57709fe13cc2a640339172119c013870b034e006431d402f804e22e401987fd0ad6058c041802f082e00ec0b5853f0206510c33e80168077040c0138083082e00bc45c80330ffa058c2b58461108a492c029803b11721ff4013856b0091014e07e805300f501260248016810722e401987fd02c6009c26f847304f60c9c1e881c9064a02cc00b4033804e22e401981030b12020c1da809704f60c9c07c827912ce115a04bc103004e01ac081801d117200dc23088452496005c013803b117200dc2308845249627340248328810722e42c48027004a020c23380f901ba0c02041c027010611e40f983ea8107009c0198103117201ac00e8589002e1c2c1e180490c76006407e406b817207a2019c02711720f7c2b580250e16005c08185890c760c0410c802d01f200cc00c81788067377411d942f048e233c720918701c61acc04b402f86220c2c29f4027804e0f3c1ed83b5002e040c017854b082e00cc795800503e60c5c26780e50915010e00b89cd020615842f284d8806722e401383db0c7500be01383db117218ec01788b9002e115c33d8f2b085a009c08183cf07f611440d7858900c2) (q (ReplayFast.packedGroup 6 0x1c41da84750f8e1cd439494ab002a02e401a9135070600b2038c68b0ac200bc44d810300e202343a19179049e449a046d0fb049e4512038c103000e46fc3a1918480df003c2b681750e864272030c02f1136001c05980350206158434591bf226a1d0c128918480af05d42b68103000e003c3a1874101824272021c30f014100be0818017000e00bc30e804304b21d040688d5b08c64d34030830d00ae048c00d93c70a52001405e81ed0015018600380c500360012021d34d0e8e1d0c017861d0206005c00392b30cc201bc321864700861adc057402f8206001c0b6874300c200d4017885c80c3222c13780fa8087010c08180610cbe45e2030c61d0cc2191c3a092b3011d010e08180070ae900be12882691f5500a623380e10935000e085810d000a1e6c0818017021a156c077800702220734001918d0b120c5c13e82fd09be11cc017822702a242dc0ba81610d2e220448192b301e9000e00383df0006036c13e82fd00520d949bc81e300863ada001c0bd03a6040c067828f0ab6001c2c4800f202614d4498913d00c2028400187c525ce01c48d284b1011a08540b480951f990446086863a801f001c2b6800e805f11cc11684df021a0f440178113074607b43798019001502862de801702061342049c1030d1615848028093244a4b2c050857d2465043600d810b800e03e2083c0c30836071c19281170df60e4c9d388e504720b7492582f724d214fa082c3c508f104061ab94e9262901be8d8919900de3f3207ec11f01fa1ff4226946a81fb100c19a856f10f903e6081879b01660112053c331014e122a07ad1e523a21a248ec40ad850e02b49cd40ef8ace0b9c23940e9855e26b425940e1897610241e840dd83e6117c26784a3081211e206bc7990b11034e1f5821b0a81032e06587450e5a00fa065d17f0196427201fc03f01c1032e29c853d23021cac8c540c9843e012a062c0c5230206747df40c58336067c7e240bf83ee086c1e640b984ae098c86e40b38292005a058c0b1000e46cc88f82651ff502c688f80072366039c076902905860a542a0833100be07cc67e8327041a0d5a057d21524524f74804407180e212b204fc41d13a9027621089d4813742ec86193dd1f25024e802922527ba4842047c08f1fda3fd47008fe2811f023c90080a123f1023e03793dd2439022e00380ca80f7040c00b85610d1604cc8df40418c76010442d870d07aa275a020c70d0c76009c9bb813e80170104171801b001618ea020c00b05b60c4400380410b620a3c3cd80458d1615848df4041808213dc022885b055101161658045059e010427b800b011e3482022c01700160b6c18a8045000e124433e808b004e1e6c03d408b8676002c16d8023011501060208016811707cc1a6404180160b6c1de867d00160b6c18a8045086632342e4400b800e010400b800b08fe0b8a005c56901160b3c04984f7064a002c154843b0165022e156804180820ed423a878305ae002c154809309ee005c24880f111ca491c04582cf0152027400d83c10699022e04984f700160aa421d83bb0b3a0d3400d82e28083124416b809309ee002c154843b01160fb400b80f10d3623a44118041283d022e04f82cf00160aa4045801b0135022e04f82cf05ae174c04984f700160aa41a6808b083a02bca5e8016815f072421d88e511ce23ac3d3882f0ff20e2c16c8900813f027c16b809309ee002c15483d9002e040c07888e7248e20bc04e801b069a022c43b409d87e20fec17180d70139027e04f80a9059d027e16b800b0552107400b89d505a1002e04984f70596112400580af013e234c46f87f31056158c16783250ad2124421e883f04ee02e416b80b1069a0eec04580c5120102e6057809309ee158c16783250ad2027c46f8491087a20fc13b88d30596002c2248799004e11d425083b5018d02c6057809309ee158c16783250ad2027c46f8491087a20fc13b88d3248e1fcc165800b0892174c1ee810307261dcc25086910af60be4058810e815f107406b8123059d027e00b810310760b42049c09300020aa2049c0070126263404dc2e304f2005c184867d0922110404d409d8cfa205446988d71c861d8a04dc1030ad20cec19e88e519c601fc16b40938fde0b3a048c105020e11e202dc17b0ada016c013822480b7074c0bd856d012206140c381d302f618ec0038487087e108c2e081c7008a15dc0498479064a122c02888d311b2237441a88290f7209dc02d81c50432028c053935f00bd024e0e9863b01520f642249181061a14a2048c08b03da05f40c2817b0c7602142128487084617042b6802707b2089465985290126024402f4093861205ba048c027044a10941ec8cb30a521a6c0038487087e170402281e111ca1dbc4988389061a44b2045c4f702a21242042c103010a06cc04582b103da133a045c1030332040c0f6846f090d02160648399099a116c1f540738bf204047184065a33246949ee8fcc80b30a0c22692671281013613c83090fb1012e189821b006900ce01984df07760f42023c3330dd20ada021c4f5110213cc17d403b88ea04a493b403580763e6c02190e1006a09d48744035806a439c01d8f9b009642340c5804721e20194872804321c201bc871885f1caa149c99992ca808f010c870803b1f3600d4873825d21aa02849b890e48087) (ReplayFast.packedGroup 6 0x46fc3cc809100561394244822080570244003856102061a2c00b8021061246fc3cc842929b200ac04e84dc8057001c2b081030d16005c0108309237e1e6421494d9000a05ec0728151214a4c8c01585a9007a03aa015c017061209e4002817b0202028c4484021800a05ec29f805f000a0cc400983270852001ca6c834502a20ca400b801503ee006e4ea80f107c6239c4178876802b0ab403f40138036004c0028103002a14a4010884507921aa2010c017082a00140bd8103249620ec012401583e60012009c01310b60054002817b0042006c00b80070cfa1a2c05a4021a8ee004a00dc00503e60cc200ac4530165004e22980b308a61e6c081800700890016002801b0026003400b80070ac21a2c05983b32365004e00a800507ba10a4659801b0ac2001c9d98012802b0054002802100820432011c3b3236d00860058103002e001c000804f08f6006c0458021079a07ec11f81f68043006c003847b0002040c00b802102ce231c19840218b82001c9d984110116006c0008103002e008429f81e924d219f446d881b03fa0aba010c017022a2754194401f8d761e7200ac015000a002c00380210072007c23d801b089250e465983f5005a008c0068017000e0d1427487bf1e42012a011c017000e008c2be821f005602fc0fb8313006900ae0818017000e0e4c2e788e511d6492c3fc9269066200bc2028107067d008e011802a805b0034003803b1e421efa011c103002e5244011402b820602fc1e683590955008e08180a50809007e01c80210ad2002c081801700061704011805d116600ac25d847309be126c19384fd087a056c2e892690cfa234c00f87f310c622040f584cb01861abc12440238042000c228800b0206005c00380230ad600b201cc0210016040c00b8007076a0f741ed800300461144016c3d109be126c02483250afa00b40648066805b11cc21e8103002e001c14180c711a6180c22b402180420f7408d402180361584009c00d000e007c12382450bce038c00982330369007e0068017000e008200ac00d002e001c0138003000a0f742bd801b002a007c73480218c5a142442c83b322de46cc12b91e2803f00540138003003615ec1ee800d000e50e413687bf036a038c087401580361582006c015001a19240038021005a111c00083d3258a37843e3803f003e018c3248de129c600e4002403f8da21ca40ae402d8042003400392231396112401687cf008e02a401f4047800e185c1028686807f00343248853002600b49ed8081011200540818007003e070404b80398e821d0c175402d801a272c9118021000e109c09184eb251e4dba010c039002a00b4097803f001a1924081800700da011c8c680b30c7610bc05e8057039600843bd4057805a00e400a812f000e00fc081918d016618ec4dd8002808f01b401c93770f3500e600a802d025e00fc00686490206001ca718e3b1bc216247df909d231a1d0405b80cb00ca4602016c00d0c9200b491194e31c7637841b4879b007100b600a800d00ba02cc02387350f36009c002802d0112015a016c03f065e00b421682b6808f0174059803f002a00343248103000e18ec785918d085a156c023832f089a4fac066405d800e0484a258002807f0054006864902061d0c95f803f00ba0f3c39887471102000c2a9944b0166003a02ec03f27ca003201fc00d0c924afc3a180150206001c1ef839f0e8e018402e94e31c7616241b58fcd007e42ac8d8806583160ec2030c0150e8e00341ef839f0c924afc3a18103000e02cc8018035215646c43d880d3031600ec0c08fcd0b4e4cba02ec015001a4e7413e863a807300343248103000e1624330861b00c9005600a80db002a01f40064015802a03f40068649000e00e42d980f306c6149c00d80930ac21a2c3a0808e8073005400080070036216c07c4015801a192400a803907ba1d040874039802a001ca05402f86620d140ad84a6802b006c00680890c92272c4408853016602040bd8103000e03cc1b185610d1646548cf8fc9214a46fc01c8729002900ae005802b03de161a015c54b0016005c2408066801b0034017805d11f6001c01583d901da4d349e3400d805600bc02e88fb085618740068103000e01840378087065e0f3c09080ad0b1218ec78580bd081e4d340a6406f8056040c00380030ab6512c2c4802700dd018600d802a80bb017403080710e86018a038c06100560174213802f000e053c07685ae80c3017400380a907b204a423a405d805604d4003842f017a20f201dc017000e129c02583e0805b01043cd402b805e226c003806100e20174036808d006a02543a187410e6a46048c48075007602bc016802b034a418c1a7851301aa0fa2057c447248a4eca03ac0071dd63ba4017889b006a002c03a939b0bee034c0f680f680eb002c017800700ea00ac24381ed073101d603a929906ea03540424095805e226c003808d006a040c02e806d00e201848c6940b0e7a1d1c1e983d9010a00b406a862501bd02360308007012a502c038808c812b01840178743002e0c3400383130a7e039c1fb405d80ba00bc44d85611b4602e2046c0170626017a02ec68b005e226c0038035076a0184081808d04a244f439a91390696017421294ab08d90236017889b000e00d4128913480e30184017889b000e10a42b0868b29b2))) (q (ReplayFast.packedGroup 5 0x3c0068473045a0f4422b809f04f50076009800502f618ec21780bd03b617842cb81cd106e003c001827d00aa016200ac005002a07cc00a800d002600140bd810303da002c0e6842f017a20dc0ed80290212262c010801d003e01a4224802380e6249a010c00d000a040c1f0854508de146200fc00f002a06a40e4800d000a040c00b801d09fa007c6718f5111ca13a403b84e4803f003c0068005020610241e6401d801e0034002810309560fa448884c8802b003c0068013000a040c00b8225094611e408e8911099e121c00a898d08e50056009800502f620dc029400f801a004c002817b0206003c4c28041004e20dc4dd8029003a03740a58025020a0282007c013000e11fc009944b004e00140bd800d006605d42b680070b120f7c84e400d800a05ec003801f002a003c2c4800d0042156c01780270ada4272010c00d00420da40408502801b005400f8589001a040c00b80070f36008a010c013005a02f40108082805f0054002817b0006009c0ba400f805e0f3c00a801f0b12003c001402f802600b444683b5002a007c002817b000e1e6c01380d70e8a0f3c2b681752142058c05580a101b100b600a800502f618ea00ac3d9000e005405483fb0fde00dc010801f002610ac002817b001a11d47178035005a05343388685048e17e401781ed0016223404181db0bc20db42c985910062246438f857f0e9d00c60038079006100d600980bd0016001c05483fb1c5e1fbc00f8005006a004c01b80070fde02ec054801f000a05ec0068017119e3ed4498856d093e0ecc04d403787b2004c00380a9006e10ac1fd87ef000a05ec23a803901e623dc47880d0807300140bd9323264d00de00980bd0016001c3f7801f000a51941ec803583da00be0028017000e14a447e8486805b004c21580070586172c07f8936801f009c002817b02063484007402b83da0012010c0cf0025007e2b1805d0027158400980210d16036c002817b001a005c00384d3076602c2009c02b0026158c01040138d16004c0068103002e001c23984570f3608b401b85bd237e007c91d402b8042004c002817b252a4ddc3459463004e1c341bc872b0b1a15b486340218042004c00b802b026609ec016801308e6005c00280270bb2110433e803702f6040c003868b08ae02d441d85710d22412a016c0070f3601ea015c021000a040c00b802b001607b429480a7009900ae01080070852158434594d9005600b419b81fa805b040c15793a311a6491c00285290a2e16f4210817b001a005c003879d06860e8414d86f3003203a40bc8705232a1aec904402b800e10a4a6c868b0ac2008408180170612) (q (ReplayFast.packedGroup 3 0x237400887b901460712003c00d0006001c2948013000a05ec08181ed131a002c41b8178800f000c0078013000a040c00b8007002a002c4c588370032107400d89d509ba11bc255401b800a040c272846f09b100660018013002a002c007898b000a0034003801709d20fbc1e68151003500560158007801e15540098003084e00340028103002e001c112847909161a6c20e883b122a234c923882b0ede1bcc00a800b29b2121c02d832507761f8c1c582cd01310056006800308f2005400980050206262c00c848708de133a001c00f001a00140bd8103002e000c00e81a3003e07cc012806b020a010a00fc01d002e) (ReplayFast.packedGroup 1 0x9800d0006109c0038449000200140e680bd00460d5a002c003000e00040068013000a05ec081800b010a07b4955800912f6014439c87450b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38468 : (runProg 6 (evenMask 217) (s38468,get4 s38468 0) p38468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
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
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h79 h80 h84 h103 h104 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,Z6875,(R u1 Z3 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4435 u102 102),Z7749,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1492 93),(R Z5221 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),Z6010,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3726,Z7262,(R u65 Z128 65)⟩,⟨Z1065,(R Z4655 u112 112),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5427 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u62 Z2752 62),Z6246,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4066,Z7522,(R u65 Z440 65)⟩,⟨Z1200,(R Z4981 u100 100),Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R (R Z5547 u100 100) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),Z6476,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z569,(R Z4210 u79 79),Z7636,Z569⟩,⟨Z1368,(R Z5098 u120 120),Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R (R Z5720 u102 102) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3263,Z6748,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,Z7000,(R u65 Z26 65)⟩,⟨Z900,(R Z4494 u112 112),Z7786,Z900⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5241 u79 79),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2554 113),Z6062,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3767,Z7336,Z244⟩,⟨Z1118,(R Z4718 u120 120),Z1118,Z1118⟩,⟨(R Z1762 u100 100),(R Z5455 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2810 u39 39),Z6358,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z483,(R Z4102 u112 112),Z7556,Z483⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5003 u102 102),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2173,(R Z5598 u100 100),Z2173,Z2173⟩,⟨(R u124 Z3079 124),Z6518,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z585,(R (R Z4236 u79 79) u112 112),Z7657,Z585⟩,⟨Z1396,(R Z5122 u112 112),Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R Z5768 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z6799,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7131,(R u1 Z43 1)⟩,⟨Z980,(R Z4533 u112 112),Z7848,Z980⟩,⟨(R u29 Z1567 29),(R (R Z5263 u79 79) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),Z6126,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3849,Z7361,(R Z298 u102 102)⟩,⟨Z1143,(R Z4924 u79 79),Z1143,Z1143⟩,⟨Z1828,(R Z5489 u112 112),Z1828,Z1828⟩,⟨Z2858,Z6400,Z2858,Z2858⟩⟩,⟨⟨Z505,Z4143,Z7581,Z505⟩,⟨Z1311,(R Z5028 u102 102),Z1311,Z1311⟩,⟨Z2211,(R Z5638 u112 112),Z2211,Z2211⟩,⟨(R u124 Z3095 124),Z6564,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4327,Z7684,(R Z616 u80 80)⟩,⟨(R u20 Z1421 20),Z5147,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5839 u120 120),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3355,Z6819,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7222,(R u1 Z90 1)⟩,⟨(R u20 Z999 20),(R Z4593 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1628,(R (R Z5294 u79 79) u120 120),Z1628,Z1628⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6188,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3880,Z7501,(R u72 Z380 72)⟩,⟨Z1170,Z4960,Z1170,Z1170⟩,⟨(R Z1945 u40 40),Z5520,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2964 62),Z6438,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z537,(R Z4175 u120 120),Z7602,Z537⟩,⟨Z1344,(R (R Z5063 u79 79) u100 100),Z1344,Z1344⟩,⟨Z2247,(R Z5688 u112 112),Z2247,Z2247⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6658,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z721 u80 80),Z4370,Z7717,(R Z721 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5178 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),Z5974,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3422,Z6842,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z6880,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4451 u112 112),Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5225 u79 79) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),Z6018,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z141,Z3735,Z7285,Z141⟩,⟨(R u93 Z1082 93),Z4671,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6260,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z459,Z4075,Z7528,Z459⟩,⟨Z1205,(R Z4986 u112 112),Z1205,Z1205⟩,⟨Z2133,(R (R Z5555 u102 102) u120 120),Z2133,Z2133⟩,⟨(R u124 Z3030 124),Z6486,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z573,(R (R Z4215 u79 79) u100 100),Z7640,Z573⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨(R u45 Z2303 45),(R Z5733 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 Z3268 62),Z6763,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7022,(R u65 Z30 65)⟩,⟨Z927,Z4510,Z7793,Z927⟩,⟨(R u93 Z1529 93),(R Z5247 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3780,Z7341,(R Z268 u8 8)⟩,⟨Z1122,Z4907,Z1122,Z1122⟩,⟨(R Z1788 u39 39),(R Z5460 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2830 103),Z6366,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z489,(R Z4107 u120 120),Z7563,Z489⟩,⟨(R u29 Z1261 29),(R Z5008 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2183,(R Z5603 u112 112),Z2183,Z2183⟩,⟨(R u124 Z3083 124),Z6536,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z595,(R (R Z4240 u79 79) u120 120),Z7668,Z595⟩,⟨Z1407,(R Z5128 u100 100),Z1407,Z1407⟩,⟨(R u109 Z2326 109),(R (R Z5775 u100 100) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,Z6805,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7152,(R u65 Z63 65)⟩,⟨(R Z985 u84 84),(R Z4538 u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5270 u79 79) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),Z6136,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3855,Z7379,(R Z321 u8 8)⟩,⟨Z1147,(R (R Z4928 u79 79) u102 102),Z1147,Z1147⟩,⟨Z1838,(R Z5495 u120 120),Z1838,Z1838⟩,⟨(R Z2865 u40 40),Z6406,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z509,Z4148,Z7585,Z509⟩,⟨Z1321,Z5041,Z1321,Z1321⟩,⟨Z2230,(R Z5649 u120 120),Z2230,Z2230⟩,⟨(R u124 Z3099 124),Z6578,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4336 u102 102),Z7690,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1430 20),(R (R Z5152 u100 100) u112 112),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2383 45),(R (R Z5853 u112 112) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3375,Z6824,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7237,(R u1 Z100 1)⟩,⟨(R u20 Z1003 20),(R (R Z4602 u102 102) u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1645,(R Z5302 u79 79),Z1645,Z1645⟩,⟨(R Z2705 u61 61),Z6198,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3884,Z7506,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1175,Z4966,Z1175,Z1175⟩,⟨Z1949,(R Z5527 u112 112),Z1949,Z1949⟩,⟨(R u124 Z2976 124),Z6450,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z547,(R Z4194 u79 79),Z7614,Z547⟩,⟨Z1349,(R (R Z5068 u79 79) u112 112),Z1349,Z1349⟩,⟨Z2255,Z5697,Z2255,Z2255⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6666,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z742,Z4398,Z7724,Z742⟩,⟨(R u29 Z1473 29),(R Z5186 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z5982,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z6849,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z6966,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4466,Z7762,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R (R Z5230 u79 79) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2531 49),Z6026,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3756,Z7315,(R u72 Z172 72)⟩,⟨Z1096,(R (R Z4693 u112 112) u120 120),Z1096,Z1096⟩,⟨Z1729,(R Z5439 u120 120),Z1729,Z1729⟩,⟨Z2787,Z6274,Z2787,Z2787⟩⟩,⟨⟨Z471,Z4080,Z7534,Z471⟩,⟨(R u20 Z1212 20),(R Z4992 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2151,Z5571,Z2151,Z2151⟩,⟨(R u124 Z3034 124),Z6496,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4220 u79 79) u102 102),Z7645,(R u16 Z577 16)⟩,⟨Z1384,Z5109,Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z5739 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3278 62),Z6772,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨Z35,Z3577,Z7096,Z35⟩,⟨(R Z931 u84 84),(R Z4516 u100 100),Z7825,(R Z931 u84 84)⟩,⟨Z1553,(R Z5252 u79 79),Z1553,Z1553⟩,⟨(R u49 Z2577 49),Z6090,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3821,Z7347,(R Z273 u8 8)⟩,⟨Z1133,(R Z4911 u100 100),Z1133,Z1133⟩,⟨(R u103 Z1809 103),(R (R Z5469 u100 100) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2835 u120 120),Z6378,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z497,(R Z4123 u79 79),Z7571,Z497⟩,⟨(R u93 Z1286 93),(R Z5015 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,(R Z5616 u100 100),Z2187,Z2187⟩,⟨(R u124 Z3087 124),Z6548,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z605,(R Z4252 u79 79),Z7672,Z605⟩,⟨Z1411,(R Z5134 u120 120),Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R (R Z5797 u102 102) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7166,(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z4552,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1594 93),(R (R Z5276 u79 79) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),Z6150,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3868,Z7390,(R Z326 u39 39)⟩,⟨Z1152,(R (R Z4933 u79 79) u120 120),Z1152,Z1152⟩,⟨(R Z1894 u39 39),Z5509,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2921 113),Z6414,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z4165,Z7590,Z518⟩,⟨Z1328,(R (R Z5047 u112 112) u120 120),Z1328,Z1328⟩,⟨Z2238,(R Z5658 u112 112),Z2238,Z2238⟩,⟨(R u124 Z3103 124),Z6630,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4351 u112 112),Z7696,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,(R Z5159 u102 102),Z1445,Z1445⟩,⟨(R u45 Z2395 45),Z5954,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3384,Z6830,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7242,(R u1 Z104 1)⟩,⟨(R u20 Z1007 20),(R (R Z4606 u102 102) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1655 u80 80),Z5418,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2720 113),Z6212,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4051,Z7510,(R u104 (R u72 Z398 72) 104)⟩,⟨Z1187,(R Z4970 u102 102),Z1187,Z1187⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5535,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z2997 u126 126),Z6458,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4199 u79 79),Z7621,(R Z559 u79 79)⟩,⟨Z1355,Z5089,Z1355,Z1355⟩,⟨(R Z2266 u60 60),(R (R Z5708 u100 100) u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3234 u61 61),Z6674,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4406 u120 120),Z7729,(R u16 Z781 16)⟩,⟨(R u93 Z1484 93),(R Z5210 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z5990,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z6855,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,Z6991,(R u65 Z22 65)⟩,⟨Z883,Z4486,Z7767,Z883⟩,⟨(R u29 Z1505 29),(R Z5236 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),Z6050,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,Z7330,(R u1 Z201 1)⟩,⟨Z1111,(R Z4705 u112 112),Z1111,Z1111⟩,⟨Z1737,(R Z5445 u102 102),Z1737,Z1737⟩,⟨Z2794,Z6350,Z2794,Z2794⟩⟩,⟨⟨Z478,Z4095,Z7547,Z478⟩,⟨Z1229,(R Z4997 u112 112),Z1229,Z1229⟩,⟨Z2158,(R Z5580 u112 112),Z2158,Z2158⟩,⟨Z3042,Z6508,Z3042,Z3042⟩⟩,⟨⟨Z581,(R Z4231 u79 79),Z7651,Z581⟩,⟨Z1389,Z5116,Z1389,Z1389⟩,⟨(R u109 Z2317 109),(R Z5749 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3297 124),Z6793,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,Z7114,(R u1 Z39 1)⟩,⟨Z936,Z4527,Z7835,Z936⟩,⟨(R u29 Z1557 29),(R (R Z5258 u79 79) u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),Z6114,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3829,Z7353,(R u72 Z284 72)⟩,⟨Z1138,(R Z4917 u120 120),Z1138,Z1138⟩,⟨Z1821,(R (R Z5476 u102 102) u112 112),Z1821,Z1821⟩,⟨Z2845,Z6384,Z2845,Z2845⟩⟩,⟨⟨Z501,Z4132,Z7575,Z501⟩,⟨Z1304,(R Z5022 u102 102),Z1304,Z1304⟩,⟨Z2198,(R Z5624 u102 102),Z2198,Z2198⟩,⟨(R u124 Z3091 124),Z6556,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4322,Z7678,(R Z612 u80 80)⟩,⟨(R u20 Z1415 20),Z5141,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3337,Z6815,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7210,(R u65 Z71 65)⟩,⟨(R u20 Z995 20),(R (R Z4570 u100 100) u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u16 Z1623 16),(R (R (R Z5281 u79 79) u102 102) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2628,Z6170,Z2628,Z2628⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3876,Z7494,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1160,Z4954,Z1160,Z1160⟩,⟨Z1930,Z5514,Z1930,Z1930⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨Z525,(R Z4171 u112 112),Z7596,Z525⟩,⟨Z1333,(R Z5059 u79 79),Z1333,Z1333⟩,⟨Z2242,(R (R Z5668 u100 100) u120 120),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6642,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z715,(R Z4356 u120 120),Z7704,Z715⟩,⟨(R u124 Z1452 124),Z5172,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5962,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3412,Z6836,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z7248,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z4649,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1659,(R Z5422 u102 102),Z1659,Z1659⟩,⟨Z2737,Z6226,Z2737,Z2737⟩⟩,⟨⟨(R u1 Z420 1),(R Z4056 u79 79),Z7516,(R u1 Z420 1)⟩,⟨Z1196,(R Z4975 u120 120),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5542 u100 100) u102 102),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3016,Z6470,Z3016,Z3016⟩⟩,⟨⟨(R Z564 u79 79),(R Z4206 u79 79),Z7626,(R Z564 u79 79)⟩,⟨Z1359,(R Z5093 u102 102),Z1359,Z1359⟩,⟨Z2272,(R (R Z5713 u100 100) u120 120),Z2272,Z2272⟩,⟨Z3258,Z6690,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z789 16),Z4426,Z7736,(R u16 Z789 16)⟩,⟨(R u93 Z1488 93),(R Z5215 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z6002,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,Z6868,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z6876,(R u1 Z4 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4442,Z7751,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1493 93),(R Z5222 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),Z6012,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3729,Z7272,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R Z4656 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5430,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 Z2754 62),Z6248,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4068,Z7524,(R u65 Z446 65)⟩,⟨Z1201,(R Z4982 u102 102),Z1201,Z1201⟩,⟨(R u109 Z2121 109),(R Z5550 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3026 124),Z6478,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4211 u79 79),Z7637,(R u16 Z570 16)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z5721 u102 102) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3264,Z6752,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,Z7003,(R u65 Z27 65)⟩,⟨Z901,(R Z4495 u112 112),Z7789,Z901⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5242 u79 79) u112 112),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2555 113),Z6066,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3769,Z7337,Z247⟩,⟨Z1119,(R Z4720 u120 120),Z1119,Z1119⟩,⟨(R Z1763 u102 102),Z5457,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u103 Z2827 103),Z6360,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z485,(R Z4103 u112 112),Z7558,Z485⟩,⟨Z1254,Z5005,Z1254,Z1254⟩,⟨Z2176,(R Z5599 u102 102),Z2176,Z2176⟩,⟨(R u124 Z3080 124),Z6526,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z589,(R (R Z4237 u79 79) u120 120),Z7658,Z589⟩,⟨Z1400,(R Z5123 u120 120),Z1400,Z1400⟩,⟨(R u109 Z2323 109),(R (R Z5769 u100 100) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z6800,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7132,(R u1 Z44 1)⟩,⟨Z982,(R Z4534 u112 112),Z982,Z982⟩,⟨(R u29 Z1568 29),(R (R Z5264 u79 79) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),Z6130,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3852,Z7364,Z300⟩,⟨Z1144,(R Z4925 u79 79),Z1144,Z1144⟩,⟨Z1832,(R Z5490 u120 120),Z1832,Z1832⟩,⟨Z2862,Z6401,Z2862,Z2862⟩⟩,⟨⟨Z506,Z4144,Z7582,Z506⟩,⟨Z1315,Z5036,Z1315,Z1315⟩,⟨Z2212,(R Z5639 u120 120),Z2212,Z2212⟩,⟨(R u124 Z3096 124),Z6568,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4328,Z7686,(R Z617 u80 80)⟩,⟨(R u20 Z1424 20),(R (R Z5148 u100 100) u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2362 109),(R (R Z5843 u112 112) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3359,Z6820,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7227,(R u1 Z91 1)⟩,⟨(R u20 Z1000 20),(R Z4595 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1639,(R Z5297 u79 79),Z1639,Z1639⟩,⟨Z2681,Z6190,Z2681,Z2681⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3881,Z7502,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1171,(R Z4961 u112 112),Z1171,Z1171⟩,⟨(R Z1946 u40 40),(R Z5522 u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u62 Z2965 62),Z6442,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z541,(R Z4176 u120 120),Z7604,Z541⟩,⟨Z1345,(R (R Z5064 u79 79) u102 102),Z1345,Z1345⟩,⟨Z2249,(R Z5689 u120 120),Z2249,Z2249⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6660,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z722,Z4374,Z7718,Z722⟩,⟨(R u29 Z1469 29),(R Z5179 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2498 49),Z5976,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3424,Z6843,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z6906,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4452 u112 112),Z7758,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5226 u79 79) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),Z6020,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u20 Z151 20),Z3737,Z7286,(R u20 Z151 20)⟩,⟨(R u93 Z1083 93),(R Z4675 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6266,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z462,Z4077,Z7530,Z462⟩,⟨(R u20 Z1206 20),(R Z4987 u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2136,Z5566,Z2136,Z2136⟩,⟨(R u124 Z3031 124),Z6490,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z574,(R (R Z4216 u79 79) u100 100),Z7641,Z574⟩,⟨Z1381,(R Z5105 u100 100),Z1381,Z1381⟩,⟨(R u45 Z2305 45),(R Z5734 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3272,Z6767,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7029,(R u65 Z31 65)⟩,⟨Z928,(R Z4513 u100 100),Z7795,Z928⟩,⟨(R u93 Z1531 93),(R (R Z5248 u79 79) u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2574,Z6080,Z2574,Z2574⟩⟩,⟨⟨(R Z269 u8 8),Z3794,Z7342,(R Z269 u8 8)⟩,⟨Z1125,Z4908,Z1125,Z1125⟩,⟨Z1789,Z5463,Z1789,Z1789⟩,⟨Z2831,Z6368,Z2831,Z2831⟩⟩,⟨⟨Z491,Z4118,Z7565,Z491⟩,⟨(R u29 Z1266 29),Z5011,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2184,(R Z5604 u120 120),Z2184,Z2184⟩,⟨(R u124 Z3084 124),Z6542,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z599,(R Z4249 u79 79),Z7669,Z599⟩,⟨Z1408,(R Z5129 u102 102),Z1408,Z1408⟩,⟨(R u109 Z2328 109),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z6806,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z7154,(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R Z4539 u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5271 u79 79) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),Z6142,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3856,Z7382,(R (R Z322 u8 8) u39 39)⟩,⟨Z1148,(R Z4930 u79 79),Z1148,Z1148⟩,⟨Z1871,(R (R Z5499 u112 112) u120 120),Z1871,Z1871⟩,⟨(R Z2866 u40 40),Z6408,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z510,(R Z4151 u100 100),Z7586,Z510⟩,⟨Z1322,(R Z5042 u112 112),Z1322,Z1322⟩,⟨Z2235,(R Z5653 u100 100),Z2235,Z2235⟩,⟨(R u124 Z3100 124),Z6580,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4345,Z7691,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,(R (R Z5153 u100 100) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2385 45),(R Z5856 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3376,Z6826,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,Z7238,(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),(R (R Z4603 u102 102) u112 112),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1650,(R (R (R Z5303 u79 79) u112 112) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2708 113),Z6200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3885,Z7507,(R u72 Z391 72)⟩,⟨Z1179,Z4967,Z1179,Z1179⟩,⟨(R Z1950 u40 40),(R Z5528 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 Z2986 124),Z6452,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z548,(R Z4195 u79 79),Z7615,Z548⟩,⟨Z1350,(R (R Z5069 u79 79) u120 120),Z1350,Z1350⟩,⟨Z2257,(R (R Z5698 u112 112) u120 120),Z2257,Z2257⟩,⟨Z3211,Z6668,Z3211,Z3211⟩⟩,⟨⟨Z750,(R Z4402 u112 112),Z7725,Z750⟩,⟨(R u29 Z1474 29),(R Z5189 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),Z5984,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z6850,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z6981,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4470,Z7763,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5231 u79 79) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),Z6028,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3758,Z7319,(R u72 Z178 72)⟩,⟨Z1101,(R (R Z4694 u112 112) u120 120),Z1101,Z1101⟩,⟨Z1730,Z5442,Z1730,Z1730⟩,⟨Z2789,Z6282,Z2789,Z2789⟩⟩,⟨⟨Z472,(R Z4083 u100 100),Z7536,Z472⟩,⟨(R u20 Z1214 20),(R Z4993 u102 102),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2152,(R Z5572 u112 112),Z2152,Z2152⟩,⟨(R u124 Z3035 124),Z6498,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4227 u79 79),Z7646,(R u16 Z578 16)⟩,⟨Z1385,(R Z5110 u112 112),Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z5742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3279 62),Z6773,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7100,(R u1 Z36 1)⟩,⟨(R Z932 u84 84),(R Z4517 u102 102),Z7826,(R Z932 u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),Z6094,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3823,Z7348,(R u72 Z275 72)⟩,⟨Z1134,(R Z4912 u102 102),Z1134,Z1134⟩,⟨(R u103 Z1810 103),(R Z5472 u100 100),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2841,Z6380,Z2841,Z2841⟩⟩,⟨⟨Z498,(R Z4124 u79 79),Z7572,Z498⟩,⟨(R u93 Z1287 93),(R (R Z5016 u100 100) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,(R Z5618 u102 102),Z2188,Z2188⟩,⟨(R u124 Z3088 124),Z6550,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z606,Z4314,Z7673,Z606⟩,⟨Z1412,Z5137,Z1412,Z1412⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5798 u102 102) u120 120),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3331,Z6811,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z7177,(R u65 Z68 65)⟩,⟨(R u20 Z992 20),(R (R Z4556 u100 100) u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1606,(R (R Z5278 u79 79) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2616 113),Z6156,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3873,Z7391,(R u72 Z329 72)⟩,⟨Z1154,(R Z4936 u79 79),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5510,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2933 113),Z6416,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z4167,Z7591,Z519⟩,⟨Z1329,(R Z5050 u112 112),Z1329,Z1329⟩,⟨Z2239,(R Z5659 u120 120),Z2239,Z2239⟩,⟨(R u124 Z3104 124),Z6632,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z671,(R Z4352 u112 112),Z7699,Z671⟩,⟨(R u124 Z1446 124),(R (R Z5160 u102 102) u112 112),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2398 45),Z5956,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3385,Z6832,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7243,(R u65 Z115 65)⟩,⟨(R u20 Z1008 20),(R (R Z4608 u102 102) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1656 u80 80),Z5419,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2731,Z6214,Z2731,Z2731⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4052,Z7511,(R (R u72 Z400 72) u80 80)⟩,⟨Z1192,Z4972,Z1192,Z1192⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5536,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2999,Z6460,Z2999,Z2999⟩⟩,⟨⟨(R Z560 u79 79),(R Z4200 u79 79),Z7622,(R Z560 u79 79)⟩,⟨Z1356,Z5090,Z1356,Z1356⟩,⟨(R Z2267 u60 60),(R Z5710 u100 100),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3235 u61 61),Z6682,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u16 Z783 16),Z4418,Z7731,(R u16 Z783 16)⟩,⟨(R u93 Z1485 93),(R Z5211 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z5992,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z6863,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z6992,(R u65 Z23 65)⟩,⟨(R u20 Z894 20),Z4487,Z7776,(R u20 Z894 20)⟩,⟨(R u29 Z1506 29),(R (R Z5237 u79 79) u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),Z6054,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3762,Z7331,(R u1 Z207 1)⟩,⟨Z1114,(R Z4706 u112 112),Z1114,Z1114⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5449 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2796,Z6352,Z2796,Z2796⟩⟩,⟨⟨Z479,Z4099,Z7549,Z479⟩,⟨(R u72 Z1230 72),(R Z4998 u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2159,(R Z5583 u120 120),Z2159,Z2159⟩,⟨Z3043,Z6510,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z582 16),(R Z4232 u79 79),Z7653,(R u16 Z582 16)⟩,⟨Z1391,(R Z5117 u100 100),Z1391,Z1391⟩,⟨(R u109 Z2318 109),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u126 126),Z6794,(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7123,(R u1 Z40 1)⟩,⟨(R u20 Z941 20),Z4528,Z7836,(R u20 Z941 20)⟩,⟨(R u29 Z1564 29),(R (R Z5259 u79 79) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3830,Z7356,(R u72 Z285 72)⟩,⟨Z1139,Z4920,Z1139,Z1139⟩,⟨Z1822,(R (R Z5477 u102 102) u120 120),Z1822,Z1822⟩,⟨Z2847,Z6386,Z2847,Z2847⟩⟩,⟨⟨Z502,Z4135,Z7576,Z502⟩,⟨Z1307,(R Z5023 u102 102),Z1307,Z1307⟩,⟨Z2199,(R Z5633 u112 112),Z2199,Z2199⟩,⟨(R u124 Z3092 124),Z6558,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4323,Z7679,(R Z613 u80 80)⟩,⟨Z1416,Z5142,Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R (R Z5810 u102 102) u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,Z6816,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z7215,Z87⟩,⟨(R u20 Z996 20),(R (R Z4571 u100 100) u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1624,(R (R Z5284 u79 79) u102 102),Z1624,Z1624⟩,⟨(R u20 Z2638 20),Z6178,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3877,Z7495,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1164,Z4955,Z1164,Z1164⟩,⟨Z1931,Z5515,Z1931,Z1931⟩,⟨(R u62 Z2952 62),Z6428,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z531,(R Z4172 u112 112),Z7598,Z531⟩,⟨Z1335,(R Z5060 u79 79),Z1335,Z1335⟩,⟨Z2243,(R Z5671 u100 100),Z2243,Z2243⟩,⟨(R u62 Z3169 62),Z6652,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4366,Z7712,(R Z718 u80 80)⟩,⟨(R u124 Z1455 124),(R Z5173 u112 112),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u16 Z2442 16),Z5964,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3413,Z6838,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,Z7251,(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),Z4651,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5424,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 Z2748 62),Z6232,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u1 Z421 1),Z4062,Z7517,(R u1 Z421 1)⟩,⟨Z1197,Z4978,Z1197,Z1197⟩,⟨(R u103 Z2029 103),(R Z5544 u100 100),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨Z565,(R Z4207 u79 79),Z7631,Z565⟩,⟨Z1360,Z5095,Z1360,Z1360⟩,⟨(R u124 Z2278 124),(R Z5716 u100 100),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3259,Z6694,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z790 16),Z4427,Z7738,(R u16 Z790 16)⟩,⟨(R u93 Z1489 93),(R Z5216 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),Z6004,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3470,Z6869,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z6877,(R u1 Z7 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4443,Z7752,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1494 93),(R Z5223 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,Z6014,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z130 65),Z3730,Z7280,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z4658 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6254,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4070,Z7525,(R u65 Z447 65)⟩,⟨(R u20 Z1202 20),Z4984,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2122 109),(R Z5552 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),Z6480,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4212 u79 79),Z7638,(R u16 Z571 16)⟩,⟨Z1370,Z5102,Z1370,Z1370⟩,⟨(R u45 Z2301 45),(R Z5724 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3266 62),Z6753,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7016,(R u65 Z28 65)⟩,⟨Z908,(R Z4496 u112 112),Z7790,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5243 u79 79) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),Z6068,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z3773,Z7338,Z255⟩,⟨Z1120,(R Z4904 u79 79),Z1120,Z1120⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨Z2828,Z6362,Z2828,Z2828⟩⟩,⟨⟨Z486,(R Z4104 u112 112),Z7559,Z486⟩,⟨(R u29 Z1255 29),Z5006,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,Z5601,Z2177,Z2177⟩,⟨(R u124 Z3081 124),Z6532,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z593,(R (R Z4238 u79 79) u120 120),Z7659,Z593⟩,⟨Z1403,Z5126,Z1403,Z1403⟩,⟨(R u109 Z2324 109),(R (R Z5770 u100 100) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,Z6801,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7136,(R u1 Z45 1)⟩,⟨(R Z983 u84 84),(R Z4535 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1569 29),(R Z5267 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z3853,Z7377,Z314⟩,⟨Z1145,(R Z4926 u79 79),Z1145,Z1145⟩,⟨Z1833,Z5493,Z1833,Z1833⟩,⟨(R Z2863 u40 40),Z6402,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z507,Z4146,Z7583,Z507⟩,⟨Z1316,(R Z5037 u112 112),Z1316,Z1316⟩,⟨Z2223,(R (R Z5643 u112 112) u120 120),Z2223,Z2223⟩,⟨(R u124 Z3097 124),Z6574,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z618,(R Z4332 u100 100),Z7687,Z618⟩,⟨Z1425,(R Z5150 u100 100),Z1425,Z1425⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),(R Z5846 u112 112),(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,⟨Z3372,Z6822,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,Z7231,(R u1 Z92 1)⟩,⟨(R u20 Z1001 20),(R Z4596 u102 102),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1641,(R (R Z5298 u79 79) u112 112),Z1641,Z1641⟩,⟨(R u49 Z2682 49),Z6193,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3882,Z7503,(R u72 Z385 72)⟩,⟨Z1172,(R Z4962 u120 120),Z1172,Z1172⟩,⟨(R Z1947 u40 40),Z5525,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2970 u60 60),Z6446,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z542,Z4187,Z7612,Z542⟩,⟨Z1347,(R Z5066 u79 79),Z1347,Z1347⟩,⟨Z2251,(R Z5693 u112 112),Z2251,Z2251⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6662,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u16 Z729 16),Z4394,Z7722,(R u16 Z729 16)⟩,⟨(R u29 Z1470 29),Z5182,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z5978,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3427,Z6845,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z6958,(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4454 u120 120),Z7759,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5228 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2529 49),Z6022,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3738,Z7308,(R u20 Z161 20)⟩,⟨Z1091,(R Z4676 u112 112),Z1091,Z1091⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R (R Z2785 u102 102) u126 126),Z6270,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z465,Z4078,Z7532,Z465⟩,⟨(R u20 Z1208 20),Z4990,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2138,(R Z5567 u112 112),Z2138,Z2138⟩,⟨(R u124 Z3032 124),Z6492,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z575,(R (R Z4218 u79 79) u102 102),Z7642,Z575⟩,⟨Z1382,(R Z5106 u102 102),Z1382,Z1382⟩,⟨(R u45 Z2306 45),Z5737,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3273,Z6768,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7030,(R u65 Z32 65)⟩,⟨Z929,(R Z4514 u100 100),Z7818,Z929⟩,⟨(R u93 Z1532 93),(R (R Z5249 u79 79) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u8 8),Z3801,Z7343,(R Z270 u8 8)⟩,⟨Z1128,Z4909,Z1128,Z1128⟩,⟨(R Z1791 u39 39),(R (R Z5464 u100 100) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2832 103),Z6374,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z492,Z4119,Z7567,Z492⟩,⟨(R u29 Z1267 29),(R (R Z5012 u100 100) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2185,(R (R Z5612 u100 100) u112 112),Z2185,Z2185⟩,⟨(R u124 Z3085 124),Z6544,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z600,(R Z4250 u79 79),Z7670,Z600⟩,⟨Z1409,Z5131,Z1409,Z1409⟩,⟨Z2329,(R (R Z5782 u100 100) u112 112),Z2329,Z2329⟩,⟨Z3326,Z6807,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7158,(R u65 Z65 65)⟩,⟨Z988,(R Z4540 u120 120),Z988,Z988⟩,⟨(R u93 Z1590 93),(R (R (R Z5272 u79 79) u100 100) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),Z6146,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3861,Z7383,(R (R Z323 u8 8) u39 39)⟩,⟨Z1149,(R Z4931 u79 79),Z1149,Z1149⟩,⟨(R u45 Z1879 45),(R Z5502 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2895 49),Z6410,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z511,(R Z4155 u102 102),Z7587,Z511⟩,⟨Z1323,(R Z5043 u120 120),Z1323,Z1323⟩,⟨Z2236,(R Z5654 u102 102),Z2236,Z2236⟩,⟨(R u124 Z3101 124),Z6582,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4347,Z7692,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,(R Z5156 u100 100),Z1442,Z1442⟩,⟨(R u45 Z2386 45),(R Z5859 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3378,Z6828,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,Z7239,(R u1 Z102 1)⟩,⟨(R u20 Z1005 20),(R (R Z4604 u102 102) u112 112),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1653 u80 80),(R (R Z5306 u79 79) u112 112),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2713 113),Z6206,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3886,Z7508,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1180,Z4968,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5532 u100 100),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u124 Z2987 124),Z6454,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z554,(R Z4196 u79 79),Z7617,Z554⟩,⟨Z1353,(R Z5072 u79 79),Z1353,Z1353⟩,⟨Z2260,(R Z5701 u112 112),Z2260,Z2260⟩,⟨Z3216,Z6672,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z778 16),(R Z4403 u112 112),Z7726,(R u16 Z778 16)⟩,⟨(R u29 Z1477 29),(R Z5208 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),Z5986,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,Z6851,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z6982,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4478 u102 102),Z7765,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5234 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2548,Z6034,Z2548,Z2548⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3759,Z7320,(R (R Z191 u84 84) u100 100)⟩,⟨Z1107,(R (R Z4695 u112 112) u120 120),Z1107,Z1107⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨Z2791,Z6286,Z2791,Z2791⟩⟩,⟨⟨Z475,(R Z4087 u102 102),Z7538,Z475⟩,⟨Z1216,Z4995,Z1216,Z1216⟩,⟨Z2156,(R Z5573 u120 120),Z2156,Z2156⟩,⟨Z3037,Z6500,Z3037,Z3037⟩⟩,⟨⟨Z579,(R Z4228 u79 79),Z7647,Z579⟩,⟨Z1386,(R Z5111 u120 120),Z1386,Z1386⟩,⟨(R u109 Z2315 109),(R (R Z5743 u112 112) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3280 62),Z6774,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7107,(R u1 Z37 1)⟩,⟨(R Z933 u84 84),(R Z4519 u102 102),Z7829,(R Z933 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5254 u79 79) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),Z6098,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3826,Z7349,(R u72 Z276 72)⟩,⟨Z1136,Z4915,Z1136,Z1136⟩,⟨(R Z1815 u100 100),(R Z5474 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2842,Z6381,Z2842,Z2842⟩⟩,⟨⟨Z499,Z4130,Z7573,Z499⟩,⟨(R u93 Z1292 93),(R (R Z5017 u100 100) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R (R Z5620 u102 102) u112 112),Z2189,Z2189⟩,⟨(R u124 Z3089 124),Z6552,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z607,Z4316,Z7675,Z607⟩,⟨Z1413,(R Z5138 u100 100),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R Z5801 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,Z6812,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7187,(R u65 Z69 65)⟩,⟨(R u20 Z993 20),(R Z4566 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u16 Z1612 16),(R (R Z5279 u79 79) u102 102),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2617 113),Z6158,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3874,Z7489,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1155,Z4952,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5511 u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2939 113),Z6422,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z522,Z4168,Z7592,Z522⟩,⟨Z1330,(R Z5053 u120 120),Z1330,Z1330⟩,⟨Z2240,Z5662,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6634,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4354 u120 120),Z7700,(R u16 Z682 16)⟩,⟨(R u124 Z1449 124),(R (R Z5161 u102 102) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5958,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3386,Z6833,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7245,(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),(R Z4619 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1657 u80 80),Z5420,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2734,Z6218,Z2734,Z2734⟩⟩,⟨⟨Z406,(R Z4054 u79 79),Z7513,Z406⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5537 u112 112),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3011,Z6466,Z3011,Z3011⟩⟩,⟨⟨(R Z561 u79 79),(R Z4202 u79 79),Z7624,(R Z561 u79 79)⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨(R Z2268 u60 60),(R Z5711 u100 100),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3237 u61 61),Z6684,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u16 Z784 16),Z4422,Z7734,(R u16 Z784 16)⟩,⟨(R u93 Z1486 93),(R (R Z5212 u79 79) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z5994,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z6864,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,Z6994,(R u65 Z24 65)⟩,⟨(R u20 Z896 20),Z4490,Z7777,(R u20 Z896 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5238 u79 79) u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2552 113),Z6056,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7332,(R u65 Z221 65)⟩,⟨Z1116,(R Z4707 u112 112),Z1116,Z1116⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5450 u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2802,Z6354,Z2802,Z2802⟩⟩,⟨⟨Z480,Z4100,Z7551,Z480⟩,⟨(R u72 Z1235 72),Z5001,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2161,(R Z5593 u112 112),Z2161,Z2161⟩,⟨Z3044,Z6512,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4234 u79 79) u112 112),Z7654,(R u16 Z583 16)⟩,⟨Z1394,(R Z5118 u102 102),Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z6795,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7127,(R u1 Z41 1)⟩,⟨Z962,Z4531,Z7844,Z962⟩,⟨(R u29 Z1565 29),(R Z5261 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),Z6122,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3847,Z7357,(R u72 Z287 72)⟩,⟨Z1140,(R Z4922 u79 79),Z1140,Z1140⟩,⟨Z1826,(R Z5480 u102 102),Z1826,Z1826⟩,⟨Z2849,Z6394,Z2849,Z2849⟩⟩,⟨⟨Z503,Z4136,Z7577,Z503⟩,⟨Z1309,(R (R Z5024 u102 102) u112 112),Z1309,Z1309⟩,⟨Z2209,(R Z5634 u120 120),Z2209,Z2209⟩,⟨(R u124 Z3093 124),Z6560,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4325,Z7680,(R Z614 u80 80)⟩,⟨(R u20 Z1418 20),(R Z5143 u112 112),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5813 u102 102) u120 120),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3351,Z6817,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7216,Z88⟩,⟨(R u20 Z997 20),(R (R Z4572 u100 100) u112 112),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u16 Z1625 16),(R Z5292 u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u20 Z2647 20),Z6182,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 Z342 103),Z3878,Z7496,(R u103 Z342 103)⟩,⟨Z1167,(R Z4956 u100 100),Z1167,Z1167⟩,⟨Z1934,(R Z5516 u112 112),Z1934,Z1934⟩,⟨(R u62 Z2953 62),Z6430,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z534,(R Z4173 u120 120),Z7599,Z534⟩,⟨Z1336,(R Z5061 u79 79),Z1336,Z1336⟩,⟨Z2244,(R (R Z5675 u102 102) u112 112),Z2244,Z2244⟩,⟨(R u62 Z3175 62),Z6654,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R Z719 u80 80),Z4367,Z7713,(R Z719 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5174 u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u16 Z2454 16),Z5966,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3417,Z6839,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7254,(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),Z4652,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5425,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 Z2749 62),Z6238,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z429,Z4063,Z7519,Z429⟩,⟨Z1198,Z4979,Z1198,Z1198⟩,⟨(R u45 Z2084 45),(R Z5545 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3019,Z6473,Z3019,Z3019⟩⟩,⟨⟨(R u16 Z566 16),(R Z4208 u79 79),Z7633,(R u16 Z566 16)⟩,⟨Z1362,Z5096,Z1362,Z1362⟩,⟨(R u124 Z2284 124),(R Z5718 u102 102),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3260,Z6708,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z793 16),Z4428,Z7740,(R u16 Z793 16)⟩,⟨(R u93 Z1490 93),(R (R Z5217 u79 79) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),Z6006,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3472,Z6872,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z6878,(R u1 Z8 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4450 u112 112),Z7753,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1495 93),(R Z5224 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),Z6016,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z139,Z3733,Z7284,Z139⟩,⟨(R u93 Z1077 93),(R Z4659 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5433 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6256,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z455,Z4074,Z7526,Z455⟩,⟨Z1203,Z4985,Z1203,Z1203⟩,⟨(R u109 Z2128 109),(R (R Z5554 u102 102) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3029 124),Z6482,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4214 u79 79) u100 100),Z7639,(R u16 Z572 16)⟩,⟨Z1375,Z5103,Z1375,Z1375⟩,⟨(R u45 Z2302 45),Z5732,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u62 Z3267 62),Z6757,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,Z7021,(R u65 Z29 65)⟩,⟨Z926,(R Z4498 u120 120),Z7791,Z926⟩,⟨(R u93 Z1528 93),(R Z5246 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),Z6074,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3774,Z7339,Z267⟩,⟨Z1121,Z4906,Z1121,Z1121⟩,⟨(R Z1787 u39 39),(R Z5459 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2829 103),Z6364,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z488,(R Z4106 u120 120),Z7560,Z488⟩,⟨(R u29 Z1260 29),(R Z5007 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2178,Z5602,Z2178,Z2178⟩,⟨(R u124 Z3082 124),Z6534,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z594,(R (R Z4239 u79 79) u120 120),Z7667,Z594⟩,⟨Z1406,Z5127,Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R Z5773 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,Z6803,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7139,(R u65 Z62 65)⟩,⟨(R Z984 u84 84),(R Z4536 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1580 93),(R (R (R Z5268 u79 79) u100 100) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),Z6134,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,Z3854,Z7378,Z317⟩,⟨Z1146,(R (R Z4927 u79 79) u100 100),Z1146,Z1146⟩,⟨Z1834,(R Z5494 u112 112),Z1834,Z1834⟩,⟨(R Z2864 u40 40),Z6404,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z508,Z4147,Z7584,Z508⟩,⟨Z1317,(R Z5038 u120 120),Z1317,Z1317⟩,⟨Z2224,(R Z5646 u112 112),Z2224,Z2224⟩,⟨(R u124 Z3098 124),Z6576,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4334 u102 102),Z7688,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1427 20),(R Z5151 u100 100),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2382,(R Z5849 u120 120),Z2382,Z2382⟩,⟨Z3373,Z6823,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,Z7232,(R u1 Z99 1)⟩,⟨(R u20 Z1002 20),(R Z4599 u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1643,(R (R Z5299 u79 79) u120 120),Z1643,Z1643⟩,⟨(R u49 Z2693 49),Z6194,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3883,Z7505,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1173,Z4965,Z1173,Z1173⟩,⟨(R Z1948 u40 40),Z5526,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2975 124),Z6448,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z546,Z4188,Z7613,Z546⟩,⟨Z1348,(R Z5067 u79 79),Z1348,Z1348⟩,⟨Z2253,(R Z5694 u120 120),Z2253,Z2253⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6664,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z741,Z4396,Z7723,Z741⟩,⟨(R u29 Z1471 29),(R (R Z5183 u112 112) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2506 113),Z5980,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,Z6847,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,Z6961,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4455 u120 120),Z7761,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),(R Z5229 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),Z6024,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3739,Z7309,(R Z163 u8 8)⟩,⟨Z1095,Z4691,Z1095,Z1095⟩,⟨Z1726,(R Z5438 u112 112),Z1726,Z1726⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6272,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z469,Z4079,Z7533,Z469⟩,⟨Z1210,Z4991,Z1210,Z1210⟩,⟨Z2150,(R Z5568 u120 120),Z2150,Z2150⟩,⟨(R u124 Z3033 124),Z6494,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4219 u79 79) u102 102),Z7643,(R u16 Z576 16)⟩,⟨Z1383,Z5108,Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5738 u112 112),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3274,Z6770,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7094,(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R Z4515 u100 100),Z7820,(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5251 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),Z6086,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z271 u8 8),Z3820,Z7346,(R Z271 u8 8)⟩,⟨Z1132,Z4910,Z1132,Z1132⟩,⟨(R u103 Z1808 103),(R (R Z5468 u100 100) u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2833 103),Z6376,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z496,(R Z4122 u79 79),Z7568,Z496⟩,⟨(R u93 Z1281 93),(R Z5014 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2186,(R (R Z5613 u100 100) u120 120),Z2186,Z2186⟩,⟨(R u124 Z3086 124),Z6546,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z601,(R Z4251 u79 79),Z7671,Z601⟩,⟨Z1410,(R Z5133 u112 112),Z1410,Z1410⟩,⟨(R u45 Z2330 45),(R (R Z5785 u100 100) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,Z6808,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7165,(R u65 Z66 65)⟩,⟨(R u20 Z990 20),Z4551,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1592 93),(R (R (R Z5273 u79 79) u100 100) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),Z6148,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3866,Z7384,(R (R Z325 u8 8) u39 39)⟩,⟨Z1151,(R (R Z4932 u79 79) u112 112),Z1151,Z1151⟩,⟨(R u45 Z1880 45),(R Z5505 u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2908 49),Z6412,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z512,Z4163,Z7588,Z512⟩,⟨Z1327,Z5046,Z1327,Z1327⟩,⟨Z2237,Z5656,Z2237,Z2237⟩,⟨(R u124 Z3102 124),Z6600,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4350 u112 112),Z7694,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1443 124),(R Z5158 u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2394 45),(R (R Z5865 u112 112) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3382,Z6829,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,Z7241,(R u1 Z103 1)⟩,⟨(R u20 Z1006 20),(R (R Z4605 u102 102) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1654,(R (R Z5309 u79 79) u120 120),Z1654,Z1654⟩,⟨(R u113 Z2714 113),Z6210,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3902,Z7509,(R u104 (R u72 Z395 72) 104)⟩,⟨Z1181,(R Z4969 u100 100),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5533 u102 102),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u124 Z2988 124),Z6456,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z558,(R Z4198 u79 79),Z7618,Z558⟩,⟨Z1354,Z5088,Z1354,Z1354⟩,⟨(R Z2263 u60 60),(R Z5704 u120 120),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3233 u61 61),Z6673,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4404 u112 112),Z7727,(R u16 Z780 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5209 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2510 113),Z5988,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,Z6853,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z6989,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4479 u102 102),Z7766,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5235 u79 79),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2549 113),Z6046,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,Z7327,(R u1 Z195 1)⟩,⟨Z1108,(R (R Z4696 u112 112) u120 120),Z1108,Z1108⟩,⟨Z1736,(R Z5444 u100 100),Z1736,Z1736⟩,⟨Z2792,Z6292,Z2792,Z2792⟩⟩,⟨⟨Z476,(R Z4088 u102 102),Z7546,Z476⟩,⟨(R u20 Z1219 20),Z4996,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2157,(R (R Z5577 u112 112) u120 120),Z2157,Z2157⟩,⟨Z3038,Z6506,Z3038,Z3038⟩⟩,⟨⟨Z580,(R Z4229 u79 79),Z7649,Z580⟩,⟨Z1388,Z5114,Z1388,Z1388⟩,⟨(R u109 Z2316 109),(R Z5746 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3284,Z6778,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7111,(R u1 Z38 1)⟩,⟨Z934,(R Z4520 u102 102),Z7831,Z934⟩,⟨(R u29 Z1556 29),(R Z5257 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),Z6102,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z3827,Z7352,Z281⟩,⟨Z1137,(R Z4916 u112 112),Z1137,Z1137⟩,⟨Z1820,(R Z5475 u102 102),Z1820,Z1820⟩,⟨Z2844,Z6382,Z2844,Z2844⟩⟩,⟨⟨Z500,Z4131,Z7574,Z500⟩,⟨(R u93 Z1293 93),(R Z5020 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z5621 u102 102) u120 120),Z2197,Z2197⟩,⟨(R u124 Z3090 124),Z6554,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z611,Z4318,Z7677,Z611⟩,⟨Z1414,(R Z5139 u102 102),Z1414,Z1414⟩,⟨(R u45 Z2334 45),(R (R Z5803 u102 102) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,Z6813,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7203,(R u65 Z70 65)⟩,⟨(R u20 Z994 20),(R Z4567 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u16 Z1618 16),(R (R (R Z5280 u79 79) u102 102) u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2626,Z6164,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z332 72),Z3875,Z7490,(R u72 Z332 72)⟩,⟨Z1158,Z4953,Z1158,Z1158⟩,⟨(R u109 Z1917 109),(R Z5512 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2942,Z6424,Z2942,Z2942⟩⟩,⟨⟨Z524,(R Z4170 u112 112),Z7594,Z524⟩,⟨Z1332,(R Z5058 u79 79),Z1332,Z1332⟩,⟨Z2241,(R (R Z5667 u100 100) u112 112),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6638,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,(R Z4355 u120 120),Z7702,Z696⟩,⟨Z1451,(R Z5164 u102 102),Z1451,Z1451⟩,⟨(R u109 Z2420 109),Z5960,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3403,Z6834,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,Z7247,(R u65 Z117 65)⟩,⟨Z1042,(R Z4620 u102 102),Z1042,Z1042⟩,⟨(R Z1658 u80 80),(R Z5421 u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u62 Z2736 62),Z6222,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4055 u79 79),Z7515,(R u1 Z408 1)⟩,⟨Z1195,(R Z4974 u112 112),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5538 u120 120),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z3012,Z6468,Z3012,Z3012⟩⟩,⟨⟨(R Z563 u79 79),(R Z4203 u79 79),Z7625,(R Z563 u79 79)⟩,⟨Z1358,(R Z5092 u100 100),Z1358,Z1358⟩,⟨(R u124 Z2271 124),(R (R Z5712 u100 100) u112 112),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3246,Z6688,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z787 16),Z4423,Z7735,(R u16 Z787 16)⟩,⟨(R u93 Z1487 93),(R (R Z5213 u79 79) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z5996,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z6866,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6995,(R u65 Z25 65)⟩,⟨(R u20 Z897 20),Z4492,Z7781,(R u20 Z897 20)⟩,⟨(R u29 Z1508 29),(R Z5240 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),Z6058,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z7334,(R u65 Z226 65)⟩,⟨Z1117,(R Z4708 u112 112),Z1117,Z1117⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5454 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2805,Z6356,Z2805,Z2805⟩⟩,⟨⟨Z481,(R Z4101 u112 112),Z7552,Z481⟩,⟨(R u72 Z1241 72),(R Z5002 u100 100),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2164,(R Z5594 u120 120),Z2164,Z2164⟩,⟨Z3051,Z6514,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4235 u79 79) u112 112),Z7655,(R u16 Z584 16)⟩,⟨Z1395,Z5120,Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R (R Z5760 u100 100) u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,Z6796,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7128,(R u1 Z42 1)⟩,⟨Z979,Z4532,Z7846,Z979⟩,⟨(R u29 Z1566 29),(R Z5262 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),Z6124,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3848,Z7359,Z290⟩,⟨Z1142,(R Z4923 u79 79),Z1142,Z1142⟩,⟨Z1827,Z5488,Z1827,Z1827⟩,⟨Z2855,Z6398,Z2855,Z2855⟩⟩,⟨⟨Z504,Z4138,Z7578,Z504⟩,⟨Z1310,(R (R Z5025 u102 102) u120 120),Z1310,Z1310⟩,⟨Z2210,Z5637,Z2210,Z2210⟩,⟨(R u124 Z3094 124),Z6562,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z615,Z4326,Z7681,Z615⟩,⟨Z1419,(R Z5144 u120 120),Z1419,Z1419⟩,⟨(R u45 Z2338 45),(R Z5838 u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3352,Z6818,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,Z7220,(R u1 Z89 1)⟩,⟨(R u20 Z998 20),(R (R Z4576 u100 100) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u16 Z1626 16),(R (R Z5293 u79 79) u112 112),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2649 u60 60),Z6186,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3879,Z7500,(R u103 Z345 103)⟩,⟨Z1169,(R Z4957 u102 102),Z1169,Z1169⟩,⟨Z1943,(R Z5517 u120 120),Z1943,Z1943⟩,⟨(R u62 Z2963 62),Z6434,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z536,(R Z4174 u120 120),Z7600,Z536⟩,⟨Z1341,(R Z5062 u79 79),Z1341,Z1341⟩,⟨Z2246,(R (R Z5676 u102 102) u120 120),Z2246,Z2246⟩,⟨(R u62 Z3176 62),Z6656,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4368,Z7715,(R Z720 u80 80)⟩,⟨(R Z1460 u84 84),Z5177,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2456 u40 40),Z5968,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3420,Z6841,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z7259,(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),(R Z4654 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5426 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z6242,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z4064,Z7521,(R u65 Z434 65)⟩,⟨Z1199,Z4980,Z1199,Z1199⟩,⟨(R u109 Z2110 109),(R (R Z5546 u100 100) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3020 u60 60),Z6474,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z567,(R Z4209 u79 79),Z7634,Z567⟩,⟨Z1364,(R Z5097 u112 112),Z1364,Z1364⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z5719 u102 102),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3261,Z6712,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z796 16),(R Z4431 u100 100),Z7748,(R u16 Z796 16)⟩,⟨(R u93 Z1491 93),(R (R Z5218 u79 79) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3473,Z6873,Z3473,Z3473⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38468 ok38468)
