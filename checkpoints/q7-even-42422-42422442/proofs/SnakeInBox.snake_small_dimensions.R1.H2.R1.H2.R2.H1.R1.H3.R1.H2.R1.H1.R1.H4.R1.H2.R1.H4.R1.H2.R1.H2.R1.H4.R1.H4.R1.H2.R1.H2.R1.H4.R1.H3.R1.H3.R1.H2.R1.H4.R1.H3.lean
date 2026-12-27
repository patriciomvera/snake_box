import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s10134 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14832804045) (lf 117654187327528) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 68726792233005) (lf 1135019264605814860) (lf 1269899)) (node (lf 135252212596886) (lf 3375389) (lf 90163711868940) (lf 135252212596886)) (node (lf 16040681671) (lf 7516979235) (lf 16040681671) (lf 16040681671))) (node (node (lf 13221666949) (lf 1876163) (lf 117654187327532) (lf 13221666949)) (node (lf 30239724216359) (lf 139104664330421) (lf 1144052852273938528) (lf 30239724216359)) (node (lf 1466523) (lf 3408175) (lf 7969876227838769135638) (lf 1466523)) (node (lf 64327403610133) (lf 6442827804) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 1215997189164187654) (lf 15638241445) (lf 138546787385390) (lf 1215997189164187654)) (node (lf 57728185999397) (lf 7047159865) (lf 129752774836238) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 3457357) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076798001593970114710) (lf 139646433361948) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 117657878806662) (lf 16577847527) (lf 900819988549009462) (lf 117657878806662)) (node (lf 93091568025198314593337364) (lf 1040497) (lf 127553751547960) (lf 93091568025198314593337364)) (node (lf 57729796874249) (lf 10939072540) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056413) (lf 117654187327518) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1597573) (lf 8523620447) (lf 139646433230888) (lf 1597573)) (node (lf 10478164998020038606860) (lf 1957999) (lf 116555749523540) (lf 10478164998020038606860)) (node (lf 3825655849) (lf 3359007) (lf 7969669061156398088212) (lf 3825655849)) (node (lf 15973728458) (lf 138549404860512) (lf 15973728458) (lf 15973728458))) (node (node (lf 4764803079) (lf 1892547) (lf 139646433230892) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 140204310421687) (lf 90170355646472) (lf 88859811120682653817520134)) (node (lf 4094009373) (lf 3424565) (lf 882795692287361060) (lf 4094009373)) (node (lf 134704470204565) (lf 100063074762780) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 5704491029) (lf 16443547845) (lf 819754094670823476) (lf 5704491029)) (node (lf 11068316684945203691532) (lf 139105000128748) (lf 747687708499165220) (lf 11068316684945203691532)) (node (lf 117111747289221) (lf 3424599) (lf 117111747289221) (lf 117111747289221)) (node (lf 729175) (lf 7516553246) (lf 729175) (lf 729175))) (node (node (lf 3825393685) (lf 16577781927) (lf 9371900852629469298742) (lf 3825393685)) (node (lf 134152566751380) (lf 1024097) (lf 129752774836304) (lf 134152566751380)) (node (lf 1679563) (lf 98966985670696) (lf 1679563) (lf 1679563)) (node (lf 1826971) (lf 138546787385374) (lf 1826971) (lf 1826971)))) (node (node (node (lf 1335443) (lf 1827031) (lf 98963563118636) (lf 1335443)) (node (lf 1351843) (lf 16577896691) (lf 1144030862041284692) (lf 1351843)) (node (lf 466997) (lf 3490079) (lf 747678905762365460) (lf 466997)) (node (lf 1513271053890756684) (lf 139648916504688) (lf 1513271053890756684) (lf 1513271053890756684))) (node (node (lf 13355901063) (lf 1925283) (lf 98963563118638) (lf 13355901063)) (node (lf 1035927981061849222) (lf 135805189939383) (lf 108862053597192) (lf 1035927981061849222)) (node (lf 8523341871) (lf 3473719) (lf 1098968476817162276) (lf 8523341871)) (node (lf 1761367) (lf 1144026463994478620) (lf 1761367) (lf 1761367))) (node (node (lf 116558232961156) (lf 7449927719) (lf 9298113875234985246772) (lf 116558232961156)) (node (lf 11142328850567594852390) (lf 8523800687) (lf 1062939682415673380) (lf 11142328850567594852390)) (node (lf 12027736542807803314182) (lf 3514795) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 14564376788) (lf 98963563118622) (lf 14564376788) (lf 14564376788))) (node (node (lf 5972860937) (lf 128108541542600) (lf 1135007169977909302) (lf 5972860937)) (node (lf 93696104730989123407855654) (lf 3449251) (lf 1071986464089030764) (lf 93696104730989123407855654)) (node (lf 42336231399437) (lf 10939662380) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224371956932425629850) (lf 6442811432) (lf 9224371956932425629850) (lf 9224371956932425629850)))) (node (node (node (lf 872488965) (lf 843877) (lf 1144014369366392876) (lf 872488965)) (node (lf 1351717) (lf 139104664576213) (lf 1135024762163953750) (lf 1351717)) (node (lf 1007677) (lf 3391789) (lf 738672807629848598) (lf 1007677)) (node (lf 14430150867) (lf 7516438556) (lf 14430150867) (lf 14430150867))) (node (node (lf 24740957888523) (lf 7852564549) (lf 112157702848558) (lf 24740957888523)) (node (lf 31338833174537) (lf 974937) (lf 130852286480392) (lf 31338833174537)) (node (lf 1614019) (lf 3195205) (lf 1614019) (lf 1614019)) (node (lf 135804250415303) (lf 7516979228) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 3691241495) (lf 16040927463) (lf 1135006070466150452) (lf 3691241495)) (node (lf 12282405043) (lf 1148555360443678942) (lf 1044926383417786406) (lf 12282405043)) (node (lf 40136939708425) (lf 3187075) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007699) (lf 112156629106718) (lf 1007699) (lf 1007699))) (node (node (lf 1261056277933621256) (lf 1941613) (lf 954875278705459276) (lf 1261056277933621256)) (node (lf 135801968418983) (lf 3244303) (lf 972859988789870600) (lf 135801968418983)) (node (lf 120960038027460) (lf 107214598307894) (lf 120960038027460) (lf 120960038027460)) (node (lf 6510321693) (lf 98962489376808) (lf 6510321693) (lf 6510321693))))) (node (node (node (node (lf 1106053) (lf 16980353237) (lf 117655261069352) (lf 1106053)) (node (lf 10478020865789331144716) (lf 139104127639757) (lf 1144026463994773580) (lf 10478020865789331144716)) (node (lf 31339772813353) (lf 3391773) (lf 90163711868942) (lf 31339772813353)) (node (lf 130856783528134) (lf 10939662432) (lf 130856783528134) (lf 130856783528134))) (node (node (lf 13221798021) (lf 1876131) (lf 117655261069356) (lf 13221798021)) (node (lf 25841275035655) (lf 2023543) (lf 1144052852273938544) (lf 25841275035655)) (node (lf 137450900242586) (lf 3457327) (lf 9076770944255903072278) (lf 137450900242586)) (node (lf 102762089264516544363790356) (lf 7516569628) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 10134659219) (lf 16443613413) (lf 139646433230894) (lf 10134659219)) (node (lf 57727112224777) (lf 2072827) (lf 85222083723284) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 3244369) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 5973401685) (lf 112155286634526) (lf 5973401685) (lf 5973401685))) (node (node (lf 117659959222418) (lf 16040911047) (lf 9371846809433940754486) (lf 117659959222418)) (node (lf 93091568025198314593222676) (lf 1040481) (lf 129752774836280) (lf 93091568025198314593222676)) (node (lf 128106595147973) (lf 13087014940) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810587) (lf 117655261069342) (lf 1810587) (lf 1810587)))) (node (node (node (lf 1204359) (lf 6510338079) (lf 138546787516456) (lf 1204359)) (node (lf 10551960982613777399830) (lf 17114718443) (lf 1135023662652194900) (lf 10551960982613777399830)) (node (lf 466999) (lf 3408159) (lf 738671706507608084) (lf 466999)) (node (lf 15973728454) (lf 138551552344160) (lf 15973728454) (lf 15973728454))) (node (node (lf 2617434119) (lf 1892515) (lf 138546787516460) (lf 2617434119)) (node (lf 100066766635142) (lf 140204310323415) (lf 91269867290632) (lf 100066766635142)) (node (lf 4228309039) (lf 3359031) (lf 891802891542118436) (lf 4228309039)) (node (lf 8117540287063797563540) (lf 1144014369366392860) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 5704687637) (lf 16443547813) (lf 918833286473154612) (lf 5704687637)) (node (lf 11068532865973856059428) (lf 139105000128732) (lf 90170355810340) (lf 11068532865973856059428)) (node (lf 8412670170696942895236) (lf 3359067) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510288981) (lf 6442827806) (lf 6510288981) (lf 6510288981))) (node (node (lf 3825393673) (lf 7584161833) (lf 100063075106870) (lf 3825393673)) (node (lf 1098977826827436180) (lf 8389533793) (lf 1044953871208480856) (lf 1098977826827436180)) (node (lf 15772262603) (lf 100066497314856) (lf 15772262603) (lf 15772262603)) (node (lf 1728715) (lf 139646433230878) (lf 1728715) (lf 1728715)))) (node (node (node (lf 1597587) (lf 17114587351) (lf 100062001020972) (lf 1597587)) (node (lf 1368227) (lf 16577880275) (lf 117655261151318) (lf 1368227)) (node (lf 466985) (lf 3162407) (lf 81369229623316) (lf 466985)) (node (lf 5839167571) (lf 139651063988336) (lf 5839167571) (lf 5839167571))) (node (node (lf 4899282953) (lf 1990851) (lf 100062001020974) (lf 4899282953)) (node (lf 31338833174565) (lf 1144050111280234678) (lf 118757658394632) (lf 31338833174565)) (node (lf 8523341855) (lf 3440955) (lf 1107975676206120996) (lf 8523341855)) (node (lf 65426915254343) (lf 116554675683356) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 116560313360530) (lf 7986798663) (lf 9371900851529957670964) (lf 116560313360530)) (node (lf 3691421747) (lf 140204511772910) (lf 1107975678689460260) (lf 3691421747)) (node (lf 14430052551) (lf 3482023) (lf 14430052551) (lf 14430052551)) (node (lf 14564360392) (lf 100062001020958) (lf 14564360392) (lf 14564360392))) (node (node (lf 5973155849) (lf 16040960235) (lf 109958679756872) (lf 5973155849)) (node (lf 93696104730989123407855638) (lf 3178761) (lf 1108015261108060268) (lf 93696104730989123407855638)) (node (lf 59928820162629) (lf 138549404860460) (lf 59928820162629) (lf 59928820162629)) (node (lf 1810525) (lf 112155286683688) (lf 1810525) (lf 1810525)))) (node (node (node (lf 1409359877) (lf 1892581) (lf 109958679560236) (lf 1409359877)) (node (lf 29140078370853) (lf 139104664576181) (lf 1144031961552912470) (lf 29140078370853)) (node (lf 516147) (lf 3440941) (lf 7969741119849947774998) (lf 516147)) (node (lf 16309215443) (lf 6442778652) (lf 16309215443) (lf 16309215443))) (node (node (lf 24740957888517) (lf 15906709733) (lf 116554675683374) (lf 24740957888517)) (node (lf 57728185999399) (lf 974905) (lf 134150821412872) (lf 57728185999399)) (node (lf 1630403) (lf 3162439) (lf 1630403) (lf 1630403)) (node (lf 119311441649815) (lf 138546787385372) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 5838725143) (lf 16577798375) (lf 1144013269855109172) (lf 5838725143)) (node (lf 1482805) (lf 1040509) (lf 1062940781927301158) (lf 1482805)) (node (lf 44535120453641) (lf 3219847) (lf 44535120453641) (lf 44535120453641)) (node (lf 104576584825608356753915930) (lf 112157702848542) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 237595) (lf 68727060930637) (lf 963882477960216652) (lf 237595)) (node (lf 135801968320663) (lf 3375385) (lf 90165322481672) (lf 135801968320663)) (node (lf 129756131049668) (lf 112161125695564) (lf 129756131049668) (lf 129756131049668)) (node (lf 6241820701) (lf 918834384642424872) (lf 6241820701) (lf 6241820701))))) (node (node (node (node (lf 1204357) (lf 16980353229) (lf 7516979240) (lf 1204357)) (node (lf 10478164980977407000588) (lf 138554371817700) (lf 963886876006727764) (lf 10478164980977407000588)) (node (lf 3825655861) (lf 3440925) (lf 675621311724306452) (lf 3825655861)) (node (lf 14899822790) (lf 7516979267) (lf 14899822790) (lf 14899822790))) (node (node (lf 1105927) (lf 1925351) (lf 7516979244) (lf 1105927)) (node (lf 56628003282983) (lf 7986667575) (lf 85222083428360) (lf 56628003282983)) (node (lf 4094074925) (lf 3195187) (lf 747687703466000420) (lf 4094074925)) (node (lf 119311307415701) (lf 98962489376796) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1220629) (lf 15906676933) (lf 138546787516462) (lf 1220629)) (node (lf 57728185999369) (lf 2089211) (lf 972862741730230294) (lf 57728185999369)) (node (lf 117111747322053) (lf 3391829) (lf 117111747322053) (lf 117111747322053)) (node (lf 5973401685) (lf 6442778654) (lf 5973401685) (lf 5973401685))) (node (node (lf 117659959222406) (lf 16040911015) (lf 918834385984782390) (lf 117659959222406)) (node (lf 99517749035156) (lf 8523751521) (lf 1062957274601717828) (lf 99517749035156)) (node (lf 128107668906183) (lf 10939531294) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827027) (lf 1144031961552699422) (lf 1827027) (lf 1827027)))) (node (node (node (lf 1335431) (lf 6376054815) (lf 100059182383148) (lf 1335431)) (node (lf 319523) (lf 17114718439) (lf 1144030862041153620) (lf 319523)) (node (lf 3825639465) (lf 3440927) (lf 738671708118220820) (lf 3825639465)) (node (lf 53331750395977) (lf 139648916504672) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 4765048839) (lf 1990891) (lf 139646433361964) (lf 4765048839)) (node (lf 126456052375714) (lf 140204310323383) (lf 10402332680) (lf 126456052375714)) (node (lf 4228309023) (lf 3408183) (lf 972867685371740196) (lf 4228309023)) (node (lf 9003002018649834406036) (lf 109958679560220) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 46732801187861) (lf 15369543845) (lf 918833287546896436) (lf 46732801187861)) (node (lf 11068532865973856059404) (lf 139105000063196) (lf 972867689868099620) (lf 11068532865973856059404)) (node (lf 8412670172895966150788) (lf 3375457) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 729173) (lf 7516569630) (lf 729173) (lf 729173))) (node (node (lf 5973155863) (lf 15638249700) (lf 1135007169977778230) (lf 5973155863)) (node (lf 1499191) (lf 925793) (lf 1062968269717995608) (lf 1499191)) (node (lf 1925323) (lf 13087014952) (lf 1925323) (lf 1925323)) (node (lf 1728667) (lf 138546787516446) (lf 1728667) (lf 1728667)))) (node (node (node (lf 7158066364012550996100) (lf 2089183) (lf 100063074762796) (lf 7158066364012550996100)) (node (lf 1400995) (lf 2007157) (lf 1135024762163822678) (lf 1400995)) (node (lf 516157) (lf 3227943) (lf 1044916484390191124) (lf 516157)) (node (lf 7718232147) (lf 1144052854756982908) (lf 7718232147) (lf 7718232147))) (node (node (lf 9740205152082650513412) (lf 1990819) (lf 100063074762798) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 1112522164304265398) (lf 127553751547912) (lf 22542605918217)) (node (lf 565315) (lf 3506491) (lf 1044953867785797688) (lf 565315)) (node (lf 103367511432038939215151126) (lf 116555749425180) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 116560313360516) (lf 7986798631) (lf 963869282746941492) (lf 116560313360516)) (node (lf 3557187603) (lf 140204511772894) (lf 91269867438118) (lf 3557187603)) (node (lf 14430036103) (lf 3252619) (lf 14430036103) (lf 14430036103)) (node (lf 1007709) (lf 100063074762782) (lf 1007709) (lf 1007709))) (node (node (lf 1261056277933637652) (lf 15906726059) (lf 1144024264971518024) (lf 1261056277933637652)) (node (lf 93696104703966975552176150) (lf 3211529) (lf 81369229328392) (lf 93696104703966975552176150)) (node (lf 44535388872717) (lf 98966986031156) (lf 44535388872717) (lf 44535388872717)) (node (lf 6510321741) (lf 6442827816) (lf 6510321741) (lf 6510321741)))) (node (node (node (lf 4630585349) (lf 1925349) (lf 116554675683372) (lf 4630585349)) (node (lf 125356406513826) (lf 139104664461525) (lf 138546787516512) (lf 125356406513826)) (node (lf 94905178124558540946620442) (lf 3457325) (lf 82468741251094) (lf 94905178124558540946620442)) (node (lf 1744981) (lf 6442811420) (lf 1744981) (lf 1744981))) (node (node (lf 42334217805837) (lf 16443580645) (lf 117655261069358) (lf 42334217805837)) (node (lf 57727112241161) (lf 860217) (lf 135250333057032) (lf 57727112241161)) (node (lf 1663171) (lf 3211591) (lf 1663171) (lf 1663171)) (node (lf 135804116066455) (lf 139646433230876) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 5838921751) (lf 15638257863) (lf 1135006070466281524) (lf 5838921751)) (node (lf 64324987297813) (lf 8523849841) (lf 1107976778201088038) (lf 64324987297813)) (node (lf 44535120437257) (lf 3416479) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827037) (lf 116554675683358) (lf 1827037) (lf 1827037))) (node (node (lf 253979) (lf 68727060930605) (lf 1135019264605683788) (lf 253979)) (node (lf 100617260679318) (lf 3408153) (lf 5369167880) (lf 100617260679318)) (node (lf 129757137707210) (lf 1135019267223158860) (lf 129757137707210) (lf 129757137707210)) (node (lf 6241755165) (lf 100062001020968) (lf 6241755165) (lf 6241755165))))) (node (node (node (node (lf 1335429) (lf 6510338135) (lf 138546787385384) (lf 1335429)) (node (lf 10478164998020038606868) (lf 130307833233612) (lf 9371909876321398472788) (lf 10478164998020038606868)) (node (lf 3825655861) (lf 3473693) (lf 675621313334919188) (lf 3825655861)) (node (lf 15973564614) (lf 13087146080) (lf 15973564614) (lf 15973564614))) (node (node (lf 1006706695) (lf 1990887) (lf 138546787385388) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 140204310421719) (lf 85222217662472) (lf 88859811084653856798556166)) (node (lf 4094074909) (lf 3375413) (lf 90165322645540) (lf 4094074909)) (node (lf 134704738771093) (lf 100062001020956) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 3557007381) (lf 15906676901) (lf 139646433361966) (lf 3557007381)) (node (lf 3154485291) (lf 2056427) (lf 1062934734277804054) (lf 3154485291)) (node (lf 125908377247941) (lf 3424597) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288983) (lf 6442811422) (lf 6510288983) (lf 6510288983))) (node (node (lf 1543675913) (lf 16577781959) (lf 918834387058524214) (lf 1543675913)) (node (lf 134152566751396) (lf 1024113) (lf 1062958374113345606) (lf 134152566751396)) (node (lf 128107668906181) (lf 13087014942) (lf 128107668906181) (lf 128107668906181)) (node (lf 1827019) (lf 7516979230) (lf 1827019) (lf 1827019)))) (node (node (node (lf 1597575) (lf 8523603999) (lf 98962489376812) (lf 1597575)) (node (lf 417827) (lf 139654017663206) (lf 1135023662652325972) (lf 417827)) (node (lf 3825639465) (lf 3473695) (lf 8560027921910960783380) (lf 3825639465)) (node (lf 62128917192781) (lf 138549404860528) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 11208417415) (lf 1925315) (lf 98962489376814) (lf 11208417415)) (node (lf 126455045701766) (lf 140204310192311) (lf 107762541953032) (lf 126455045701766)) (node (lf 4228243487) (lf 3424567) (lf 1044925280483409956) (lf 4228243487)) (node (lf 9003002017000365523092) (lf 112157702848540) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 98966046916740) (lf 7047274535) (lf 954862084565925940) (lf 98966046916740)) (node (lf 61026049777679) (lf 1139548161054703836) (lf 1044925283906158628) (lf 61026049777679)) (node (lf 1630279) (lf 3408225) (lf 1630279) (lf 1630279)) (node (lf 794713) (lf 98962489376798) (lf 794713) (lf 794713))) (node (node (lf 3825377289) (lf 128108541542600) (lf 1144014369366736950) (lf 3825377289)) (node (lf 31339772698647) (lf 3227907) (lf 1062977065811017832) (lf 31339772698647)) (node (lf 1679437) (lf 112161125400620) (lf 1679437) (lf 1679437)) (node (lf 1663131) (lf 139646433361950) (lf 1663131) (lf 1663131)))) (node (node (node (lf 1089541) (lf 12986944728738600517712) (lf 1135007169977434156) (lf 1089541)) (node (lf 1466531) (lf 7852433461) (lf 1144031961552781398) (lf 1466531)) (node (lf 499763) (lf 3375405) (lf 8560262109091584475156) (lf 499763)) (node (lf 5839151123) (lf 6442696732) (lf 5839151123) (lf 5839151123))) (node (node (lf 1006739467) (lf 8929278100447367282850) (lf 109958679560238) (lf 1006739467)) (node (lf 57727112241189) (lf 1144050110474928310) (lf 129752774836232) (lf 57727112241189)) (node (lf 581699) (lf 3350935) (lf 581699) (lf 581699)) (node (lf 103367511432038939215052822) (lf 117655261069340) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1237015) (lf 6912794663) (lf 98963563479092) (lf 1237015)) (node (lf 92487031301390908245950482) (lf 140204511707358) (lf 972868789379727398) (lf 92487031301390908245950482)) (node (lf 8486466154191170060422) (lf 3449251) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778315) (lf 109958679560222) (lf 778315) (lf 778315))) (node (node (lf 1261056277933637640) (lf 16040943819) (lf 954875277631717452) (lf 1261056277933637640)) (node (lf 93696104730989123407757334) (lf 3326217) (lf 82468740972552) (lf 93696104730989123407757334)) (node (lf 100344827939109294114947084) (lf 107214464090164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389402717) (lf 7516569640) (lf 8389402717) (lf 8389402717)))) (node (node (node (lf 11074183301) (lf 1990885) (lf 116555749425196) (lf 11074183301)) (node (lf 125355399856260) (lf 139104664461493) (lf 139646433362016) (lf 125355399856260)) (node (lf 1466539) (lf 3359023) (lf 972859988790149142) (lf 1466539)) (node (lf 48933972254741) (lf 100059182383132) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 25840603750407) (lf 15638241477) (lf 7516979246) (lf 25840603750407)) (node (lf 31338833158153) (lf 729145) (lf 129752774836236) (lf 31338833158153)) (node (lf 1728707) (lf 3342663) (lf 1728707) (lf 1728707)) (node (lf 9076798002144061571270) (lf 138546787516444) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 100065692762246) (lf 15638257831) (lf 1144013269855240244) (lf 100065692762246)) (node (lf 93089501971846011145191444) (lf 8523849825) (lf 118757658394680) (lf 93089501971846011145191444)) (node (lf 48933703852041) (lf 3383707) (lf 48933703852041) (lf 48933703852041)) (node (lf 1810635) (lf 116555749425182) (lf 1810635) (lf 1810635))) (node (node (lf 1269907) (lf 62129722466349) (lf 1144026463994642508) (lf 1269907)) (node (lf 135252212596902) (lf 3424537) (lf 972859988789870604) (lf 135252212596902)) (node (lf 129757137707204) (lf 116561319559252) (lf 129757137707204) (lf 129757137707204)) (node (lf 8389369885) (lf 954875276826345512) (lf 8389369885) (lf 8389369885))))))
set_option maxRecDepth 524288 in
private def p10134 : Prog := (q (q (ReplayFast.packedGroup 6 0x6e42534029803a12b403684b2804f009c01a801f0459009e00e84b3047607a40f1812103da1294013802309520bdc01480eb097606b40d080dd089e02bc0ab845305ba1142014c1ef03d2077c0c14023804608b2013c4a5003a12cc0f181ed035612bc0cf84b3047607a40f682f7097a09b40f2825d09720b6425881bf03660b44243402580320094013802b006d009e256802d0969009600e822d003e009425684b5058212ca012c02509d601cc2704025818a130c03884de803b07bc0f18029048e08b40118179003a0094018401d803a009a018c031096a12ac05d84ac804b07bc014822d000607a4012402983de07a401a8041095a00b401484b4808300d40f781e9008200a401b4041806a07bc0f4802b005300a40b28184806b010425484ab016612b2018c0310069010602080bf01721322020c4d5016a132a01bc4e10186132a015c0c5005500d627080bd09a900c606280b909b100b606080c5095100ae25a80bf099d00a612f826e804f08ec1434019803213a2012c1db0311006625f84c1096e07bc0f4818909c600640ed802f00d6131a00cc4db003202e42714019804a00d41ac8018804b056c0b0815d09ce13bc13884e4803300dc01384db008213c400c84c703de078c0be8121006a0bcc2a9802d09ce098c012802b09de03f412983fb02ea1392012c0ef09c5006626d8019004e062c014803505ea0bcc29f8553005a139c0128313015203b401840258432093c12a84ef09e600940b1813509c900a60ad816102be139c277802909d900c6179855300fe00b4273803100bd010606782510081062e26d81ef03d2062c05a84d1048205040c4418b89b602f4277418383ca060a0b8c171031509be11d826e858f097c13640a78406029a044c03d011109de163827703e10b260fc81d685370a6c14f8236857f09e42a040998132032a04ec2690139049610982d681c7049404d810f01c508b6123809e844f089c11642bd842a0b5a048c24701210a4606380cc84cf069c18d426584ca0272078c0a101e10966191833083af011c043417783ae05da12bc24b0121093618182fc848b0f2401e8398847f0934011814c8473085405740358032009c01a41eb81b204020efc25d02c60c520dcc02f0a9106660cc81b882ff08442a2417b82f6077c0bf40ad84d202b20f3c1e903de06120d4c1a90299079612c833a83bb091407d413582ea04d2046c1e503d60612020c04105f202320edc265015906f60ee81df0309029e161854e810f01ec043408980f60222041c07b0105021603d8084811701f4045408d811a029a0ddc3530681069e1ab832883170d7c0c541a586be0caa0cec3550685035e1ad80d683170d2c0ed411d866a04720c3c3330239035e19280d680030bbc000402d805a095a0acc2c3052102be16282d4815b024c057409d812602b2048c0910139027e048809e8157024c055414d827205320abc2c30595050e16182c8826f04ec0ab412385860b3a012c267004903ee0b4817c81630d741a240a9811a02a200bc527057a005a014c0310375009609d8031037a055a00bc527002e13ec01284fb0a4e14bc0a18016804b00c407d401b830e079c0c540178a4e005c15f852c802f13ec2958527002e14bc0ac8529004a08fc00d402580de143200dc1a50161005e00d801709f600c401440178036005c297401d844a09b200bc5270a5613ec0ce8527004a000c014802f0a4a01bc28680b9002e04dc01a82f506b60ce42a681230039006e00d84fa829704e40a54123834a069c09185288377097409d8165037506e610881f0824708e429840f981f2048a00dc52f0372006a19dc23b04d90cde11d82f784b609b2138c25d04a7058c11f82708373149c05c85490a4902c609c80b0803714bc00d85270287050c0cec0730a59059e181830a8287097409d816502ae06e429982bb0a4d006e2958337003614ba07dc06b0a3102c601081668037005c00d853304a60cea00ec19d034a050c294401b8036149400e80298a3201ac293401d84be024c07d80b0803700a400b82f70069005e00b801d0036143429481a5027208fc0b3c16702950cde29682bf0a4d0bde17b8337067e095a116c22d051d074e0e9815303a10c5611e82708057023401542f9862a0d5417c41bb8376055a032c00300c100ae127802b0151018e032800b00c514ee0b48184863b0d4c18e40438086018210ec21b043a0a3a15bc2450a750ace1598227056d0cbe1ab832e867700a419d425784ae054609b81508aab0364091435986260bca19dc13702a200d419d835905e50d1e1ab8346828309641364135826a05022a9c359067515460f181ef02f1153e15082ca8a9b010c028454b858a084c15782d4853b01f4096805901150a6614e8299046d06d60da82f106190b3617382db093d0a4610282cc80ab0b0c16582cd0522090c11b405380a6001402a42ff86ae0bfa2a4c09304be02ba2a3c20102f903fe06c80fe85b30b1416c454382d205e2184c54306110b5e16282d68a8b05a40c4454386be0d322a0c2c3059914fe1ad833886930c0c1a7431986ba0c62178c2f1069114f6194835706090b4e16282d28a7709cc1424095812a025c091430386ba0c0a29cc13d027e07c229bc07b03fe021a189c35906250c8e1a98322863f0d7c18f435186be0c22188c3510621) (ReplayFast.packedGroup 6 0x1502035c0c502f6006603580730032024a039c0ab046208ac1118235071a01cc1c440c58462088c14382310446150c1028284815702ac1ca82e5071d02ae17582df072102060f081e3012901fe09680aa809707ec025405d8216017200ac02503ce020403f8155002a05242a840c3842602a405740bd8426028a05dc20b053902ae02c80aa812f073403e4093858a0252039c2dd00e501ae035837306e209ec1b7406b80d60e3c13f837c80d70a0413e837a80d3024c04b80fc809f0044003804f06c20da41b58047020a130a033c06709ee1474037850680cf019c27a806b0a25019e034806709f902de10881530a7502ae0e180f481530aac1538064814b050404540a3815e015416b409180b6035a047c28d0516019202ac2610a8209cc02a408984e6098c0324031841600c410b4087842a05b414581888013002406e408580120a6a02ac00900a901960048236802b002400a405f815a0404055404b80920212002c00500c90026004804b057a017a03cc12901d5017e176805e80a7072c029404b8096085409d813d0309017e1718392809708a4117828e802f04a400b401383f2004a021c0eb009201e2009c2170692010a007c12f00950026000836d0112004c00480510226021c009800f011e0de41b3805f00b21412047c00901b2027a044c08f014e0e2a043c363008a021c023837701120e2c047c22f0452088411982e700e5022609c813f0542080c0d7408780920dfa029c04900a5020e10981f080fb012409a80ea80ef002c0af4053810a0d2410b404b8082059c0144043824e0b2201dc2090416081c1f2402f805e010a010c021011100e611e824101cd00de028809e80630c24045402b858a155200bc03d04fe00c2000c001002e115c20783a5079e10bc09783f906ea0ddc10a82d7051a0a2c14480af025200ac22480a1007e0c8418c82e708b202f402a8291040a00f4225402b815e0a8c16b828901da152c22a820d018e04a403e812f07f2060c02d81c9005200ac187830d062207640cb819506460bfc178811d006e00fc03b81b7067a028c052803302a1005e000821505ae0a2c146808f010602bc1518087021a027400b8039007605e201cc0af058a00e404880c5012a02ec1018053009602da01dc12f05ce0eec236803b084d021e08683c507360ff41fa81650256021a04dc12f0051023e000821505ae0a2c1468083015e023c2a582c50306005c05480390122031404a80bb0406014c02581d104d6143c28b809b0842070c20e40a9834204bc0bc401786ca0d9c1cb83c705ce026c1f4826b008e0244062801700a6143a047c54b078a0e6c1fa8401025e0f140c1819e81070ee4000843f042a0f9c0978405015e0a8c041846b0206034c078832d034a0c0c07081608107000421f83e7025e10142a5810f0926016c01480e902c500fe06380d08077026c06380d301bd00060be8183000100e60f182bf0039005e101829902ad0006000849f088610241de8429018e049c04d8047002e1284041803d08fe08140ac815704f20a54065826701c5005e054808f0a6d00061708381070a0ee41f380c3087e109409980c701be035408d80910a02005c281803d007200ec01f8191033a0002079c1cd00ea0bec17e81a5060603cc08b80ea810f034c04381a501c1068617383bb092a067e02381998392016c0a08028809b0a5c02640e186020c9c0938047008203840f9829502ad062e1808351053905961738406821b04340b24183822604441fc417985ce1102036c53900da07c205bc5110a2a02dc28540c5818a08f411d81428097011c02540c3880a026c212409184ae02440a1408781a60414061404d824e013404341638926011c0bc405d8392017206fc047024e01ec0b180df03aa060a0b1c127008e058c0204161824e062c24e404b80960eca026c04d02c1062e0238536830f016c03a40318522023c0184183834e061a0bec45705c2116a041c1290106127a05ec27904fe05642254083808e020c183831d017904d609a830482f3072403a4087824e07ec026808682cb0fe408283fc82c70c140d380de821b0424086844882c314f4070415f80060142091c01f024505762a6809e82b70a84101812282370b3408d84a081d30bfc18640e584860a1204fc0e501d2027a0a0c30d026b0bfc03a40e981ca092c074413185c20faa090c2e10851035e10681c501ad047e235854b0925007e0738247003d033604780cc82370b8424e40dd81ba0af207bc12f02620faa07ac2a501df064c106802a81bb0a2c06e4079849a01e2075c1fb0092021a06ec28d0535035e0c9802a819f036407e40c584da050412d82d2813b099404e82d28187016407940c1841e0a7205fc2af05b102f6066827904fe056423f40bb8a720152059c153003502a613e80c70195023e18e830680bb017403a4089823e039a00fc0e701d2007c04f407387060e1c11b4071843e086c15a406d852608da016c1690059010609381d6806f023c06b4035825200c2010c249004100c60fe8088805b07740bc402b836a022a014c20d00b6022a013c0f7023603d2010c0210351009610081690331008e0f480ae803b006400e8025004e00a419b8023005600b415c84dc805b02d415c84d28057135c05a84cc804708ec011833b044a1544143402984760b1a013c0270052)) (q (ReplayFast.packedGroup 6 0x5c01e8047087501462328477008f01640858096806f0e9c1d0839b00b2011a004c0730016000410a82bd001202bc145814300e20a1a005c00101b2152c01a807b019e07ac056800b000600da01fc05b039200fa027c0a7091100b6108817f0a76018407d4023842608140b48545010e00b402a804f0336008c040404b87a601741f0402784b2009a01ec413002e10ca018c02500760104003807703f201340e3808900b600f4031803100ce029c0e881c70112016c0fc803100ce029c28f809d09f2146c05c804b07f500f60128007009a0104044805b038e01dc0fc803d00ce029c0e8807b03d6033c28f84f9015a01bc005800300a2142201ec05b001e00f401f404d85da11ea025c3c300fe0ffa023c0e104b2023a020c00701e900fe0658040806300c4020403d82260fca01dc007009900d610182a1024500c602381110269008617180d480270b8c04540078076014c012802105da07d41cc83c907c6034412280130252071c1838305063a0d1c10a8007079a0f7c0c98049034605cc148402185da009401e803100b6071c10580d3007e029c0e88021012a0c2c18180d7006a01fc0324021814e0b1403d84f903d6033c27f84c50a3e01bc07c81750a120084290403f816e03741808351005204bc08983f68063016c0e3820b03ea00c408a812f014a07d410b834f060603340758035014e019201ec02505da0edc21181cf006a00f40948301060e0c7c18e8215057a001c21e82890806121409780c7007e044c02180b50191004e1cc81c7040e07d410b8013069a0d3c1e883030162029c02540d3842a001c05780a501a60ed205bc0dd06020c141a882ff005202dc09780470861037602d81c703ea010410a8007015e10c422780d3854604bc0774053804a014c04940cd83ea085c1a78303002600d4208405381d2028c029818f017a04bc014830b060600d4061c2e9077d014e02d81c703ea014c0184095853a00a4097843480a704bc05e403b804a030c01d809500a6063c17183ef078210b401a830106a200a4097844680a707d40668217069e0c0c045803500a503360fa80b300b604cc01840cb808e04d2061c1c70129012e1cc804b07bd01ee031800501b20572025c07b032603ac0258049034604640b840b7838e061a059c2e30185014e171805281430bb4238408f8256028401f4025804a023c055c2ed0871029617683a2811f0094047854b0166073c05581f50416029410b40b381da023c012818d031e02cc21b40ab85da0f32052c34d069e0d44181829d01b9023e012808d85da02fa012c02503e607d40fb808d00d203c2046c02503ea07e417183b080cf0bb4226406585da107a029c2ed08590096076802500a6152c03280770256019c044c2ed07b501de17683ae80cf082c1098007039e0bb402c80a508f10196176846680a70094026c2e305da120a012c067004a0bb41cc402580ce0094076804d031a063c05983d6809b0bb40268213000e01941ef83c901a209140658053060e09e406f404d8426152c00383df07a201341ea4067804a084c076854b000e04bc0338077031a063c05983ac80ef0bb4055808f0751019e012820b0a9603b4033818d031e01dc04480b3083501de059846080cf04bc2a582ed0416073c10b8031069e016418180d6804b0b8c06180ed05c6022c097802501aa029c0e7808d00ce063c069842d016e031c09482bf0199019e0188057019e07ac033807701590236105808d053a0bb4185849101c610b2012c12f04160092045c2ed07810096020830106a2022c02b8025039e004a012c02501a50356176845e811b082c20c80d508d20c040298351031a022c0468462814b042c02480a481db03b407ac2e901e30bb424040cd806a00f406640ed814603142a5820b01d20ba41768471053a0c2c1818035077d03a617482ed0855038e181807881c3042401340df837605da06ec39f006a103206bc3a9006a105206ac3ab006a1062069c18d031e11d2068c3c9006a0e62059c0b700d10186113806080cb019415e408d80ae009605b8024802300440ab40258422054c059808d004a070200dc15303ce006a029c1f5007a014a065c29f0285018610e8060818b0bb417182e90945030e17683ee817f0b8c22340bd85d20bb422240a985d20bb4247408385da0ba42054081858a020a010c23f0041006e10880b70036061404681c101020ac405440b782a606f2055c1cb076902a613b828e8103084c04040a385d20bb41f6406d80da025617682e30935024e17482ed0931023e02c8030805f07ac01780fe8113062c01a406585160192042c2a30471013606981070099020615780bf03020702003c203000d01ce10a806a80db085400340278142009a006c16b001901ae1028007800e028a034c0070179019600380c2802b001c00a4061800e022202ac007011d013e00380a8804b001c02a4019800e01b2004c007001100460038084801b0194003c2310446006414282c3012a001c0398231045607a41478544800f01ac0398223000e0854012814b016e02bc115800d002208d415a806100d1009610a80730a760b0c00c827900d608ac0068145014e04dc012854b003a013a039c0190462088c1434019803203ec0f18205012601ca00cc06b0446001c0a6808104060062040c541003101ae062806b0102) (q (ReplayFast.packedGroup 5 0x5600c8003002600dc002800f0042084c09280af05120a8c013808e800b000c00980590051000e0038003002a0092001c035001e00740898029003204bc06c854b00560664022809f0006001401c4015806a005408880db03fe003c2a5803a801f0b9c16d800e807700a4012803f005500de00380348047001c0114009800e00dc1738018800f001c0044001800e000201bc007088100d6003849c8067001c23e4031800e0eea017c00708d900b6003848a8057001c2494029800e0f9a012c00708ad008e00384268043001c212401f800e101a00ec00708090066003843e802b001c1dc4013800e11aa008c00707d1003e003849e801b1284003c01505da00340098007004207e405f800f016500360118007006602f401b81f9001e028a003c015036200f4003812f0032004406280410362009415182ad0552024405480d90106003413c801f003a039413a802a804b03640f5802f000a027a008c0a7004600ec10281590506004403d80cf04d207aa00cc015007a009406282c5008206c4003812f00520c34178805b038e081c0168201042a05a415e828d051602bc1518071036e00640a781e6805b04bc05480850121009600a81b100c6001c02d81c7014e074401182b30a460aec28f402380e600c2003c0a3000e01cc0594007800e022200ac01502de001a00ac01501260134102806c802b00b400a80250046031200ac211004a01ac2a5801501520ba401980a101760164185830d06060bfc01a402d805a028a00ac2c5002900b6012820500d202ca011c205004600b201ec03d000e02aa01ec0bd00e6023201cc05f019d00de17482ed08b900d60e5804900f201d4085841680670bb4061401b82d208042a382b70a8500360bd8547028e0032004c001001200dc24f8425007200242028001006e127c21280d9006a12240e6811307720f9c094804900fa010c099819900ae00cc249801b08e500e623583b907ce0304185830300f2013a01bc009080a10941dc81290002029c244811307ce025c02c805b023d002e06c803904da0b1c12d80fe80130024090800b001204c2005c2e10012002c000846f00b2042c1de8129012e029c246400b85c2000406c80090886031c07b83bd0252005c23f820500160c0418b8079091a0a840ad80e704f20262005c351005200b424b4009800200241e3839d014e1074024800b082604b402c807f0842084c05782a3021603ca005c0a7078e152c0e8842100f60fc40e4805b0226147a004c0010016029c004839707ba01e4024830505fe012c109806b07b2005c1e540098002002c0048213015e0a8c092828900d6029c01b812900a2) (ReplayFast.packedGroup 2 0x600041738005042a0af40118009000e007c089826b002200c409480170066006c29d802d03a6011c0e68535001600ba002c007001e0b8400640038006004c00e8109003a00a400280030026006400a802b01360c3419782a501c1))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10134 : (runProg 5 (evenMask 217) (s10134,get4 s10134 0) p10134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h96 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1247 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10134 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z2360 109),(R (R Z5403 u84 84) u112 112),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2754,(R Z5812 u120 120),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1409 u92 92) u95 95),Z3451,(R (R Z6948 u70 70) u92 92),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u103 Z2015 103),(R (R Z4693 u112 112) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩⟩,⟨⟨(R u65 Z70 65),(R u113 Z2509 113),(R (R Z5494 u86 86) u112 112),(R u65 Z70 65)⟩,⟨Z941,Z2991,(R Z5868 u112 112),Z941⟩,⟨(R u93 Z1494 93),Z3538,Z7355,(R u93 Z1494 93)⟩,⟨Z2152,(R (R (R Z5110 u78 78) u87 87) u112 112),Z2152,Z2152⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R u113 Z2552 113),(R (R Z5579 u87 87) u112 112),(R (R Z323 u8 8) u39 39)⟩,⟨Z1004,(R u60 Z3072 60),(R Z6150 u71 71),Z1004⟩,⟨Z1735,Z3675,Z1735,Z1735⟩,⟨Z2241,(R (R Z5189 u78 78) u120 120),Z2241,Z2241⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R u113 Z2612 113),(R Z5668 u120 120),(R (R Z560 u76 76) u79 79)⟩,⟨Z1330,(R u64 (R u60 Z3269 60) 64),(R Z6510 u92 92),Z1330⟩,⟨Z1837,(R (R Z4126 u78 78) u84 84),Z1837,Z1837⟩,⟨(R u109 Z2316 109),(R (R Z5298 u79 79) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u45 Z2385 45),(R (R Z5411 u84 84) u112 112),(R u65 Z23 65)⟩,⟨(R Z695 u16 16),Z2787,(R (R Z5843 u112 112) u120 120),(R Z695 u16 16)⟩,⟨(R u12 Z1421 12),Z3460,Z7181,(R u12 Z1421 12)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R Z4702 u112 112),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩⟩,⟨⟨(R u1 Z92 1),(R u113 Z2513 113),(R (R Z5502 u86 86) u112 112),(R u1 Z92 1)⟩,⟨Z960,Z3038,(R Z5974 u68 68),Z960⟩,⟨(R u29 Z1508 29),Z3566,(R Z7523 u104 104),(R u29 Z1508 29)⟩,⟨Z2182,(R (R Z5134 u78 78) u120 120),Z2182,Z2182⟩⟩,⟨⟨(R u12 Z472 12),(R u113 Z2556 113),(R Z5593 u112 112),(R u12 Z472 12)⟩,⟨(R Z1116 u24 24),(R (R Z3206 u94 94) u128 128),Z6350,(R Z1116 u24 24)⟩,⟨Z1756,Z3719,Z1756,Z1756⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R (R Z5218 u79 79) u86 86) u120 120),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩⟩,⟨⟨(R u12 Z568 12),(R u113 Z2616 113),Z5692,(R u12 Z568 12)⟩,⟨(R (R Z1356 u92 92) u94 94),(R u64 (R u60 Z3276 60) 64),(R Z6610 u104 104),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z4262 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u109 Z2321 109),(R (R Z5305 u79 79) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u103 Z2419 103) 109),(R (R Z5439 u86 86) u120 120),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2921 113),(R Z5849 u120 120),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z3465,(R Z7216 u92 92),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z4718 u120 120),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩⟩,⟨⟨(R u65 Z129 65),(R u113 Z2517 113),(R (R Z5517 u87 87) u120 120),(R u65 Z129 65)⟩,⟨(R Z986 u84 84),Z3045,(R Z5994 u68 68),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),Z3577,(R Z7543 u104 104),(R u29 Z1568 29)⟩,⟨Z2189,(R Z5164 u78 78),Z2189,Z2189⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R u49 Z2588 49),Z5636,(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1170 u24 24),(R u64 Z3216 64),Z6382,(R Z1170 u24 24)⟩,⟨(R Z1788 u39 39),Z3763,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R Z5243 u79 79) u120 120),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z2678 u84 84) u124 124),(R Z5703 u120 120),(R u12 Z580 12)⟩,⟨Z1382,Z3333,Z6674,Z1382⟩,⟨Z1931,(R (R Z4354 u86 86) u120 120),Z1931,Z1931⟩,⟨(R u109 Z2328 109),(R (R (R Z5322 u84 84) u86 86) u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u49 Z2490 49),(R Z5453 u86 86),(R u1 Z36 1)⟩,⟨Z883,Z2978,(R Z5858 u120 120),Z883⟩,⟨(R u29 Z1472 29),Z3528,(R Z7312 u104 104),(R u29 Z1472 29)⟩,⟨(R u109 Z2110 109),(R (R (R Z5069 u78 78) u79 79) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z255,(R u49 Z2530 49),(R (R Z5555 u87 87) u120 120),Z255⟩,⟨Z997,(R u64 (R u60 Z3058 60) 64),(R Z6014 u68 68),Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3633,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2223,(R (R (R Z5183 u78 78) u112 112) u120 120),Z2223,Z2223⟩⟩,⟨⟨(R u12 Z518 12),(R u113 Z2602 113),(R Z5645 u112 112),(R u12 Z518 12)⟩,⟨(R u93 Z1281 93),(R Z3263 u95 95),Z6426,(R u93 Z1281 93)⟩,⟨Z1822,Z3866,Z1822,Z1822⟩,⟨(R u45 Z2307 45),(R (R Z5280 u79 79) u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z2734,(R Z5798 u120 120),(R (R u12 Z591 12) u16 16)⟩,⟨Z1401,Z3385,(R Z6772 u68 68),Z1401⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z4496 u112 112),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u45 Z2333 45),(R (R Z5347 u84 84) u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z2361 109),(R (R Z5404 u84 84) u120 120),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z2768,(R Z5813 u120 120),(R Z692 u16 16)⟩,⟨Z1415,Z3452,(R (R Z7084 u71 71) u92 92),Z1415⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z4694 u112 112) u120 120),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩⟩,⟨⟨(R u65 Z71 65),(R u113 Z2510 113),(R (R Z5495 u86 86) u120 120),(R u65 Z71 65)⟩,⟨Z942,Z2999,(R Z5871 u120 120),Z942⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z3540,Z7381,(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨Z2158,(R (R (R Z5111 u78 78) u87 87) u120 120),Z2158,Z2158⟩⟩,⟨⟨(R u65 Z434 65),(R u113 Z2553 113),(R (R Z5580 u87 87) u112 112),(R u65 Z434 65)⟩,⟨Z1005,(R u109 (R u93 Z3141 93) 109),(R Z6190 u92 92),Z1005⟩,⟨Z1736,Z3691,Z1736,Z1736⟩,⟨(R u60 Z2245 60),(R (R Z5199 u79 79) u84 84),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R u113 Z2613 113),Z5671,(R (R Z561 u76 76) u79 79)⟩,⟨Z1333,(R u64 (R u60 Z3270 60) 64),(R Z6514 u92 92),Z1333⟩,⟨Z1847,(R (R Z4172 u78 78) u112 112),Z1847,Z1847⟩,⟨(R u109 Z2317 109),(R (R Z5299 u79 79) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u45 Z2386 45),(R (R Z5413 u84 84) u120 120),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R u103 Z2827 103),(R Z5845 u112 112),(R Z747 u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z3462,(R Z7204 u92 92),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R Z4704 u112 112),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩⟩,⟨⟨(R u1 Z102 1),(R u113 Z2514 113),(R (R Z5504 u86 86) u120 120),(R u1 Z102 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z3042,(R Z5978 u68 68),(R (R Z983 u84 84) u87 87)⟩,⟨(R u29 Z1564 29),Z3572,(R Z7531 u104 104),(R u29 Z1564 29)⟩,⟨Z2184,(R Z5137 u78 78),Z2184,Z2184⟩⟩,⟨⟨(R u12 Z475 12),(R u113 Z2557 113),(R Z5620 u112 112),(R u12 Z475 12)⟩,⟨(R Z1117 u24 24),(R (R Z3207 u94 94) u128 128),(R Z6358 u92 92),(R Z1117 u24 24)⟩,⟨Z1762,Z3733,Z1762,Z1762⟩,⟨(R u12 Z2255 12),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u12 Z2255 12),(R u12 Z2255 12)⟩⟩,⟨⟨(R u12 Z573 12),(R u60 Z2646 60),(R (R Z5698 u112 112) u120 120),(R u12 Z573 12)⟩,⟨(R Z1358 u94 94),(R u64 Z3278 64),Z6630,(R Z1358 u94 94)⟩,⟨(R u109 Z1905 109),(R Z4266 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u109 Z2322 109),(R (R Z5306 u79 79) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z2420 109),(R (R Z5449 u86 86) u112 112),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2933 113),(R (R Z5853 u112 112) u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z3498,(R (R Z7240 u92 92) u104 104),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2084 45),(R Z4720 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u12 Z161 12),(R u113 Z2518 113),(R (R Z5527 u87 87) u112 112),(R u12 Z161 12)⟩,⟨Z991,(R Z3048 u124 124),(R Z6002 u68 68),Z991⟩,⟨(R u29 Z1569 29),Z3593,(R Z7544 u104 104),(R u29 Z1569 29)⟩,⟨Z2197,(R (R Z5173 u78 78) u112 112),Z2197,Z2197⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R u49 Z2589 49),Z5637,(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1255 29),(R (R Z3259 u95 95) u128 128),Z6394,(R u29 Z1255 29)⟩,⟨(R u103 Z1796 103),Z3830,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R Z5253 u79 79) u112 112),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩⟩,⟨⟨(R u12 Z585 12),(R u113 Z2708 113),(R (R Z5779 u112 112) u120 120),(R u12 Z585 12)⟩,⟨Z1383,Z3351,Z6682,Z1383⟩,⟨Z1936,(R Z4362 u86 86),Z1936,Z1936⟩,⟨Z2329,(R (R Z5331 u84 84) u87 87),Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2506 113),(R (R Z5469 u86 86) u120 120),(R u1 Z37 1)⟩,⟨Z894,Z2979,(R Z5859 u120 120),Z894⟩,⟨(R u29 Z1473 29),Z3530,Z7325,(R u29 Z1473 29)⟩,⟨(R u109 Z2121 109),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z264,(R u113 Z2549 113),(R (R Z5567 u87 87) u112 112),Z264⟩,⟨Z998,(R u64 (R u60 Z3059 60) 64),(R Z6018 u68 68),Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3642,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2224,(R (R Z5185 u78 78) u112 112),Z2224,Z2224⟩⟩,⟨⟨(R u12 Z519 12),(R u113 Z2603 113),(R Z5646 u112 112),(R u12 Z519 12)⟩,⟨Z1307,(R u64 (R u60 Z3265 60) 64),Z6430,Z1307⟩,⟨Z1825,Z3868,Z1825,Z1825⟩,⟨(R u45 Z2312 45),(R (R Z5281 u79 79) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z2748,(R Z5803 u120 120),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1406,Z3432,(R (R Z6798 u68 68) u104 104),Z1406⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z4606 u120 120),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u45 Z2336 45),(R Z5354 u84 84),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z2363 109),(R (R (R Z5408 u84 84) u112 112) u120 120),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R (R Z2782 u86 86) u120 120),(R Z5839 u120 120),(R Z693 u16 16)⟩,⟨(R u12 Z1416 12),Z3454,(R Z7177 u92 92),(R u12 Z1416 12)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R Z4695 u112 112) u120 120),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩⟩,⟨⟨Z88,(R u113 Z2511 113),(R (R (R Z5499 u86 86) u112 112) u120 120),Z88⟩,⟨Z943,(R u60 Z3009 60),(R Z5962 u68 68),Z943⟩,⟨(R u29 Z1505 29),Z3555,(R Z7493 u104 104),(R u29 Z1505 29)⟩,⟨Z2177,(R (R Z5122 u78 78) u112 112),Z2177,Z2177⟩⟩,⟨⟨Z459,(R u113 Z2554 113),(R (R Z5582 u87 87) u120 120),Z459⟩,⟨Z1009,(R u109 (R u93 Z3147 93) 109),Z6266,Z1009⟩,⟨Z1749,Z3708,Z1749,Z1749⟩,⟨(R u12 Z2246 12),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u12 Z2246 12),(R u12 Z2246 12)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R u113 Z2614 113),(R Z5675 u112 112),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1354 u92 92) u94 94),(R u64 Z3272 64),Z6550,(R (R Z1354 u92 92) u94 94)⟩,⟨Z1852,(R (R Z4234 u79 79) u112 112),Z1852,Z1852⟩,⟨(R u109 Z2318 109),(R Z5302 u79 79),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u45 Z2395 45),(R (R Z5419 u86 86) u87 87),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u103 Z2830 103),(R Z5846 u112 112),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u12 Z1427 12),Z3463,(R Z7207 u104 104),(R u12 Z1427 12)⟩,⟨Z2041,(R Z4706 u112 112),Z2041,Z2041⟩⟩,⟨⟨(R u1 Z104 1),(R u113 Z2515 113),(R (R Z5505 u86 86) u120 120),(R u1 Z104 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z3043,(R (R Z5986 u68 68) u92 92),(R (R Z984 u84 84) u87 87)⟩,⟨(R u29 Z1565 29),Z3574,(R Z7539 u104 104),(R u29 Z1565 29)⟩,⟨Z2185,(R (R Z5153 u78 78) u120 120),Z2185,Z2185⟩⟩,⟨⟨Z478,(R u113 Z2558 113),(R Z5621 u120 120),Z478⟩,⟨(R Z1119 u24 24),(R (R Z3208 u94 94) u128 128),Z6374,(R Z1119 u24 24)⟩,⟨Z1763,Z3758,Z1763,Z1763⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R (R Z5231 u79 79) u87 87) u120 120),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z5700 u112 112),(R u12 Z575 12)⟩,⟨Z1360,(R u64 (R u60 Z3281 60) 64),Z6634,Z1360⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4296 u84 84) u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u109 Z2324 109),(R (R Z5308 u79 79) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u103 Z2422 103) 109),(R (R Z5450 u86 86) u120 120),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2946,(R Z5855 u112 112),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1468 29),Z3501,(R Z7242 u92 92),(R u29 Z1468 29)⟩,⟨(R u45 Z2095 45),Z4730,(R u45 Z2095 45),(R u45 Z2095 45)⟩⟩,⟨⟨(R Z164 u8 8),(R u113 Z2519 113),(R (R Z5528 u87 87) u120 120),(R Z164 u8 8)⟩,⟨Z992,(R Z3049 u124 124),(R Z6006 u68 68),Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3595,(R Z7712 u92 92),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2212,(R (R Z5174 u78 78) u120 120),Z2212,Z2212⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R u49 Z2590 49),(R Z5638 u112 112),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1260 29),(R (R Z3260 u95 95) u128 128),(R Z6406 u92 92),(R u29 Z1260 29)⟩,⟨(R u103 Z1809 103),Z3854,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u45 Z2300 45),(R (R Z5254 u79 79) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R u113 Z2714 113),(R Z5785 u120 120),(R (R u12 Z588 12) u16 16)⟩,⟨Z1384,Z3352,(R (R Z6756 u68 68) u104 104),Z1384⟩,⟨Z1937,(R Z4450 u112 112),Z1937,Z1937⟩,⟨(R u45 Z2331 45),(R (R (R Z5335 u84 84) u87 87) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2507 113),(R (R Z5489 u86 86) u112 112),(R u1 Z39 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z2989,(R (R Z5864 u112 112) u120 120),(R (R Z931 u84 84) u86 86)⟩,⟨(R u29 Z1483 29),Z3531,(R (R Z7345 u92 92) u104 104),(R u29 Z1483 29)⟩,⟨Z2136,(R (R (R Z5097 u78 78) u86 86) u112 112),Z2136,Z2136⟩⟩,⟨⟨Z267,(R u113 Z2550 113),(R (R Z5573 u87 87) u120 120),Z267⟩,⟨Z999,(R u64 (R u60 Z3070 60) 64),(R Z6022 u68 68),Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3644,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2235,(R (R Z5186 u78 78) u112 112),Z2235,Z2235⟩⟩,⟨⟨(R u12 Z522 12),(R u113 Z2604 113),(R Z5648 u120 120),(R u12 Z522 12)⟩,⟨Z1327,(R u64 Z3266 64),Z6442,Z1327⟩,⟨Z1831,Z3875,Z1831,Z1831⟩,⟨(R u109 Z2313 109),(R (R Z5293 u79 79) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z2749,(R Z5809 u112 112),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1407 u92 92) u95 95),Z3433,(R (R (R Z6831 u68 68) u92 92) u104 104),(R (R Z1407 u92 92) u95 95)⟩,⟨(R (R Z1974 u70 70) u104 104),Z4614,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u45 Z2338 45),(R (R Z5358 u84 84) u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z2383 45),(R (R Z5410 u84 84) u112 112),(R u65 Z22 65)⟩,⟨(R Z694 u16 16),(R (R Z2783 u86 86) u120 120),Z5842,(R Z694 u16 16)⟩,⟨(R u60 Z1417 60),Z3455,(R Z7180 u104 104),(R u60 Z1417 60)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R Z4696 u112 112) u120 120),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩⟩,⟨⟨(R u1 Z89 1),(R u113 Z2512 113),(R (R Z5501 u86 86) u112 112),(R u1 Z89 1)⟩,⟨Z959,Z3037,(R Z5966 u68 68),Z959⟩,⟨(R u29 Z1506 29),Z3563,(R (R Z7514 u92 92) u104 104),(R u29 Z1506 29)⟩,⟨Z2178,(R (R Z5133 u78 78) u112 112),Z2178,Z2178⟩⟩,⟨⟨(R u12 Z471 12),(R u113 Z2555 113),(R (R Z5583 u87 87) u120 120),(R u12 Z471 12)⟩,⟨(R u29 Z1044 29),(R u109 (R u93 Z3151 93) 109),Z6274,(R u29 Z1044 29)⟩,⟨Z1755,Z3710,Z1755,Z1755⟩,⟨(R u12 Z2249 12),(R (R (R Z5217 u79 79) u86 86) u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩⟩,⟨⟨(R u12 Z567 12),(R u113 Z2615 113),(R Z5676 u120 120),(R u12 Z567 12)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u64 (R u60 Z3275 60) 64),Z6582,(R (R Z1355 u92 92) u94 94)⟩,⟨Z1858,(R (R Z4236 u79 79) u112 112),Z1858,Z1858⟩,⟨(R u109 Z2319 109),(R (R (R Z5303 u79 79) u112 112) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 Z2398 45),(R (R Z5438 u86 86) u112 112),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z2835 u87 87) u120 120),(R Z5848 u120 120),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u60 Z1428 60),Z3464,Z7209,(R u60 Z1428 60)⟩,⟨Z2044,(R Z4714 u120 120),Z2044,Z2044⟩⟩,⟨⟨(R u65 Z128 65),(R u113 Z2516 113),(R (R Z5516 u87 87) u112 112),(R u65 Z128 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z3044,(R Z5990 u68 68),(R (R Z985 u84 84) u87 87)⟩,⟨(R u29 Z1567 29),Z3575,(R Z7540 u104 104),(R u29 Z1567 29)⟩,⟨Z2187,(R (R Z5161 u78 78) u120 120),Z2187,Z2187⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u49 Z2579 49),(R Z5634 u120 120),(R (R Z506 u76 76) u78 78)⟩,⟨Z1167,(R Z3209 u94 94),Z6378,Z1167⟩,⟨Z1765,Z3759,Z1765,Z1765⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z5242 u79 79) u112 112),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z2677 u84 84) u120 120),(R Z5701 u112 112),(R u12 Z579 12)⟩,⟨Z1368,Z3321,Z6654,Z1368⟩,⟨Z1924,(R Z4334 u86 86),Z1924,Z1924⟩,⟨(R u109 Z2326 109),(R (R Z5309 u79 79) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩⟩,⟨⟨⟨Z35,(R Z2457 u16 16),(R Z5452 u86 86),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R u60 Z2962 60),(R Z5856 u112 112),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1469 29),Z3527,Z7272,(R u29 Z1469 29)⟩,⟨(R u45 Z2096 45),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u113 Z2521 113),(R (R Z5547 u87 87) u120 120),(R u1 Z195 1)⟩,⟨Z993,(R Z3050 u124 124),(R Z6010 u68 68),Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3613,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2214,(R (R Z5179 u78 78) u120 120),Z2214,Z2214⟩⟩,⟨⟨Z512,(R u49 Z2591 49),(R (R Z5643 u112 112) u120 120),Z512⟩,⟨Z1278,(R (R Z3261 u95 95) u128 128),Z6422,Z1278⟩,⟨Z1815,Z3861,Z1815,Z1815⟩,⟨(R u45 Z2303 45),(R (R Z5273 u79 79) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R u113 Z2719 113),(R Z5797 u112 112),(R (R u12 Z590 12) u16 16)⟩,⟨Z1385,Z3359,(R (R Z6771 u68 68) u104 104),Z1385⟩,⟨Z1948,(R Z4452 u112 112),Z1948,Z1948⟩,⟨(R u45 Z2332 45),(R (R (R Z5336 u84 84) u87 87) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2508 113),(R (R Z5490 u86 86) u120 120),(R u65 Z69 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z2990,(R (R Z5865 u112 112) u120 120),(R (R Z932 u84 84) u86 86)⟩,⟨(R u93 Z1493 93),Z3536,(R Z7346 u92 92),(R u93 Z1493 93)⟩,⟨Z2151,(R (R Z5103 u78 78) u87 87),Z2151,Z2151⟩⟩,⟨⟨Z317,(R u113 Z2551 113),(R (R (R Z5577 u87 87) u112 112) u120 120),Z317⟩,⟨Z1003,(R u64 (R u60 Z3071 60) 64),(R Z6082 u70 70),Z1003⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3651,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2236,(R (R Z5188 u78 78) u120 120),Z2236,Z2236⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R u113 Z2605 113),(R Z5649 u120 120),(R (R Z559 u76 76) u79 79)⟩,⟨Z1328,(R u64 Z3267 64),(R Z6506 u92 92),Z1328⟩,⟨Z1836,Z3881,Z1836,Z1836⟩,⟨(R u109 Z2315 109),(R (R Z5294 u79 79) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z2750,(R Z5810 u112 112),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1408 u92 92) u95 95),Z3434,(R Z6925 u70 70),(R (R Z1408 u92 92) u95 95)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z4656 u112 112),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u45 Z2339 45),(R Z5383 u84 84),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10134 ok10134)
