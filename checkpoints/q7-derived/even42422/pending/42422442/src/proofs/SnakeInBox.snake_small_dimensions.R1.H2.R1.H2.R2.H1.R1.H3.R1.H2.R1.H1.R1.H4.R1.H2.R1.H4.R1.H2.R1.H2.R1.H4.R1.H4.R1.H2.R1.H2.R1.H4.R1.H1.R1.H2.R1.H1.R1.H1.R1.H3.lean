import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13872496543863466033208) (lf 8560172030501967134728) (lf 57349)) (node (lf 59926403915789) (lf 11677491246) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 12885426216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 9150503893848021368884) (lf 1990885) (lf 1990885))) (node (node (lf 13355835527) (lf 3482023) (lf 8781397854696597929998) (lf 13355835527)) (node (lf 64324987297813) (lf 1080953531370700830) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886871693) (lf 139650862661696) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820872) (lf 1080976068271833164) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10134659219) (lf 3326265) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 136902151184565) (lf 1080962877555081268) (lf 136902151184565) (lf 136902151184565)) (node (lf 51132995510293) (lf 7896125284738862252062) (lf 51132995510293) (lf 51132995510293)) (node (lf 1957999) (lf 1130485979774369812) (lf 1957999) (lf 1957999))) (node (node (lf 1335331) (lf 3162467) (lf 129754720993336) (lf 1335331)) (node (lf 17114325151) (lf 117653516222531) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608356753915930) (lf 1144031961552699432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434676557187077582258228) (lf 1130538759688732742) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 1204359) (lf 9187586568371679461560) (lf 118756383326216) (lf 1204359)) (node (lf 130304812884133) (lf 13423370312) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 11543412780) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 8265042165009354391606) (lf 7852597349) (lf 7852597349))) (node (node (lf 13422895236) (lf 3195157) (lf 118756785979406) (lf 13422895236)) (node (lf 9002857885867424759972) (lf 112155286634531) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040845521) (lf 14362001492) (lf 16040845521) (lf 16040845521)) (node (lf 1925227) (lf 1135039055815114836) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3260741) (lf 7969876235535350530084) (lf 1237015)) (node (lf 1564861) (lf 1144014371850010678) (lf 1564861) (lf 1564861)) (node (lf 135804250415315) (lf 9298275992726942973982) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203773485231) (lf 1130522263792844822) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 125906229502117) (lf 3285391) (lf 118760409858116) (lf 125906229502117)) (node (lf 1614019) (lf 1080981571400237142) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 900814489111822380) (lf 6241820749) (lf 6241820749)) (node (lf 2023543) (lf 1130534363923857512) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 14020088513050138345532) (lf 9002749775282748817420) (lf 4630618117)) (node (lf 16040452263) (lf 16107044899) (lf 16040452263) (lf 16040452263)) (node (lf 128107132035209) (lf 136351119769646) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 1080969471202066496) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472331) (lf 3309861) (lf 7674728321559367811092) (lf 13758472331)) (node (lf 135802102669479) (lf 864785690951942188) (lf 135802102669479) (lf 135802102669479)) (node (lf 62128917192781) (lf 138554572243056) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722662957) (lf 1130494775062216712) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118209782145159) (lf 3391821) (lf 127554355527716) (lf 118209782145159)) (node (lf 8389107765) (lf 1135014321366990912) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 864790088797028392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192107241) (lf 1130522264866586662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127005338427527) (lf 3506553) (lf 8560262142076933308496) (lf 127005338427527)) (node (lf 125907840311429) (lf 1117024657037197379) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321431) (lf 9298023799943902789678) (lf 15101321431) (lf 15101321431)) (node (lf 136905775538359) (lf 8559928836122088685576) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1006706695) (lf 1148555360443678942) (lf 7674521152677973508110) (lf 1006706695)) (node (lf 131954281660588) (lf 878296495940796446) (lf 131954281660588) (lf 131954281660588)) (node (lf 1663115) (lf 112162400469046) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 1080973869248577608) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 3440941) (lf 9076536757075279380502) (lf 96217938911367)) (node (lf 31339772813353) (lf 918829992434565166) (lf 31339772813353) (lf 31339772813353)) (node (lf 132506252353741) (lf 7379472335485979164702) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091621) (lf 1130504670935449612) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 34636696838159) (lf 3539287) (lf 130853024677926) (lf 34636696838159)) (node (lf 8523358271) (lf 112161125466188) (lf 8523358271) (lf 8523358271)) (node (lf 123709622509769) (lf 1080973869248479272) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880243) (lf 1130512371275055172) (lf 16577880243) (lf 16577880243))) (node (node (lf 57728185999369) (lf 3506559) (lf 134155988795496) (lf 57728185999369)) (node (lf 118210990497927) (lf 98966650126366) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321433) (lf 9150404814656219037748) (lf 15101321433) (lf 15101321433)) (node (lf 9372063017957968232630) (lf 7231871349203642138632) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 155655) (lf 136905775554777) (lf 7674737322161552801800) (lf 155655)) (node (lf 11068532865973856059404) (lf 12080144436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745221) (lf 14362001448) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 1135006070466052148) (lf 1990887) (lf 1990887))) (node (node (lf 7305658333200028598407) (lf 3211529) (lf 7674674275065304383502) (lf 7305658333200028598407)) (node (lf 93091568025196665124454420) (lf 1134996726899245086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 8855401037858544992332) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3506491) (lf 8707610890496253411364) (lf 14161207443)) (node (lf 136352328261814) (lf 1135014320561684532) (lf 136352328261814) (lf 136352328261814)) (node (lf 102762974726248130400632852) (lf 1134993975838146590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110621361578709332567834670) (lf 1130511268542185492) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 417827) (lf 3342691) (lf 7674737355146901635140) (lf 417827)) (node (lf 1441187619047702584) (lf 131954482479188) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056413) (lf 1117024657037197352) (lf 2056413) (lf 2056413)) (node (lf 136905641320629) (lf 1130534362313244752) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1335435) (lf 1024123) (lf 129751499767816) (lf 1335435)) (node (lf 25841409253391) (lf 13691805772) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 136350985551916) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 8265060179407863906358) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3277079) (lf 6051207677487115059220) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 117658683621416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14966907023) (lf 16912449620) (lf 14966907023) (lf 14966907023)) (node (lf 16040960235) (lf 8855446079352376918102) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 3211591) (lf 107763145932836) (lf 47832447049751)) (node (lf 1564851) (lf 918841539252813888) (lf 1564851) (lf 1564851)) (node (lf 135804250415303) (lf 918828887084204072) (lf 135804250415303) (lf 135804250415303)) (node (lf 16040911023) (lf 1130538756467507222) (lf 16040911023) (lf 16040911023))) (node (node (lf 1026915284114751620) (lf 3408241) (lf 130855037943876) (lf 1026915284114751620)) (node (lf 1613893) (lf 1135024766928781398) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 8855446056262632734764) (lf 16980386013) (lf 16980386013)) (node (lf 69827109511255) (lf 1130534364192292972) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 9463472261) (lf 1139548161054703836) (lf 107761535320076) (lf 9463472261)) (node (lf 96218744414351) (lf 16644333688) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 105565196386356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 8855401031261475225664) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 3227943) (lf 114359142055956) (lf 13758734477)) (node (lf 135801968418967) (lf 963864889196724268) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510223433) (lf 139654889193596) (lf 6510223433) (lf 6510223433)) (node (lf 68726792429645) (lf 1130517864806744072) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870385950048390) (lf 3539277) (lf 135250937036836) (lf 963870385950048390)) (node (lf 1581245) (lf 109964249694280) (lf 1581245) (lf 1581245)) (node (lf 48934106603593) (lf 963870381587218472) (lf 48934106603593) (lf 48934106603593)) (node (lf 16175194321) (lf 16845684774) (lf 16175194321) (lf 16175194321))) (node (node (lf 1035923583015338118) (lf 3375485) (lf 8707908152260916215888) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 1135039060579942512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587351) (lf 1144009971320127534) (lf 17114587351) (lf 17114587351)) (node (lf 136905775440087) (lf 7674512142180183867400) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1543626759) (lf 9408965512754617893054) (lf 7231862345302922264590) (lf 1543626759)) (node (lf 3691421747) (lf 864780749256523806) (lf 3691421747) (lf 3691421747)) (node (lf 59928551710789) (lf 131953610063926) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 8855401035659521736776) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3359023) (lf 91269531746326) (lf 783713206178758790)) (node (lf 66524279136297) (lf 963865983540813870) (lf 66524279136297) (lf 66524279136297)) (node (lf 5839167571) (lf 7379481342685233922078) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 1130531059214909452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10551960982613777399822) (lf 3391835) (lf 7674728341350577111096) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 963882483530252364) (lf 4228243487) (lf 4228243487)) (node (lf 123159866687688) (lf 112155823800360) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727597867123) (lf 1130533261996294212) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10920940896786378424328) (lf 10940039198) (lf 135255903092846) (lf 10920940896786378424328)) (node (lf 127008023044231) (lf 112160789856286) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101272273) (lf 864790090139303988) (lf 15101272273) (lf 15101272273)) (node (lf 2039929) (lf 9002758780282980319240) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548883) (lf 136905775325369) (lf 108860778528776) (lf 548883)) (node (lf 15906218155) (lf 12214362166) (lf 15906218155) (lf 15906218155)) (node (lf 48933703852041) (lf 16912449576) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925315) (lf 9298276004821570879540) (lf 1925315) (lf 1925315))) (node (node (lf 2751537157) (lf 3457291) (lf 107761669537806) (lf 2751537157)) (node (lf 134702322573461) (lf 94560953106467) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 139651399532616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899593) (lf 9150593979034708475980) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801122309) (lf 3440961) (lf 7969822192339821985828) (lf 46732801122309)) (node (lf 499739) (lf 900819985864613942) (lf 499739) (lf 499739)) (node (lf 65426915254295) (lf 9150548917749667250206) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194347) (lf 1130533258775068692) (lf 16175194347) (lf 16175194347))) (node (node (lf 1466531) (lf 3260777) (lf 7969930296323065118788) (lf 1466531)) (node (lf 1581247) (lf 138551552344148) (lf 1581247) (lf 1581247)) (node (lf 1728715) (lf 9297942734051098345516) (lf 1728715) (lf 1728715)) (node (lf 136905641205941) (lf 1130531064315183192) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 7158066364012550996100) (lf 2056435) (lf 6051207673089068548108) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 14362001443) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 100067235512366) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 9371954895824997842998) (lf 6778560549) (lf 6778560549))) (node (node (lf 909820592747806859) (lf 3440927) (lf 7305649324896429572116) (lf 909820592747806859)) (node (lf 65424767508503) (lf 131954482479144) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071971074081079438) (lf 136353804124246) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943787) (lf 9298276029010826690656) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777044238822162438) (lf 3342663) (lf 108862657576996) (lf 10256777044238822162438)) (node (lf 2056371) (lf 963875879145463872) (lf 2056371) (lf 2056371)) (node (lf 118211661586583) (lf 900815587817930792) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 972867685371379739) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30239724216359) (lf 3228021) (lf 8707800060372300988486) (lf 30239724216359)) (node (lf 55531042021381) (lf 1117015863829921888) (lf 55531042021381) (lf 55531042021381)) (node (lf 2072797) (lf 7379508373079091216430) (lf 2072797) (lf 2072797)) (node (lf 69826975260727) (lf 1130538762373087342) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10000375941) (lf 9335178535360133824700) (lf 127552744914956) (lf 10000375941)) (node (lf 131404458745999) (lf 16912769148) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 117659824472116) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 9150666030031676768320) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239499) (lf 3424553) (lf 6125057705276382412822) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 1135001675037114412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432137) (lf 918821190502776862) (lf 14027432137) (lf 14027432137)) (node (lf 110016382146554406048989228) (lf 1130534357481406472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 221195) (lf 3391829) (lf 7674728331454972461094) (lf 221195)) (node (lf 16980091061) (lf 1080973874818842696) (lf 16980091061) (lf 16980091061)) (node (lf 66526426882121) (lf 1144014369366392872) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175145169) (lf 1130522266074546232) (lf 16175145169) (lf 16175145169))) (node (node (lf 22542605918217) (lf 3473789) (lf 134154378182736) (lf 22542605918217)) (node (lf 12027664485213765386246) (lf 1135043458626453624) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114587295) (lf 8855446057362144362542) (lf 17114587295) (lf 17114587295)) (node (lf 140204310421687) (lf 7674521149379438624776) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 8560027918612425900046) (lf 4764917767)) (node (lf 16308936883) (lf 918841536971112478) (lf 16308936883) (lf 16308936883)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 9150666034429723279432) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435924489) (lf 3391797) (lf 8560172038198548529174) (lf 5435924489)) (node (lf 66524816023593) (lf 1135014320159031342) (lf 66524816023593) (lf 66524816023593)) (node (lf 16309182611) (lf 8264952079822667284510) (lf 16309182611) (lf 16309182611)) (node (lf 130307497500845) (lf 1130494775464869902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14966579351) (lf 3318163) (lf 9002902921859335503928) (lf 14966579351)) (node (lf 12953575599) (lf 1080976071694614604) (lf 12953575599) (lf 12953575599)) (node (lf 136354476007624) (lf 1135019264605519912) (lf 136354476007624) (lf 136354476007624)) (node (lf 68727597867093) (lf 13153894427) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745468587) (lf 1335336) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 131951999451166) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 9371810779537410097204) (lf 942181) (lf 942181)) (node (lf 66528440295513) (lf 7674674271766769500168) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 1204357) (lf 136904835801273) (lf 9002947931467330224136) (lf 1204357)) (node (lf 12684992677) (lf 12885450816) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485877768) (lf 100067101294636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 8855301946572114755638) (lf 1597603) (lf 1597603))) (node (node (lf 109960357789828) (lf 3375377) (lf 8560226076996030562318) (lf 109960357789828)) (node (lf 103915996881045) (lf 109955994943523) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027415695) (lf 131955086458956) (lf 14027415695) (lf 14027415695)) (node (lf 1080992019110461640) (lf 1117010363385823316) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1243039680132456452) (lf 3547567) (lf 9002839860469435924516) (lf 1243039680132456452)) (node (lf 516123) (lf 1008913531129298998) (lf 516123) (lf 516123)) (node (lf 103367511432038939215151174) (lf 9150593953745941037086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114734831) (lf 16845537300) (lf 17114734831) (lf 17114734831))) (node (node (lf 88255274378863047984037892) (lf 3244397) (lf 9076734940747651481668) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1008923975214694486) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 810742496564248620) (lf 1810525) (lf 1810525)) (node (lf 1135043461982863540) (lf 1130538760896692312) (lf 1135043461982863540) (lf 1135043461982863540)))) (node (node (node (lf 2483101701) (lf 68727329366077) (lf 7305649320498383061004) (lf 2483101701)) (node (lf 11745452175) (lf 15033172003) (lf 11745452175) (lf 11745452175)) (node (lf 119310502109321) (lf 11677630510) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 9298059838636526469184) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489029) (lf 3178789) (lf 90169885884436) (lf 5167489029)) (node (lf 93696104730989123407855638) (lf 139648916504616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 136354475212896) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 1130480481410842632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145171) (lf 3162443) (lf 118758262374436) (lf 118209782145171)) (node (lf 4362575925) (lf 1080971125838446656) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061571270) (lf 1080959575597105192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171752) (lf 1130504672680280102) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 88859811120682653817520134) (lf 3277175) (lf 118760544075846) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1144037459110920259) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 8264961095818015064110) (lf 6510338079) (lf 6510338079)) (node (lf 113039213253971786519593014) (lf 16846340214) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 13221666949) (lf 14093884496544902529086) (lf 7674512145478718750734) (lf 13221666949)) (node (lf 16174817455) (lf 17046683715) (lf 16174817455) (lf 16174817455)) (node (lf 1679563) (lf 138550545711156) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 8855355999663247949896) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879698046982) (lf 3244331) (lf 8560027923010472411158) (lf 9961448981879698046982)) (node (lf 9076653869361651826838) (lf 819750800632234030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16174948553) (lf 1080950779504033822) (lf 16174948553) (lf 16174948553)) (node (lf 132507057873069) (lf 1130481581190922252) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1810573) (lf 3359063) (lf 114360350015526) (lf 1810573)) (node (lf 1564735) (lf 1135017065582231619) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 918844280247222312) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577896691) (lf 1130537659237564472) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727112241161) (lf 3383707) (lf 129756868477016) (lf 57727112241161)) (node (lf 14430052551) (lf 1144052856904466556) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457348696) (lf 9372062977818008420398) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310192311) (lf 7231862342004387381256) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 7674593210272011567118) (lf 11208302727)) (node (lf 1482805) (lf 963857187447791646) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 9372062992111659581512) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 149538950184968) (lf 3424567) (lf 114359276273686) (lf 149538950184968)) (node (lf 11511308769138242388008) (lf 98966985932852) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 64327403610181) (lf 8855256897381701435422) (lf 64327403610181) (lf 64327403610181)) (node (lf 8855504637150434525356) (lf 1130533258372415502) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1581215) (lf 3473761) (lf 9076734934150581715000) (lf 1581215)) (node (lf 12819292319) (lf 1135019269370642508) (lf 12819292319) (lf 12819292319)) (node (lf 761883) (lf 138546787287080) (lf 761883) (lf 761883)) (node (lf 68727329300533) (lf 1130531063107223622) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15772016811) (lf 11543273516) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 11543085096) (lf 57729796874311) (lf 57729796874311)) (node (lf 942147) (lf 8855337974269622157364) (lf 942147) (lf 942147)) (node (lf 66528306077753) (lf 101164197019656) (lf 66528306077753) (lf 66528306077753)))))) (node (node (node (node (node (lf 155653) (lf 13872496543862660726840) (lf 9002893888271801679880) (lf 155653)) (node (lf 11068316684945203691532) (lf 13087653934) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852101) (lf 13422362664) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876163) (lf 1008905279020630068) (lf 1876163) (lf 1876163))) (node (node (lf 11208417415) (lf 3547567) (lf 9002758783581515202574) (lf 11208417415)) (node (lf 93089501971846011145191444) (lf 1080950779504255006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 112163608428616) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487820840) (lf 1135019264605585484) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013707411) (lf 3359035) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 105565532897460) (lf 1080971125033140276) (lf 105565532897460) (lf 105565532897460)) (node (lf 64327135043605) (lf 9150503881753393463326) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574827) (lf 1130493676355878932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 303139) (lf 3195235) (lf 130854232637496) (lf 303139)) (node (lf 1581121) (lf 117660831105108) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 1080987063388209192) (lf 1827037) (lf 1827037)) (node (lf 112434528969722038816768052) (lf 13288128539) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1335431) (lf 1121531562716496056) (lf 9003056017858387312648) (lf 1335431)) (node (lf 130303739076749) (lf 13690830883) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 117659287601196) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 9150485880549023481910) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3277077) (lf 127552879132686) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 112161125400616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966988943) (lf 15033172052) (lf 14966988943) (lf 14966988943)) (node (lf 7449976939) (lf 1144046255204073556) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650327059) (lf 3293509) (lf 8560172045895129923620) (lf 30238650327059)) (node (lf 1548467) (lf 900827140743299136) (lf 1548467) (lf 1548467)) (node (lf 119311441748119) (lf 9372062969021915398174) (lf 119311441748119) (lf 119311441748119)) (node (lf 16040943791) (lf 1130531059885998102) (lf 16040943791) (lf 16040943791))) (node (node (lf 125906229436549) (lf 3309935) (lf 9076843027138708570180) (lf 125906229436549)) (node (lf 1630403) (lf 1117010368419266646) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 8265060173910305767468) (lf 8389369941) (lf 8389369941)) (node (lf 69827109511283) (lf 1130537662458789992) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 2483200005) (lf 114852565098911132447113276) (lf 90169349013516) (lf 2483200005)) (node (lf 12819226767) (lf 16107462768) (lf 12819226767) (lf 12819226767)) (node (lf 128107668906121) (lf 138550143057966) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1116998268757901376) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835723) (lf 3326245) (lf 8560172037099036901396) (lf 112711552835723)) (node (lf 135802102669463) (lf 900827139401121836) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510223437) (lf 139654083887216) (lf 6510223437) (lf 6510223437)) (node (lf 68727060930637) (lf 1130504670667014152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 819742003734659206) (lf 3440973) (lf 129753378816036) (lf 819742003734659206)) (node (lf 8389107757) (lf 1144019869408149568) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 900818886352863272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194349) (lf 1130531060959739942) (lf 16175194349) (lf 16175194349))) (node (node (lf 127005875298439) (lf 3539321) (lf 9002983999846767853648) (lf 127005875298439)) (node (lf 1026932878649893058) (lf 1117024662070427760) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843423) (lf 8855355985369596788782) (lf 1843423) (lf 1843423)) (node (lf 140204444672231) (lf 78074452492296) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1543577607) (lf 1148555360443678910) (lf 82472901722126) (lf 1543577607)) (node (lf 16107700398) (lf 783715955963707422) (lf 16107700398) (lf 16107700398)) (node (lf 1679437) (lf 12214501430) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1117002666804412488) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 3457325) (lf 90170020102166) (lf 10671480967)) (node (lf 66524279136309) (lf 918841538044854318) (lf 66524279136309) (lf 66524279136309)) (node (lf 132506252353737) (lf 8264916051025648255006) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823949) (lf 1130512367516958732) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 52228882882575) (lf 3211609) (lf 134151559610406) (lf 52228882882575)) (node (lf 4228309039) (lf 112155823800387) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930391) (lf 1117002666804314152) (lf 136904298930391) (lf 136904298930391)) (node (lf 16309182643) (lf 972885277557686299) (lf 16309182643) (lf 16309182643))) (node (node (lf 10920724715757726105608) (lf 3539327) (lf 135255500439656) (lf 10920724715757726105608)) (node (lf 15503909063) (lf 100066161770526) (lf 15503909063) (lf 15503909063)) (node (lf 15101321425) (lf 9297978767246163886132) (lf 15101321425) (lf 15101321425)) (node (lf 9150697582724241866934) (lf 7305658325498614562824) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 286727) (lf 136905775554745) (lf 7969885227341442498568) (lf 286727)) (node (lf 11068532865973856010252) (lf 13087703092) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166948361) (lf 15033172008) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 9298122882434240004148) (lf 1892547) (lf 1892547))) (node (node (lf 1122313) (lf 3260681) (lf 8560117990604973473806) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 1135014319085289502) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132676) (lf 131954818023496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 9150548943038434689100) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 945853788350218387) (lf 3350935) (lf 91270471270436) (lf 945853788350218387)) (node (lf 136352328261812) (lf 1144013272338382900) (lf 136352328261812) (lf 136352328261812)) (node (lf 1761367) (lf 1144001175227105310) (lf 1761367) (lf 1761367)) (node (lf 13503521126143666995246) (lf 1130512368053829652) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1351843) (lf 3178857) (lf 7969885260326791331908) (lf 1351843)) (node (lf 175926223028284) (lf 136352529055828) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827027) (lf 1135039055815114792) (lf 1827027) (lf 1827027)) (node (lf 139104664576181) (lf 1130537660848177232) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597579) (lf 1040507) (lf 134149546344456) (lf 1597579)) (node (lf 61026049810471) (lf 1335380) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906183) (lf 138550008840236) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 1135007169977679926) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3293463) (lf 6125057704176870785044) (lf 11476770955)) (node (lf 1499191) (lf 117660831105064) (lf 1499191) (lf 1499191)) (node (lf 16040648847) (lf 17046683732) (lf 16040648847) (lf 16040648847)) (node (lf 15906726091) (lf 9371954913417183887446) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256632915856606773254) (lf 3227975) (lf 8560181053094384680996) (lf 10256632915856606773254)) (node (lf 1564843) (lf 105558753960000) (lf 1564843) (lf 1564843)) (node (lf 119311441649815) (lf 963864884028997672) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718383) (lf 10067337238) (lf 17114718383) (lf 17114718383))) (node (node (lf 1026919682161262724) (lf 3457393) (lf 134153572876356) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 1144031964036055126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 9372062976718496792620) (lf 1843421) (lf 1843421)) (node (lf 69827109511223) (lf 1130537662727225452) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 10000343173) (lf 1139548161054703804) (lf 8707800028486463782924) (lf 10000343173)) (node (lf 131403384971431) (lf 16643981379) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 109963242962996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 8855446067257749012544) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3260711) (lf 118757188632596) (lf 918828891447050372)) (node (lf 105015642742935) (lf 963864884029186092) (lf 105015642742935) (lf 105015642742935)) (node (lf 7583965257) (lf 783713199668396062) (lf 7583965257) (lf 7583965257)) (node (lf 68726792429613) (lf 1130522262853320712) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963870386419851398) (lf 3244369) (lf 7231952430489609371686) (lf 963870386419851398)) (node (lf 16980123837) (lf 963880277192015907) (lf 16980123837) (lf 16980123837)) (node (lf 66526426882133) (lf 1008906378532012072) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507057856721) (lf 1130511270958104632) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1035927981061849222) (lf 3391869) (lf 9076843033735778336848) (lf 1035927981061849222)) (node (lf 1026932878448541828) (lf 1144046257687216240) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 14967038111) (lf 8265105211006091182126) (lf 14967038111) (lf 14967038111)) (node (lf 136905775440055) (lf 8559955857719852957704) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 7305649321597894688782) (lf 2617368583)) (node (lf 3557187603) (lf 864777994370547742) (lf 3557187603) (lf 3557187603)) (node (lf 42336231399437) (lf 136351656640566) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 9150548940839411433544) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739465) (lf 3408175) (lf 7305739397988488773654) (lf 1006739465)) (node (lf 35737953542185) (lf 1008901984982138926) (lf 35737953542185) (lf 35737953542185)) (node (lf 102158438002440724053245970) (lf 7895990176750040891422) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057627309) (lf 1130533258238197772) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86441664369572064459407374) (lf 3440987) (lf 8560172056890246201400) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 1008918477656555596) (lf 8523341871) (lf 8523341871)) (node (lf 136354476007638) (lf 963882476215304232) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306159701) (lf 1130534361507938372) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1400875) (lf 10603749406) (lf 135256305746036) (lf 1400875)) (node (lf 8486466154191170060422) (lf 10603888670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 8855301945472603127860) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 66528440393833) (lf 91268592222216) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641238745) (lf 7969930263337716285448) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 13087719478) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 17046683688) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 7379562420672666271798) (lf 1925283) (lf 1925283))) (node (node (lf 4899282953) (lf 3244301) (lf 7674737325460087685134) (lf 4899282953)) (node (lf 101716973625493) (lf 107213926793256) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854107422429315212) (lf 13690896460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 9298167931624653324364) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1243022085866012676) (lf 3473729) (lf 8560118002699601379364) (lf 1243022085866012676)) (node (lf 1007677) (lf 918834390481076278) (lf 1007677) (lf 1007677)) (node (lf 65426781003799) (lf 9298122870339612098590) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203907735783) (lf 1130534358286712852) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351717) (lf 3309929) (lf 8560226106682844512324) (lf 1351717)) (node (lf 1581245) (lf 139648916504660) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 9371729710346070769708) (lf 2056403) (lf 2056403)) (node (lf 139104664461493) (lf 1130533263338471512) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 2056427) (lf 6125057699778824273932) (lf 1089541)) (node (lf 11142328842320922066958) (lf 14362632278) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 105564793733166) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 8265042170506912530496) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3473695) (lf 7969732111551181389844) (lf 1155085)) (node (lf 65424633258007) (lf 136347495456808) (lf 65424633258007) (lf 65424633258007)) (node (lf 1071978771065159822) (lf 138552827412566) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224444023324234301610) (lf 9298276037806919712880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044239291965446) (lf 3375433) (lf 114360215797796) (lf 10256777044239291965446)) (node (lf 2056363) (lf 1008911876090257472) (lf 2056363) (lf 2056363)) (node (lf 135804116164759) (lf 918829986595848232) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856946257) (lf 972867687720615972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 56628540153895) (lf 3277173) (lf 8781587036667273412678) (lf 56628540153895)) (node (lf 97926681115943860034904130) (lf 1117015865977405536) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826911) (lf 8264952088618760306734) (lf 1826911) (lf 1826911)) (node (lf 69826975162455) (lf 16846274670) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11074117765) (lf 2089087) (lf 129751768203276) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 16912449603) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7181279307) (lf 123157382692916) (lf 7181279307) (lf 7181279307)) (node (lf 7986864231) (lf 9298239982621621616704) (lf 7986864231) (lf 7986864231))) (node (node (lf 2080497671) (lf 3457321) (lf 7231862349700968775702) (lf 2080497671)) (node (lf 9076653869361651925158) (lf 1135014320024813612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206733) (lf 86867056066590) (lf 15101206733) (lf 15101206733)) (node (lf 110016824868412175078228012) (lf 1130537656016338952) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220749) (lf 3424597) (lf 107763280150566) (lf 1220749)) (node (lf 1548461) (lf 1117002666804314179) (lf 1548461) (lf 1548461)) (node (lf 53332287332425) (lf 105558753935400) (lf 53332287332425) (lf 53332287332425)) (node (lf 1085498367919587536) (lf 1130531062167699512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 57727112241189) (lf 3506557) (lf 135253889826896) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 1144050653250650179) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843297) (lf 9150593962542034059310) (lf 1843297) (lf 1843297)) (node (lf 135805995245751) (lf 8559964864919107715080) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4765048839) (lf 3227907) (lf 90169483231246) (lf 4765048839)) (node (lf 12282388627) (lf 89620801552414) (lf 12282388627) (lf 12282388627)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 9298239987019668127816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 149534520999944) (lf 3424565) (lf 107762206408726) (lf 149534520999944)) (node (lf 11511308769138242404404) (lf 1144009973803499566) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1089988771729391762) (lf 7527091324072197799966) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104127393965) (lf 1130517865209397262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12819095695) (lf 3375457) (lf 108863999754296) (lf 12819095695)) (node (lf 12953575583) (lf 1080976073842098252) (lf 12953575583) (lf 12953575583)) (node (lf 778333) (lf 1144026463994478632) (lf 778333) (lf 778333)) (node (lf 68727597867061) (lf 13154345028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11611234443) (lf 548904) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 136350046027806) (lf 57729259987013) (lf 57729259987013)) (node (lf 942183) (lf 7527172400960118521908) (lf 942183) (lf 942183)) (node (lf 66528440295481) (lf 8560117987306438590472) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1335429) (lf 1121531563521933528) (lf 9076734907762302648328) (lf 1335429)) (node (lf 11611185293) (lf 13087801408) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527527676485861384) (lf 105564659515436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 9298023804341949300790) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3408145) (lf 8781587005880947834894) (lf 109960357789828)) (node (lf 134702859460773) (lf 109962102112296) (lf 134702859460773) (lf 134702859460773)) (node (lf 14966988999) (lf 136353133035596) (lf 14966988999) (lf 14966988999)) (node (lf 1117020816129425608) (lf 1117015860944044116) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12147925139) (lf 3178821) (lf 9076626836764408348708) (lf 12147925139)) (node (lf 1007679) (lf 1080963977066709046) (lf 1007679) (lf 1007679)) (node (lf 103366625961301253300994070) (lf 9371954882630858309662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203907735727) (lf 1130494776001740822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88255274414891845003001860) (lf 3162479) (lf 114362363281476) (lf 88255274414891845003001860)) (node (lf 581699) (lf 1008923970718318659) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 9297969755648862617644) (lf 6510321749) (lf 6510321749)) (node (lf 1117027414004498612) (lf 14496235547) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 4630585349) (lf 14020088513050675347548) (lf 7969732107153134878732) (lf 4630585349)) (node (lf 16040452267) (lf 15033720928) (lf 16040452267) (lf 16040452267)) (node (lf 128106595131529) (lf 117659421818926) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 918839882737614912) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3195173) (lf 7305739396888977145876) (lf 5167751181)) (node (lf 101717107957927) (lf 139651063988264) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478765) (lf 1130481580922486792) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488007) (lf 3244363) (lf 8707908128071660404772) (lf 100615985488007)) (node (lf 4362575917) (lf 1116999922857476160) (lf 4362575917) (lf 4362575917)) (node (lf 8191327264458147414166) (lf 1116988373152940072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662171728) (lf 1130511269750145062) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88859811120685952352403462) (lf 3309943) (lf 127556637229126) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 1144037463741677664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523604055) (lf 7379562416274619760686) (lf 8523604055) (lf 8523604055)) (node (lf 113038991888536552793096246) (lf 7674476113383164837896) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13221798021) (lf 14093884496544902398014) (lf 81373390077966) (lf 13221798021)) (node (lf 16174817453) (lf 17047249022) (lf 16174817453) (lf 16174817453)) (node (lf 15772262603) (lf 139650057355316) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 9150503904843137646664) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3309867) (lf 8707601875600417259542) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 819750794189783086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16175079633) (lf 1116979577059868702) (lf 16175079633) (lf 16175079633)) (node (lf 139104127639757) (lf 1130484879725854732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1810621) (lf 3408215) (lf 118758396592166) (lf 1810621)) (node (lf 4362592311) (lf 1135017070347386952) (lf 4362592311) (lf 4362592311)) (node (lf 12691900403601495457864) (lf 109956800512040) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16443662547) (lf 1130538758749208632) (lf 16443662547) (lf 16443662547))) (node (node (lf 31338833158153) (lf 3408255) (lf 130856380121176) (lf 31338833158153)) (node (lf 15503794375) (lf 10603528222) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457348688) (lf 9372080992216517935150) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 135805189939383) (lf 7305649318299359805448) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 7969741115451901263886) (lf 13355786375)) (node (lf 31339638464533) (lf 963877533244899358) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827939107644646129676) (lf 131954281152576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642281) (lf 9372081006510169096264) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1543675923) (lf 3178809) (lf 118757322850326) (lf 1543675923)) (node (lf 106115288719541) (lf 107214463991860) (lf 106115288719541) (lf 106115288719541)) (node (lf 48933972254741) (lf 9150404802561591132190) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007368015970476) (lf 1130537656418992142) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1843359) (lf 3490145) (lf 114361557975096) (lf 1843359)) (node (lf 17114325175) (lf 1144026466477916236) (lf 17114325175) (lf 17114325175)) (node (lf 778315) (lf 1008923970718318632) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 1130533262130511942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8633859947400709554314) (lf 13087637548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 11677319208) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 9150485879449511854132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528305946681) (lf 7305793433487435923464) (lf 66528305946681) (lf 66528305946681)))))) (node (node (node (node (node (lf 286725) (lf 13872496542763149099064) (lf 9076680864566774104072) (lf 286725)) (node (lf 11068532865973856059428) (lf 12080021539) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874309) (lf 13690830888) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 1080962874132299828) (lf 1876131) (lf 1876131))) (node (node (lf 13355901063) (lf 3383707) (lf 9076545759876487626766) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 1080971123556745246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 13422461000) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807456308923179341512744) (lf 1144026463994544204) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161191059) (lf 3391803) (lf 7969741127546529169444) (lf 14161191059)) (node (lf 1116998273120780468) (lf 1116991674574110772) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 102762974726248130400632900) (lf 963857187447930910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574823) (lf 1130494775867523092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 319523) (lf 3228003) (lf 134152767569976) (lf 319523)) (node (lf 1441187619047702584) (lf 123151745450051) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 1117015860944044072) (lf 1810643) (lf 1810643)) (node (lf 112434676557187076642734132) (lf 16845946950) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1597575) (lf 1121530463204868280) (lf 9076842994153359736840) (lf 1597575)) (node (lf 8707709974640019669132) (lf 13691543628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 123156845821996) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 9298059833138968330294) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3162391) (lf 129751902421006) (lf 5033287691)) (node (lf 9002839869819446395028) (lf 112163272884264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040730767) (lf 16107044948) (lf 16040730767) (lf 16040730767)) (node (lf 7449960523) (lf 1144050653250650196) (lf 7449960523) (lf 7449960523))) (node (node (lf 47830836371475) (lf 3342661) (lf 8707745998485074772004) (lf 47830836371475)) (node (lf 1548459) (lf 918839888039215168) (lf 1548459) (lf 1548459)) (node (lf 122610110881991) (lf 9372080983420424912926) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114718439) (lf 1130533258909286422) (lf 17114718439) (lf 17114718439))) (node (node (lf 810742502000967812) (lf 3342703) (lf 127556503011396) (lf 810742502000967812)) (node (lf 1663171) (lf 1135024764781297750) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 1135001672419541036) (lf 8389369933) (lf 8389369933)) (node (lf 66528440377431) (lf 1130538761970434152) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 4630683653) (lf 139104664527069) (lf 7231871351402665394188) (lf 4630683653)) (node (lf 16040583343) (lf 16107044931) (lf 16040583343) (lf 16040583343)) (node (lf 8560262142083443769540) (lf 139649654702126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 1135012667535818816) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 3162407) (lf 7674737328758622568468) (lf 11610988677)) (node (lf 100617327796375) (lf 918841537910636588) (lf 100617327796375) (lf 100617327796375)) (node (lf 7583965261) (lf 138555109113976) (lf 7583965261) (lf 7583965261)) (node (lf 68727060930605) (lf 1130511267736879112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963857191810515078) (lf 3457357) (lf 130852890460196) (lf 963857191810515078)) (node (lf 12953559221) (lf 918844288233209928) (lf 12953559221) (lf 12953559221)) (node (lf 1777753) (lf 98961684070440) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 1130533259983028262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819750800901554310) (lf 3187075) (lf 9076770976141740277840) (lf 819750800901554310)) (node (lf 918844288368394372) (lf 1135039058432458864) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114603743) (lf 9371864819434403758126) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672215) (lf 7231790284410349322248) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 2617319431) (lf 1148555360443547838) (lf 6125057700878335901710) (lf 2617319431)) (node (lf 16107700396) (lf 810737553727979550) (lf 16107700396) (lf 16107700396)) (node (lf 44535388921925) (lf 117659958689846) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 1135017065582329928) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 3506477) (lf 6789149499130388987926) (lf 11745222791)) (node (lf 35737953558569) (lf 95668451049518) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080987069898653896) (lf 9150359766565317345310) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823917) (lf 1130517865075179532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551816850382935736334) (lf 3277145) (lf 135251071254566) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 112163272949836) (lf 4228309023) (lf 4228309023)) (node (lf 136903762043081) (lf 1135017065582231592) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056519836713138) (lf 1130522266879852612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10920940896786378440740) (lf 112161125400643) (lf 134156257230956) (lf 10920940896786378440740)) (node (lf 14430036103) (lf 105563719991326) (lf 14430036103) (lf 14430036103)) (node (lf 15101305049) (lf 7379562419573154644020) (lf 15101305049) (lf 15101305049)) (node (lf 9372063017957162926262) (lf 7674593206973476683784) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 548871) (lf 136905775456473) (lf 8560181037701221892104) (lf 548871)) (node (lf 11611234469) (lf 12214255651) (lf 11611234469) (lf 11611234469)) (node (lf 57729259970569) (lf 16107044904) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 9150593965840568942644) (lf 1892515) (lf 1892515))) (node (node (lf 2751537159) (lf 3293449) (lf 101164599672846) (lf 2751537159)) (node (lf 99517816152213) (lf 1144003926154002462) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 136352864600136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915977) (lf 9371909871923351961676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3375425) (lf 7231952429390097743908) (lf 1220629)) (node (lf 516157) (lf 864791194952532022) (lf 516157) (lf 516157)) (node (lf 65426915254343) (lf 8265105202209998159902) (lf 65426915254343) (lf 65426915254343)) (node (lf 13503584177088541540398) (lf 1130522263658627092) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1368227) (lf 3211625) (lf 8560181070686570725444) (lf 1368227)) (node (lf 175926223028280) (lf 138549404860500) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827019) (lf 1144046255204073512) (lf 1827019) (lf 1827019)) (node (lf 139104933028069) (lf 1130538760359821392) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1335443) (lf 2072827) (lf 6051171644292049518604) (lf 1335443)) (node (lf 61026049777679) (lf 688195) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 139649520484396) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 9150548930943806783542) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3359007) (lf 6789140490831622602772) (lf 11476787339)) (node (lf 31339772698647) (lf 123158389325864) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065159878) (lf 123159664394326) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906726059) (lf 9298239994716249522262) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777031044682629126) (lf 3260743) (lf 8707755005684329529380) (lf 10256777031044682629126)) (node (lf 2056383) (lf 107215269298240) (lf 2056383) (lf 2056383)) (node (lf 135804250415255) (lf 810743593928343592) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372026984762366017710) (lf 16845553686) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8412526040113556504708) (lf 3482023) (lf 7969930297422576746566) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1144031961552699459) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353229) (lf 9372080991117006307372) (lf 16980353229) (lf 16980353229)) (node (lf 66528440148023) (lf 16846258284) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 11074084997) (lf 1139548161054572732) (lf 114358605185036) (lf 11074084997)) (node (lf 131403384971407) (lf 16644595832) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769480) (lf 112162266251316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986815079) (lf 9150593972437638709312) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3309863) (lf 129752305074196) (lf 1171471)) (node (lf 135802505322663) (lf 1080958479508570156) (lf 135802505322663) (lf 135802505322663)) (node (lf 7584096337) (lf 810734797835272222) (lf 7584096337) (lf 7584096337)) (node (lf 68726792233005) (lf 1130531058946473992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 253979) (lf 3162451) (lf 7674674288259443916838) (lf 253979)) (node (lf 12685058221) (lf 963880282359513160) (lf 12685058221) (lf 12685058221)) (node (lf 53332287348809) (lf 1080963973643681832) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175177961) (lf 1130512370469748792) (lf 16175177961) (lf 16175177961))) (node (node (lf 8486322024707295297670) (lf 3416479) (lf 127557308317776) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1144046255204073539) (lf 1630279) (lf 1630279)) (node (lf 2089183) (lf 9150548926545760272430) (lf 2089183) (lf 2089183)) (node (lf 136905775308983) (lf 6789077433839769534472) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 7674584203072756809742) (lf 4764852231)) (node (lf 12282405043) (lf 900827138461597726) (lf 12282405043) (lf 12282405043)) (node (lf 51132727140421) (lf 138550679928886) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577781959) (lf 9371909869724328706120) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940877) (lf 3457327) (lf 101165136543766) (lf 5435940877)) (node (lf 66524816023605) (lf 1116999921649516590) (lf 66524816023605) (lf 66524816023605)) (node (lf 16309215443) (lf 8264925058224903012382) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 1130537656284774412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546511) (lf 3490139) (lf 9002893914660080746552) (lf 10671546511)) (node (lf 8523341855) (lf 1008918473160097859) (lf 8523341855) (lf 8523341855)) (node (lf 136354006221000) (lf 1080976068271767592) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329415253) (lf 1130537660042870852) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154485291) (lf 13087522846) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 117658348077086) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 9150449850652492824628) (lf 843877) (lf 843877)) (node (lf 66528440393817) (lf 7231952413996934955016) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 1106053) (lf 136905641238713) (lf 8560226073697495678984) (lf 1106053)) (node (lf 130303739125925) (lf 12885426211) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 95669054717996) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 7527136373262611120182) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152082650513412) (lf 3162383) (lf 108861181181966) (lf 9740205152082650513412)) (node (lf 134702591025317) (lf 95668450738216) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898083468) (lf 117661435084876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063176) (lf 9150666036628746534988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1243039680132456466) (lf 3506497) (lf 8707691955289546227748) (lf 1243039680132456466)) (node (lf 516147) (lf 963870386754863158) (lf 516147) (lf 516147)) (node (lf 52232641372183) (lf 9371909846634584522782) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194343) (lf 1130537656821645332) (lf 16175194343) (lf 16175194343))) (node (node (lf 29140078370853) (lf 3342697) (lf 8707800059272789360708) (lf 29140078370853)) (node (lf 1581241) (lf 139646433132611) (lf 1581241) (lf 1581241)) (node (lf 2056395) (lf 7084360466799689891884) (lf 2056395) (lf 2056395)) (node (lf 1135043461982863588) (lf 1130534362850115672) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 872488965) (lf 2072701) (lf 6789140486433576091660) (lf 872488965)) (node (lf 11142328850567594852366) (lf 14362001475) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 109962840309806) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 8855337980866691924032) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167489035) (lf 3490079) (lf 8560027921910960783380) (lf 5167489035)) (node (lf 65424633159703) (lf 138549404860456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071978771065127054) (lf 139652339056726) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1941613) (lf 9372081028500401651824) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 3408201) (lf 8560262117887677497380) (lf 100615985488019)) (node (lf 1126004373065187498) (lf 1080969474624847936) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 135804653068487) (lf 95663149137960) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856913489) (lf 1130537657895387172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88858040197222780681601030) (lf 3342709) (lf 114362497499206) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 1135030262339436640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338135) (lf 7084369475098456277038) (lf 6510338135) (lf 6510338135)) (node (lf 69826975162423) (lf 1130538762775740532) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221601413) (lf 69826975227999) (lf 135249326424076) (lf 13221601413)) (node (lf 12953444525) (lf 16913031292) (lf 12953444525) (lf 12953444525)) (node (lf 5167996939) (lf 131953475846196) (lf 5167996939) (lf 5167996939)) (node (lf 7449927751) (lf 9298276011418640646208) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154370575) (lf 3162411) (lf 7305649325995941199894) (lf 3154370575)) (node (lf 9076653869361651925142) (lf 1144008874291871788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16174948557) (lf 963857187447570462) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091627) (lf 1130538755527983112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1810581) (lf 3473749) (lf 7674737338654227218470) (lf 1810581)) (node (lf 16980091053) (lf 1117002671837872200) (lf 16980091053) (lf 16980091053)) (node (lf 66526963769429) (lf 1080969471201902632) (lf 66526963769429) (lf 66526963769429)) (node (lf 1990771) (lf 1130533261190987832) (lf 1990771) (lf 1990771))) (node (node (lf 31338833174537) (lf 3539325) (lf 127557845188696) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 1144050657881211000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 9371954891426951331886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323415) (lf 6125057697579801018376) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 6789149494732342476814) (lf 9597689991)) (node (lf 16308953267) (lf 107212987596830) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947140) (lf 12885590080) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 9372026963314640552008) (lf 1908841) (lf 1908841))) (node (node (lf 149538950201356) (lf 3359031) (lf 108861718052886) (lf 149538950201356)) (node (lf 11511308765289750364200) (lf 900818892459933748) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 64327135158341) (lf 7896026205547059920926) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298240007368016167116) (lf 1130522263255973902) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14966841503) (lf 3408225) (lf 7969930289725995352120) (lf 14966841503)) (node (lf 17114341567) (lf 1117004868713644108) (lf 17114341567) (lf 17114341567)) (node (lf 761939) (lf 117653516222504) (lf 761939) (lf 761939)) (node (lf 66528305913909) (lf 16845930564) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15772000427) (lf 11543085091) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 138549069316126) (lf 40136939708425) (lf 40136939708425)) (node (lf 843843) (lf 900818887158333492) (lf 843843) (lf 843843)) (node (lf 66528440164409) (lf 9002839845076273135624) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1597573) (lf 1121531563521933496) (lf 114358336749576) (lf 1597573)) (node (lf 15906218149) (lf 13423108168) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614661) (lf 109962706092076) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 9371810780636921724982) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3457297) (lf 9076734911060837531662) (lf 109960357789828)) (node (lf 134702322458773) (lf 109955995164712) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040730823) (lf 138552156323916) (lf 16040730823) (lf 16040730823)) (node (lf 1117024664621465800) (lf 1135030259721961556) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 12147925125) (lf 3195205) (lf 101166076067876) (lf 12147925125)) (node (lf 417835) (lf 1080963973643788342) (lf 417835) (lf 417835)) (node (lf 103367511432038939215151126) (lf 9150666011339979096094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194287) (lf 1130504671606538262) (lf 16175194287) (lf 16175194287))) (node (node (lf 88255274414894044026257412) (lf 3211631) (lf 8560262135479863541828) (lf 88255274414894044026257412)) (node (lf 614467) (lf 1008923977362178134) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 864785692092792876) (lf 6510321741) (lf 6510321741)) (node (lf 1135041812513980596) (lf 16846094424) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1409392645) (lf 14020088513050675347516) (lf 8560027917512914272268) (lf 1409392645)) (node (lf 12819226791) (lf 15033172035) (lf 12819226791) (lf 12819226791)) (node (lf 128107668971721) (lf 123156980039726) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 8265060184905422045248) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270128132100) (lf 3227941) (lf 101165002326036) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 819749701120606252) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843418185) (lf 139653010145376) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930661) (lf 1130484879457419272) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 118208171532423) (lf 3293515) (lf 9003056033251550101540) (lf 118208171532423)) (node (lf 8389140541) (lf 1135012670153392192) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002144061571222) (lf 1135002771930857512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792662138960) (lf 1130512369261789222) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100617059360903) (lf 3424633) (lf 129755660517446) (lf 100617059360903)) (node (lf 125907840344261) (lf 1117024657037197347) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 7527136368864564609070) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672243) (lf 6051171642093026263048) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 7231862348606289805445) (lf 14093884496544365527102) (lf 6051207674188580175886) (lf 7231862348606289805445)) (node (lf 12886327468) (lf 89620801191966) (lf 12886327468) (lf 12886327468)) (node (lf 13758980235) (lf 105565330604086) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 9371864833728054919240) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 3375405) (lf 8781388851895389683734) (lf 10671480971)) (node (lf 1515577) (lf 864786796906020910) (lf 1515577) (lf 1515577)) (node (lf 123709085556937) (lf 1134993975837786142) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639725) (lf 1130493675819008012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 120958896734348) (lf 3424599) (lf 127554489745446) (lf 120958896734348)) (node (lf 4362592303) (lf 1144024264971190339) (lf 4362592303) (lf 4362592303)) (node (lf 12691900407449987498056) (lf 963880277192015912) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16443662515) (lf 16845832248) (lf 16443662515) (lf 16443662515))) (node (node (lf 57728185999397) (lf 3441023) (lf 134154915053656) (lf 57728185999397)) (node (lf 13490512007) (lf 94568603549726) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401457315920) (lf 7084369478396991160372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968363734) (lf 90169080578056) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 8560036925811680657422) (lf 10134610055)) (node (lf 64325255864357) (lf 1008895937332641822) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114897932) (lf 136352327729216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 963882476215369804) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3422740499) (lf 3211577) (lf 134150485868566) (lf 3422740499)) (node (lf 136901614297269) (lf 1008905283517022260) (lf 136901614297269) (lf 136901614297269)) (node (lf 64327403610133) (lf 9297978755151535980574) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298226494919463764140) (lf 1130538755930636302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1843393) (lf 3514795) (lf 118759604551736) (lf 1843393)) (node (lf 12819226783) (lf 1144026463994478659) (lf 12819226783) (lf 12819226783)) (node (lf 778267) (lf 1080981565829988392) (lf 778267) (lf 778267)) (node (lf 112434676557187077582389332) (lf 1130534361642156102) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1417261) (lf 11677319203) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 12080021544) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 9298059832039456702516) (lf 1892581) (lf 1892581)) (node (lf 66527500640313) (lf 7674728314962298044424) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 548869) (lf 136905775554793) (lf 107761266884616) (lf 548869)) (node (lf 11068532857727317475340) (lf 12080930868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120437257) (lf 688168) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1116991671688134708) (lf 1925351) (lf 1925351))) (node (node (lf 13356032135) (lf 3178761) (lf 91268994875406) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 1116999920575774750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306155323533) (lf 117661166649416) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 8265105227498765598796) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013723795) (lf 3473723) (lf 8560036937906308562980) (lf 12013723795)) (node (lf 136351858475188) (lf 1116999922052169780) (lf 136351858475188) (lf 136351858475188)) (node (lf 102762089264516544363790356) (lf 1008893184392724510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574767) (lf 1130504671472320532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 352291) (lf 3309923) (lf 135252279214136) (lf 352291)) (node (lf 1441187619047702584) (lf 131948912214083) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810635) (lf 1144037459110920232) (lf 1810635) (lf 1810635)) (node (lf 139104933028083) (lf 1130531063778312272) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1204363) (lf 2056315) (lf 127552476479496) (lf 1204363)) (node (lf 1433647) (lf 13690830915) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 131952938975276) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 9371846809433940754486) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3211543) (lf 130851414065166) (lf 80396297311661228071944203)) (node (lf 9002857884217955877012) (lf 13086916648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 13624729743) (lf 16643981396) (lf 13624729743) (lf 13624729743)) (node (lf 7449960491) (lf 1144052852273938516) (lf 7449960491) (lf 7449960491))) (node (node (lf 30238650327047) (lf 3162439) (lf 8781532974780047196196) (lf 30238650327047)) (node (lf 2056381) (lf 918839882200670272) (lf 2056381) (lf 2056381)) (node (lf 122610110881943) (lf 900814488306286632) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203773452463) (lf 1130537656955863062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1026919682631049378) (lf 3375473) (lf 129755526299716) (lf 1026919682631049378)) (node (lf 1728707) (lf 1135024762163740739) (lf 1728707) (lf 1728707)) (node (lf 15101305037) (lf 9150548925446248644652) (lf 15101305037) (lf 15101305037)) (node (lf 66528440377399) (lf 16846225512) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 4630814725) (lf 139104664527037) (lf 101164465455116) (lf 4630814725)) (node (lf 16040452239) (lf 16107724912) (lf 16040452239) (lf 16040452239)) (node (lf 7969930299079227113608) (lf 100067638165556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 8265105220901695832128) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758472325) (lf 3211559) (lf 8560226080294565445652) (lf 13758472325)) (node (lf 135801968418983) (lf 94563637682220) (lf 135801968418983) (lf 135801968418983)) (node (lf 62128917192777) (lf 139654620758136) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722466349) (lf 1130512367248523272) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851410) (lf 3490125) (lf 134151425392676) (lf 963870386419851410)) (node (lf 12953559213) (lf 109956800512067) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348821) (lf 900819985864507432) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194345) (lf 1130537658029604902) (lf 16175194345) (lf 16175194345))) (node (node (lf 1035927981531652258) (lf 3219847) (lf 118761215164496) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 1135039055815114819) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827031) (lf 1135002771931168814) (lf 1827031) (lf 1827031)) (node (lf 140204444672183) (lf 7305577260705321746440) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4764803079) (lf 1148555359906676926) (lf 6789140487533087719438) (lf 4764803079)) (node (lf 1466419) (lf 819744752982736926) (lf 1466419) (lf 1466419)) (node (lf 59928820162635) (lf 123157516910646) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577847527) (lf 1144024264971288648) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 3522861) (lf 7674593214670058078230) (lf 11745353871)) (node (lf 66524816023607) (lf 107214061338670) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728595) (lf 6715398556030482104350) (lf 1728595) (lf 1728595)) (node (lf 139104396091597) (lf 1130522263121756172) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10551960982613777399830) (lf 3359067) (lf 7305793459875714990136) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 963882476215304259) (lf 8523341879) (lf 8523341879)) (node (lf 136904298930377) (lf 1144024264971190312) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157))) (node (node (lf 10920940896786378440712) (lf 131954482479139) (lf 135255768875116) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 109961766567966) (lf 15503777927) (lf 15503777927)) (node (lf 15101305041) (lf 7527136372163099492404) (lf 15101305041) (lf 15101305041)) (node (lf 9372058511608756486326) (lf 8560036922513145774088) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 155659) (lf 136905775456441) (lf 9002902895471056437256) (lf 155659)) (node (lf 11611234445) (lf 12215148598) (lf 11611234445) (lf 11611234445)) (node (lf 57730333810761) (lf 16643981352) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 9298167918430513791028) (lf 1990891) (lf 1990891))) (node (node (lf 4899020807) (lf 3326217) (lf 7674728318260832927758) (lf 4899020807)) (node (lf 134702322573477) (lf 1144021518340046878) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 138551887888456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803301) (lf 8855446073854818779212) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801122323) (lf 3408193) (lf 7305739405685070168100) (lf 46732801122323)) (node (lf 499755) (lf 900819991971561526) (lf 499755) (lf 499755)) (node (lf 48934106488855) (lf 8855401012569777553438) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735787) (lf 1130531059751780372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1400995) (lf 3228009) (lf 108864805060676) (lf 1400995)) (node (lf 175926223011896) (lf 138546787287107) (lf 175926223011896) (lf 175926223011896)) (node (lf 2056415) (lf 1144050653250650152) (lf 2056415) (lf 2056415)) (node (lf 139104933028021) (lf 16846028880) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1597587) (lf 2089211) (lf 6051198665889813790732) (lf 1597587)) (node (lf 11142112669538808283150) (lf 1597524) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 98967723868206) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 8855446061760190873654) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3408159) (lf 7231862348601457147924) (lf 13624270987)) (node (lf 65424767508519) (lf 131952334995496) (lf 65424767508519) (lf 65424767508519)) (node (lf 999913480043151502) (lf 131955757547606) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943819) (lf 9372026971011221946454) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256777044239291965458) (lf 3293511) (lf 9002902910864219226148) (lf 10256777044239291965458)) (node (lf 1466539) (lf 963875884313002048) (lf 1466539) (lf 1466539)) (node (lf 135804116164807) (lf 819750793317302312) (lf 135804116164807) (lf 135804116164807)) (node (lf 1974385) (lf 1130504672546062372) (lf 1974385) (lf 1974385))) (node (node (lf 1368103) (lf 3195253) (lf 8560226107782356140102) (lf 1368103)) (node (lf 46734412128261) (lf 1144031966183538774) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810637) (lf 7084360467899201519662) (lf 1810637) (lf 1810637)) (node (lf 69826975260759) (lf 1130537662861443182) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221568645) (lf 1139548160517701820) (lf 118756651761676) (lf 13221568645)) (node (lf 131403384938639) (lf 16912449571) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 12080283700) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 9371954901322555981888) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080497675) (lf 3326247) (lf 134150351650836) (lf 2080497675)) (node (lf 135801968320663) (lf 1080971124496269356) (lf 135801968320663) (lf 135801968320663)) (node (lf 12396716473473078755400) (lf 900806791724859422) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 110016824881924623630630988) (lf 1130533257969762312) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 221203) (lf 3375445) (lf 101166210285606) (lf 221203)) (node (lf 1548469) (lf 963880277192015939) (lf 1548469) (lf 1548469)) (node (lf 66526963769431) (lf 1116992771199516712) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175177937) (lf 972878680487821339) (lf 16175177937) (lf 16175177937))) (node (node (lf 31338833174565) (lf 3441021) (lf 129756331606096) (lf 31338833174565)) (node (lf 12027736550504451858498) (lf 1144046259834699888) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1826975) (lf 9298122879135705120814) (lf 1826975) (lf 1826975)) (node (lf 140204310421719) (lf 7231799291609604079624) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617434119) (lf 3195139) (lf 7969732108252646506510) (lf 2617434119)) (node (lf 12148170899) (lf 918823944785068062) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162629) (lf 139650191573046) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 8855446071655795523656) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435940873) (lf 3506479) (lf 7674728322658879438870) (lf 5435940873)) (node (lf 66524279119913) (lf 1135002774548742190) (lf 66524279119913) (lf 66524279119913)) (node (lf 14430134419) (lf 7379508364282998194206) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 16845471756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12819095703) (lf 3539291) (lf 107764488110136) (lf 12819095703)) (node (lf 12953575607) (lf 1008918479804039244) (lf 12953575607) (lf 12953575607)) (node (lf 1117015867454570696) (lf 1117004865827602472) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329415221) (lf 1130538759554515012) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 90068884478223274941366282) (lf 327715) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 123155906297886) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 9298023803242437673012) (lf 876645) (lf 876645)) (node (lf 66528440393785) (lf 7305739390291907379208) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1138821) (lf 136905641107641) (lf 8707800026287440527368) (lf 1138821)) (node (lf 130303739125901) (lf 12886237248) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877828) (lf 98967589650476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 864791189650931766) (lf 1990819) (lf 1990819))) (node (node (lf 9195012228) (lf 3244303) (lf 7969930266636251168782) (lf 9195012228)) (node (lf 134702591025301) (lf 105564055535656) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027415751) (lf 123158993305676) (lf 14027415751) (lf 14027415751)) (node (lf 1117024664621465828) (lf 1080981565829988436) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182981059645083369476) (lf 3522881) (lf 8781478931584518651940) (lf 10182981059645083369476)) (node (lf 516139) (lf 1008906383028650038) (lf 516139) (lf 516139)) (node (lf 65426780905495) (lf 8855446048566051340318) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192058031) (lf 1130538756333289492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139809902597) (lf 3195245) (lf 9002947964452679057476) (lf 29139809902597)) (node (lf 1597507) (lf 139651063988308) (lf 1597507) (lf 1597507)) (node (lf 1126021967398977738) (lf 7379508371979579588652) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9298276040563618513076) (lf 1130537661385048152) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1409359877) (lf 68727329366109) (lf 7231862344203410636812) (lf 1409359877)) (node (lf 11745452199) (lf 14362894422) (lf 11745452199) (lf 11745452199)) (node (lf 128107668906181) (lf 112161863598126) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 9150485886046581620800) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005381) (lf 3522847) (lf 8707601874500905631764) (lf 3020005381)) (node (lf 93696104730989123407855654) (lf 138551552344104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1071978770662473870) (lf 131956428636256) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727060930667) (lf 2056219) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118208171532435) (lf 3457353) (lf 8707836070477622345764) (lf 118208171532435)) (node (lf 1548349) (lf 1080969471201927232) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 1008901980485435432) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695761) (lf 16845668388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88859811084653856798556166) (lf 3252619) (lf 8560262136579375169606) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1135030264486920288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523620447) (lf 7896026214343152943150) (lf 8523620447) (lf 8523620447)) (node (lf 69826975031351) (lf 16846323828) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074183301) (lf 14093884496544902529118) (lf 6051198666989325418510) (lf 11074183301)) (node (lf 16174669997) (lf 17046986878) (lf 16174669997) (lf 16174669997)) (node (lf 12175328511995280900106) (lf 136351522422836) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449927719) (lf 918844280784126024) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 3195179) (lf 7969732112650693017622) (lf 25840603750407)) (node (lf 9076626847213796245654) (lf 1144021519279570988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206729) (lf 1008893184392364062) (lf 15101206729) (lf 15101206729)) (node (lf 132507057873101) (lf 16845438984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1548429) (lf 3539285) (lf 108862791794726) (lf 1548429)) (node (lf 2072765) (lf 1135017068199903304) (lf 2072765) (lf 2072765)) (node (lf 66526426865737) (lf 1135012667535654952) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986913395) (lf 1130534360702631992) (lf 7986913395) (lf 7986913395))) (node (node (lf 57728185999399) (lf 3359103) (lf 9003074076237361938520) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 1144052854756982908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944728738600517712) (lf 9372026949020989390894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323383) (lf 6789140484234552836104) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 7231871352502177021966) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 963859941058854942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827885064449117683724) (lf 117660629778496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642341) (lf 9298276015816687157320) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 149538950201352) (lf 3408183) (lf 8560226081394077073430) (lf 149538950201352)) (node (lf 11511308769138242404392) (lf 918833290969448500) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 46734814781461) (lf 8264961087021922041886) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007368016167084) (lf 1130531059349127182) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 999903581552427150) (lf 3440993) (lf 8560226100085774745656) (lf 999903581552427150)) (node (lf 12819292335) (lf 1117004870861127756) (lf 12819292335) (lf 12819292335)) (node (lf 761931) (lf 131948912214056) (lf 761931) (lf 761931)) (node (lf 68727329300565) (lf 1130517868967493702) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11745452171) (lf 11544059948) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 139648580960286) (lf 48933703852103) (lf 48933703852103)) (node (lf 942187) (lf 7896107282434980642868) (lf 942187) (lf 942187)) (node (lf 66528306077785) (lf 9076626821371245559816) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 1138823) (lf 1121531563521802424) (lf 8560262102494514708488) (lf 1138823)) (node (lf 15906218125) (lf 13422362691) (lf 15906218125) (lf 15906218125)) (node (lf 119310502125765) (lf 112161729380396) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 7896107283534492270646) (lf 7315726437) (lf 7315726437))) (node (node (lf 13422895238) (lf 3522833) (lf 114358739402766) (lf 13422895238)) (node (lf 6936804533563976614036) (lf 109964249595944) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027382927) (lf 139651667968076) (lf 14027382927) (lf 14027382927)) (node (lf 1117024664621449416) (lf 1117024657037197396) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 98966046916740) (lf 3227973) (lf 7305793448880598712356) (lf 98966046916740)) (node (lf 94905178124558540946620442) (lf 1135007172595253302) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441748167) (lf 9298239963929923944478) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114718443) (lf 1130511268676403222) (lf 17114718443) (lf 17114718443))) (node (node (lf 99517413499013) (lf 3244399) (lf 9076770969544670511172) (lf 99517413499013)) (node (lf 680003) (lf 1080981565829988419) (lf 680003) (lf 680003)) (node (lf 8389402717) (lf 7527172396562072010796) (lf 8389402717) (lf 8389402717)) (node (lf 1135043461982748852) (lf 1130533264412213352) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 2483134469) (lf 14020088513050675216444) (lf 8781388846397831544844) (lf 2483134469)) (node (lf 11745419407) (lf 15033983072) (lf 11745419407) (lf 11745419407)) (node (lf 119311039013001) (lf 131953073193006) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1008911876090396736) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988683) (lf 3260709) (lf 7305793440084505690132) (lf 11610988683)) (node (lf 101717107859607) (lf 864785697394393132) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448841) (lf 136355548954736) (lf 5436448841) (lf 5436448841)) (node (lf 62129722662989) (lf 1130485978969063432) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118209782210711) (lf 3375437) (lf 9076843009546522525732) (lf 118209782210711)) (node (lf 4094074925) (lf 1135012667535679552) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 1144009971319816232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1657386792527921232) (lf 1130517866820010022) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 127005875364007) (lf 3449251) (lf 134153707094086) (lf 127005875364007)) (node (lf 112713432342661) (lf 1117024659922944112) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523603999) (lf 864786791604420654) (lf 8523603999) (lf 8523603999)) (node (lf 136905775538391) (lf 6789041405042750504968) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1105927) (lf 115457101795695841518534718) (lf 6124994650483552600078) (lf 1105927)) (node (lf 16107552940) (lf 774708756708950046) (lf 16107552940) (lf 16107552940)) (node (lf 1925323) (lf 109963377180726) (lf 1925323) (lf 1925323)) (node (lf 16040927463) (lf 963880277192114248) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 3391789) (lf 9002749780780306956310) (lf 11745222795)) (node (lf 35737953558581) (lf 900827139535339566) (lf 35737953558581) (lf 35737953558581)) (node (lf 132505178579145) (lf 1144001175226744862) (lf 132505178579145) (lf 132505178579145)) (node (lf 130307900154029) (lf 1130494775330652172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302559) (lf 3490135) (lf 129753513033766) (lf 1302559)) (node (lf 4362592287) (lf 1144024269602144328) (lf 4362592287) (lf 4362592287)) (node (lf 12691900407449987481672) (lf 1008916274136809512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16577880275) (lf 891820483057057819) (lf 16577880275) (lf 16577880275))) (node (node (lf 57727112224777) (lf 3473791) (lf 135254426697816) (lf 57727112224777)) (node (lf 127008023060679) (lf 95668115193886) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098192) (lf 7379517383576880857140) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957968363702) (lf 6789149491433807593480) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 8707610878401625505806) (lf 11208351879)) (node (lf 64325255864341) (lf 1008913529518686238) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724082885) (lf 138551351017536) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 1008918473160163404) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5570224147) (lf 3277113) (lf 6789149506826970382372) (lf 5570224147)) (node (lf 136902151184567) (lf 1008905279020490804) (lf 136902151184567) (lf 136902151184567)) (node (lf 64327672045637) (lf 7896107270340352737310) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298240007367613317292) (lf 16845488142) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15033958558) (lf 3539297) (lf 127555697705016) (lf 15033958558)) (node (lf 17114325167) (lf 1144026468625399884) (lf 17114325167) (lf 17114325167)) (node (lf 680011) (lf 1117010363385823272) (lf 680011) (lf 680011)) (node (lf 112434676557187077582389300) (lf 1130537660177088582) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 59926403964965) (lf 11678277678) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964745) (lf 12214255656) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 9371846808334429126708) (lf 1925349) (lf 1925349)) (node (lf 13872496543863466164312) (lf 7969876220142187741192) (lf 13872496543863466164312) (lf 13872496543863466164312)))))))
set_option maxRecDepth 524288 in
private def p39877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f44ba85d8937b273c400887f90fe26f294ec59f10750ede1cc83b6a5370e6c1e7529991724a5e4e28926a52b0abc6a352938306066241ec82910794a4603b8098907720a441d527b906249ea947c3990c4610141db528d912622f2943c1f106694a061088334a4f71d6c2cb527984f61894021819aa4ef188c204868691f70bd446289c511f549ce0f880ad01d149be2e8838110cd48c626180f4a43b15dc2ec51b3905e17243ec886485370d7414d515586861b3442050f5867a167c2da90e78bb615de1c5847d92f625f448a447788ee15dc23e509d8b4a1b0c8fe509b905e0dd443350998a3a48fc458484f8b5a213a84bc45f1066173438f886706561aca84ac82d109a213c3ac863b0c3502860c5804d0c860a540d5409f8142005404f509380ee027a847c059078921c6444886f802621c443750858bb62174841d1ef12e542061bf8868a0fb18dc1e1507b8c721a6283cc625033110760c6841ca0c70e8c939441d857e072a046c08d00c6107403390f4a0c30dec431441d811a03c4031806500c2017c20e90e720c2417e0c6867103911076046806300ca018482f8671031a017c0e4808d00c6018483142198a520faa046c0f100ca019c030805f011a0864849915502da08fc0c680e9004e118483c841d236541e602f8701095a171c0a2421980ca019c046821922ad107633581c88433023410c806700c24252124c18d0cca072210cc05f02da023c0468067047e49f416582c504323e1419a4219872605fc26d835304c1023e056824901d10236078808d011e0194030805f0432107483c8f3f211e05b4779814b028a0ddc11c810702120cd425384a90726230c2cb5077a4f630d2461c5ab02fd107610c806500c2017c24f841d0fd2230c83b907d210241ec2f484250add42063f487f10ffa1fdc8429075210619b43ac82c30fc5230e3f4852b0a6e41ec84287f10fda41f48418751084e487220ec06100ca086424f9287083a41ec2f4927680030034000926e883b127c030821900ca1274840805f250e41dc83e808d011e230c20e507f8b2e042427948c38c960194030808d011e003400086232462230c3438473017641944c6907f043a21c460e8c23123a135c1dc85471849423e1ec8c02a11309d419a50778746109c33183eaa0db09b4169421980be0634338821903913bce0b6928f01d10a6e19e838a843349e416282cb059e0afc94680f1011a023c030823f048208dc7799089213a426c19a8c030ca60a6c20f842b211e42643f988c3246241b405d821917f10a6e078928d00c208fc7799279058a0b2c11b83350726023c0468c030482426c167909d057e42240c690970fea303c14d869320b30d4c132429b80c2425c844808b2132113c410829b20da41dc940827920b204048e2c059023d0a6e320805b04320a6c0d65179a38a45d48bb87f122f147168e291c10fea472a8e2c7fd0fe6471247ec8bb11f94a3e013814492cb27144c5487590ea25942ad528d8ce2063402f81c90ce2017c1d1928707d6134424f808d00c249e41628c0501762fe41a98eff04794a2e0c681caa51304040a4528787b202340478c0290d320bc43448ff934223fa942c3a1079613441e4528184f641de00580010c961ff43129280883b41dc20e8c02a4f3017c93c48a1938e22824cdc9c513354a0e24b849b0a62165a940c687033649fe45d898c924725c4491527d82da050c01380e8a4f71c1c64841c5831a071282fc49f20bd22ee4e388baa4f306349235277884a15a293ac2df17f949ce295842507d549c60818334a49f015c14e811e9187192c311800b0002493c34380bb132a066443dc87b118508f611e8237066949be3118687245a0ee2920c9a112c922b692088aca0c3418411f90e6a4db169c22c84d3091949ae14786430eba1e7292dd25b11592216456888524d325cc2ed5267934e1cfa831c23f20c5499633781caa4c706340e65261820e050a92fc101028549760bd8be4a4b727644b952598c1e1e5a92bd2430bb5495641785cd0e56219a929c18d0ce20732928c5a709ba1232449c9b71125493e3259230914726844514999936e2662926c351249720b44275249938e2472923c671039549164b9895993b2256246fc9cd11bd490e8fc8974a48327644e4495f92fa257a91fc87f12b948f65fb923b82f2320291cc92312e2230291bc5ad092548d62ad9233923a271c4b14863905e218a918c00d0002188c1db922f8d0e48b648e89c7131948ae1b0836b1b7548a63b98341107d489e35486f6a44b26ac39d469f8bfa1f7a34ec69d0bfa1a7a4ebc6670fbd26ae4eb89d9134d220644089aaa44747bc4e4522185b60cbc129521f831e064419a521d8c6a1a7a90dc8c5138a246a90cc82d06aa1bcc42852179102227407a48d5a4160e1a436c86d11aa07ba478c9cd11e148561d283a70b2d484e274851ca3f747ec39f52118d8a0822907c26d241b07c41a68334a41747e448752098c820f22903c8b9240b2714462520393c6245e1c388839106245a4c0c86d130217ea900c85d13be23b64d688eca3ff08d44d388e993b223a28fec73b108247ee4d491f9939a272a8fbc14d06be0e2c0b491f5921a47ce4ec88aca3e3278445ac97d116947be4ec89d68bbf0e2c1c7c9d713b224321c6c38f061a0e322eec5df0ae617728f6c45f0959) (ReplayFast.packedGroup 6 0x193c1cd932f079d4e9603b93a4a7a310249ec41b98ca206149e881b8a7e701e40c6823f03914fc62c384b2a4674c8c919855ea7d71cc434052fb8b020c7c9f5896c919701bc0c2937311964bea98fc045263d25960af817e918b193c462896525c94dbe31e936ea7df098c9068264a7db098c132920f86ee483a9f5c97d12114fa613c811ea7cf01e49a948cf9216233a9bfc1d726fd4f961be817ea6a3012c493c077012d23160c2839b118a249c0dc935107a94f8e0259290a7c3012c9ea42bb85760cd29efc45909214f760278439252147b635491eca7b701dc0a48019012d4f660229277245a4c7a9ebc079012d4f5603c809ca7a7075c3f9865b27a34ad43435265831a0b3c93253cfa64e1a129e6c5910a854f2e0c682c10cde071a9e4c5cf278f116425641cb831a072c0e482bb04794d4e0c69352a78b14149e1c97512a327344a8531f8732188c98f53b187364ec283fd27b20fd4f06082859687730e641dc53bf902e15b29dec18503714dfe0c2865126fd4d963569364a7770d4419a41cd8106063416781cca773193c1e953b78c421fdc9725247831a491a9dac03701294ece06f8030a763143c1ea495d8a3216044ae89bf12d5491e15f9246a653193c99453538cde4d4a9b6d22d25c94b5696a888ea1031cac84045358a6a4db2254c4a90b2d4ebe1d180850a6e0faa4c1c70b0bf626744e38982a5f301bc97c50858b6e42129d6c553194d4eae13f87ef11f5265e4e38996896b11642cb44b18962163425a48fb83aa0abc47d865a912b271444a499f936e267a9d4c70b119e242c4d253418c6e4d029d3c16d02894e960278098a747173490a490393b2240c18f53a1872a099208bc4fb008a045a9cfc4fd0ab54e761a682a6a737170c2f553998eb21f729cbc0d502654e561569346a72710bc04f5391809602629c7c18d248d4e363e682d6a7171f3429f43c987420f229c4c6610d2d4e1e2c8858d0a714d560258096923b24744e3807326a94e160248096a707012404c534f88764d3a9c0c04509f603ec1dc8131123622964e288a4a6ff0ab40dc537d8b2214e29b7c3a100aa4dba9bdc2270e154de622c84b28cb7061432d5377923a13ec4e389630abd4dd635186d0a6e703ec0985371847e092299ad335125d4dbe24483c6a6db14bc2cb536b8bc215ba10cc3a30cc210ac10c53698caa1c2a9b3c65507a54aa695488cea6cb08e410880ad03f54d8e3de861aa6c3019c99f535f8eba0cd2166c2c7059a0cd29aec39504c54d6e4e389830bf54d6637a86f9108e4a029abc66308424d3a9aac92925814b160c280650cb7196c96253538582072a9a8c50b055605229a0c3a126814c9699286f4a69f18dc34d534d83f20cd29a5c03b26454d260c2865b056a06e29a0c05926814d1e0c2865d03714d16332841ca68719949455341886e0f2299fc39b0cb214341ea533d8482092299dc3ed013d482600a802524114ce61618308a66f4924494533592e22332996c92f265a1a02968d2d112354cce34082270e5e098a998c60f0e59149e10f84890195148e29385230b2d4cbe9938686a65b25c44c9532b8d0e4ca61e99327a52e262a992c60f0f294c8e1cc862d09f20ee2954c90b12620f4a1e8c39b07a115061d18423255114fe29f858b0a814c863ac86410c354c7e27d83b8a63b15c41ec856aa6370e84904531980760252983c2b5260d4c5e1cd83d5025a22a449653158cb2145c1ea5313a5ca019c4c99311812a22364b8888c85b319b403d83ea85af0b5c19482d8a61f18d4409869aa61b01243f2530b8c6a205434d5279830649e2984c79504e21bea983c18525f54c16026930380f6027244bc9b7112d4c0630a86090a560faa97fc019002a050a97ec01502894ade95b8094a5f7194403781b8a5f3061407d82ad037204c4465c8cb1153268445442a98886027a152c2a906460a9297bc14d105616dc1b6885b23e2059a97ac5c707b214e2923c087248d49562e6871910c1366e1bf92548d2b10cc31b86949b2b366c6f783431b29366e19e83390676366a979c5890b060dec432414b8092025c00f80ca828f052c0108146a5e31f1c83052ef85d61e62976c18b00a606923cfc35f0b7248723cccc5705e2312237fc459095d1bee3cf86010f3117fe37f85ff0df54bae26e85a709294ba641485a501764554366820925cf2744471c9ad11c539163b987751c8902be25a84ad015e03a2473c91911cd4b963278686a5c707b411a52e18c8a06b296fc6410f2d412e05d904aa5bb0ddc16852db8202051296cc5fd25af17fc3965201846a20ac90052d592162652969c63d244d4b464e2892707a506660c1803f04020662967c0a901d11f9605480ca8fc31f8430487e4a59b06340e6c66f039923e64df88f8a5971eb43d48c6ea5931f7c3ee82cf0a7526be4e389aea50f4a1c39652c7831e07cc01852c5855e06e2961c0230c354b0632e83d387360f4a95fc39b00e60f5295ec8bf136726844d952bb84da0cd295cc18d0cd6186a95bd205110d0426084852309e54ad6902898aa567249c4e28886a563104c1fc8ec6a55f3d6413d8f14a55b14144e78953937e254a8fec82923f94aae39580e9095d4aa602783c8a54f186c418875f0b2d4a9621b8694a547197c34b52a1863e24344ec8902a53f060c91c819c93970d741c3487d9396)) (q (ReplayFast.packedGroup 6 0x50dc86a94272072149c896861f0e6e1a044c7899112964904267855f08c60f2c0a98641225e42c286ad0d5286a4b0430f8737265950de89980ed072a174c26684c302fe44c4960929713161a0430f94350a1e4ffe9ff8c94a86b40c429390daa85718f437a511580d600f4a0b809f0a8a111402783ed222a444c89592c1125a24c445488cf012e01dc86c850f272f0ab49cb81baa22b027c01e8545088a013c04b8077003e505c1f691332856443c9609297131603b481a8527222a50ce30f87370d0150aea0b83ed03ae438c156942aa86301ac902929726fe4b0486a5427a582143c9bbc92d266749042ae403da21600f4839522f80de4dfa01ec09f00f610b4899803d245e4e14076903aa45f027c03d83ed22664ddc999935500f64e140358185284e436485a922f2079509e3288623284e49244c6868101da13344ca902ea84f2464a19533380f64d5403d938500d650ec328862301da025c8178395003224640a4891b24920aac902898d266606ea9bbc09f084601eca139132807b00f403d913326ee4e14a1d537783ae4472917c045014611c4a185121843e44524cad377123100f604f842300f610b41f69133270a00f489a912120761944917403d80f64e140358185286a00f44ca90d9207a028c020847128624d5485a5431873203ec27d886b12360ed24cac07b0ca249dc9e8898d24924c849aa902e807b4e14035903701464d54891865121a60614857943101f600f44f98994a86b01ec9c2806b286a50dca1dc0ed207950e62a38c08a86f1944311927727a206e44c682ab24924a24a19543580f6509e9c29426a8674c8481753cf87a61cd49e754318d0e188c894542fa52e4b02a16c75f09e550ae03593bd119a24bc9609130a26f118c23780cb043e44daa14c6230ffa06e2a13c0ed206d502e889903528164432a12c6210ff21a1a990c0412641508e31683b8a843173c1bc8176a83f0c8416d541d809e506e31b83c6a8331c7425854178ca2197489554158cc2203c34d5413809e4c0a86fc6370c6a434c86f80452645438686b850d21c15046137810a914f2284453540f8cc2201c9cc5337a66e0f52a06c4590919502e020932125a3193c968540980f24ba24cac8791329501e818850f207550164c58680a27f18f49ef511ba27e446c3f89112a80701ec91454018ba205da22ec45d016148861bb9220a7ff173c37f53fda45a4eda9fad3b70c4601144c6924907714f4e2a78c86a76f188c34253ab8cd20faa9cad2c126b34cd49a3532188e24a3a98fc03d09f611c41da5317a5de4b0289fc7f50ffa44fa98ac58b0b2212ba897c4fd225d48be23880410c4648bc947531385561f9a977c931119e06da974c241259319ac0e452118b064842952c5c30dfd49f633883eaa453198c1f552118b0e12ba8aac63b26b141fe90a907ea13b19bc964507980e24c5a779c40126252766414909c939b19449e948fb80ca23ea4e3c34325d1271603e927c937f01f477949b9868648424dbc3a127e926b603a809693430ff49db498980ca4eaa4c3c3a1264126161cd931492fb01cc9ca497b87064bba4b8c18320f125be414915492db18dc952496b82fa49720b2c14d02c905a60a68168908720a4421419d830606720cdc18303350ece1cc83b2876b0e641da43bb87320eea0b5c14d02d5059e0a68166837706140dd41b5830a06d21eac39b07a906de0c281b690b320ac42c485f9056217a42dc82b10b5215e415885692d320a4914483f905220fa1ebc39b07ad2106414884090bb20ac42e491988124c7a45bc919116d227e48c889e921325f4484494792fa25ea485c97d128d21e648588789203242c480488f9216223a46dc97111b521de4b88876925f25c449748ab92e222aa053c9ad014d25164d68944926f26b449b48d3935a234a44ec9ad113923ce4df88f291a326fc4684907939a241a46bc9cd11ad25064e689409273276449c48f593b223d24b3c9a11371115e4db8456912326dc448494b936e252a439c9c710e513ae4e284ea920b2714482486b938a21aa2fdc9890bf525364c385fa927b26142fd458192de160249dc96b0b0124e64b38580921325b42c0490792d21602275c94d09d5115e49d8456920b24e422b48db927a115a18fc909063d2366483831e91af241418f41ef91b607ba448c8d903dd21ce46b81ee814f2244053401390e6004a435c86b002521de43b801290f321e400953fb8c1e1bda9b3c06d26cd4c060429300a7f301dc9c2534780e64d1a16cc3a305b14d861ff9360a5c3062c97041998c560662084c3a7021149564179254a58301cc960484f905a213a93cc1dd24f1423e1d0908ea0fb0e8483e441d81061072831c08520c541ee332907a811f01fc047476590621d920fdc18f03f52186417886090cb20bc4324867905e219a0e4c18d0391071e0c681c6835b062c0d641ab831606aa0d3c18b034d06a60c581a8878b0e841e243cb87420f2a359c8330d652136416884c909720b44254849905a21221f5c3a307d509de0c8827689e70e9c27941a583160692428c82d10a10f1e1d083c687870e841e1526581064992840c5cd21014ebe33693aea68b020c9a25365831e4d929b8c07f26e146ce1bd91b2a4df20bc9375253810e494a90cc5ad24314fde036807320c94fd624283c6a7b30cbc19582d2879f) (q (ReplayFast.packedGroup 6 0x3b7632881d9036d125603281d92769123e247858709292656311936d2641263ea0684590b0612b2127c24f259124ae9fe9320914b0de416a403d807a41ca43cc0712761085e0bd8bf281a31e1c30d403d807a034404f842f00f24cf425840ab842e1ab405545018bb2241c4ba40d181a20f3401e807925d212c2267c66f0391034604f80d1085a00f48998079270a3cca211c1f90c350ed62c585910965034601e8079013e03441ca8097009e1114923938f057a1c340bf88c32735034601e807922660ed407688a5007a01e49aa92e9013e44cc43c84230ce2072411384cf0ffa1fdc88b910d215a1404325873501a224621dac03d00f244cc07683b5114b4e1481d43b5a26603b401e807925d2263c258913301da00f403c83b5099f4e1481e43b5807a01e49c7913301da4d54974809f07da229431184cf00d24374854864b0e6a0ed2267c623055601e49aa83ed22664e144959031205e192c39a8995099e1a024c7c03d00f24d5404f83ed22664fe44959039207a40bc3258735114a246431181e89297193c311932a925701e49749385207d229604f842322511c362e781768bdf1ac4055c0ab03f514063f4911b27324462267c4c30c4626344c59249114a4a3c1d980030a8e04c21dac91903d348b4340412d997e153c65740fb8cbe18cc3a08696807b41cc04f83ed22661c34221842f087600f4881910522020e6c03681e921a2143c1e88929125a22a407690330a0203ec022812d1462033c437403d813e1c34221803d2272027c21d842f08861fa41f691330bde19749608929125a24c492488a9119e03b481b9041076a44949608931119e24b4454865d0fd2133c0a9806b1dba40c49cb905d2069133e0a99406876b1fa432e92c11252492449888cf01da4104495894b1e621cbc3a683b5099e11bc85b90db0a1e263a798c65d258224a49248931119e03b4820892d115201ac798905727fe4e5c4c790ad1e0641761ca830927da0c2a82bc0ed258224a4924931f131e40ba820c06b00ee4fe449380190066052499182ab208206ec31a822d282e40fa81bc65d00d640dc9fc90d30a1e4e5c886839502a60c2485782ab26e50ed62aa84c3217201141da4f318a1e4384854866121be1a5a2f7c5ef013d263e32e839b00d6061407d804510de033c83c470d807a3cc488591330fd2027c1f692c1125224ac924894b0e1a263c89a8439224603b481e91092276087c0a584630ad6174c0be84cf0e5e09924c7c3ed22664b0449888cf0cba01b41e687e9131e0e5418482ab272a06ec33d822704ba43542229107043e44a482b846f2285415e495894b099e174c2b5502d86f205fa4c7c3ed131e4b0449888cf1252492403690e326fe444421c940b221a40b4947804502a642b2816c46308de44840a5498fa7f2441a386c09f07da44cc9608931119e24b4454865d00da0f343f48545088a013c493870d21b2143c9cb9113072a0c2415580ed26e6263c81e470d80da1fa43fb870d072a0c2418582ab21c6143c9b990b9052e451a799c0ed20713cc6899913100f64e148834879a2561ff4887470d8ffa447228ac46f251d0346429891b13361c3201ec09f07da44cc01e8443085e10ec068906520de41ac83493f70cba145482e850f07aa24b492083ed0aba32c42668693195d157e27d855a8a2b4fe4493902d0066012c238905709f624741da40d1813e00f421d842f08860fb489980d12206441403681e921a2143c1e880ed2066440488291330abe14060a990aa83d34fe4076903281a3027c01e84430cea0fb40459133216a44f49b480ed207601249c293f9003e435c899806b258224a4076903b226e3ccc7988931119e492432e839b030a054c859804501f60ed443c84f70a02029406880cf037606dc83c82ad03d21454468893aa6d344cc076936902a6410a9b4d133013e0fb4960913d26ee4da2a0bc74725454ffe854804509f60ed4231846f0296087c86d5377a7f2249c02580ed0abe40ba9b4d2c1125a4904871850f0ab64cb627d90b8a63f40c498f90a8a27b027c21d9128a25f087c0a5512d844e097a2afc92d248224a4924804509f6157c26183b4a24f18d433088070d2d44963a384b0a22b116424550b5813e00f42f7c42f226100f601e90728a4f0dec19a403d8a4e00f404f83ed226643542229131073601b48858185282e4b04494893101da492446785ef224640f49fc90d9221244ec10f814b08c6054c85a804501f60edc437862d01a244f40dd82ab055a444c1ca8817061144262378629076e01144c7c153216917be88592c1252e262c49888cf1256267ca0b9433220e4fe44c7911d072a17bc31186810e5e099410f91428bdf449410f826504ba1cbc3a182270d02449c2f79368a20f03b482150d5887244e24c7c06b131e4dfc869498f8c46075c343898d13164924a18932100ee4e148214527807a027c1f68545088a013c293906520e241aca0b93f7124e417428783d51262233c9bf9067072a41ac28783d5125a49044c79132a1634cfc28693768a4f027c01e8545088a0fb48998527220e440c036864f07a64a5c4c59433221203b4819821f0912052a293c09f007a1514222804f07da44cca0b91150a4e44ac960892d24820e5404b807721b2143c4c7c55d0ba6130c9ff817e8a4f013c04f8097003e01dc1f6913301da) (ReplayFast.packedGroup 6 0x230298bc65d262d434631890d0aa73188c1db5257a4ae2102a9bd243108154d617e81468447014c1115533884e12caa98c05702c554be02d8162844718fc11181a8a69f19849a75389901e4e22a54c04d02c54bee3a686330df144263a686332211058e10e94a882c305840b192faaa371904a8d552d80ce246c94b9112a1c31d44870552b8cc610de31b8436aa53033425755278b7e05a2a92c66d07d5548e30f81d90d0954868fa8388a0bf021c82f551f8c661a62a88c7c50a7110d631e804f086a5442a8ec3a3095951262df9448aa3710c41e15259a4b21bdaa8cc06707a9545e35492b8aa2b19343f88686aa270784779551189060f1aa87c0672a1b076c04a550b83aa0252a84c6070df94ace28692b2886f10dc40c869aaa0f4a7c1db54dd8b725372a82c52905a94ea69d481b6aa070e8c25b550186be0e2236bc6d70dc6186aa7fc59f11aa2102a7ec5cb0f9a04fc29e54fb86ae16c4a65924b0f0e53caa0cc4d907b2039ca0c48f991f22442357c8330d5e165aa7cc137027a00c2a7bc5710a7d53d61d083a5091553ce37086d50c3553c63c587930c3553be2db943521061762a76c6090bfa1e6aa1ac367286953ae22c94e3091553a62ee80f5113f227c4bf54e7812603e2a72c68b07be1112a71c64122420f24a70c0c702b9537e2c8858d0a7953760b4820ba4b61762103c20b061e081aa6dd1ef23e60db4a5781690e02033425b53cd8b8e4f3425b54d98f42048497b54d789aa4de2a6ac4590925534e8c9901507ea46baa68c407080a409aa67d19b200e104c8d25475905251d2a66d12b095d532e1ab884ca91b16c4a4654978676525aa64c5c707ca12daa63c7c50b922192a62c7c524a925be04083ea89ef1674a27896e88f713dc23d54c38e36530aa3ad4751081388e7118dfb05ce377a711c2ed05be388aa2dc2ed28b5530e1bf8866a9830e3c42d54bf8cde071aa5ec59f12d152ee0f689c6a97313bc08554b78696492aa5ac07f038952ce9c784b0a9634ebc93e82d2a95f0db42df885c85170cfc0ca82ef051552b623080b0a95702cc10154a98c7e06a2307c63b0c1e1be2998c6092661529e2d28840a94b44ac2b654a38ec24fa2a50c5cd2135069e31f81a6a93f1f1c43248ef916a23ba142c31d050952760f689c913a223a44718881046208140e98738a937166c2aa85d4a933043428454358b6e50d2a4bc1ed0411525636685a5108552361ab924a91c316944b74315867652344878387062e0c54104828711e62382a46c8df11e25232a49c71b25e152460868506a91f0f9c258451d89d2152c28e548d84120c74143548b8f1e2132a44c70110b9521e0de92dca90b21dc4a654838df6477236cc6e50db2186aa30c5bb28c152061b0885aa8ff0d043bd883e9383251c4e0546986aa51a2a3ec2eb070d51ee383885ca8f309b415154778c7a0f22a3ac90913a551ce46a883ea8e31e8409082d6a8df16fca1b546da4162102a35c3550b522132458d42f08e905ae1b285bd02521eb40b582b911f222c2a34c5a928a1519e33581c6a8cb4d6c4945463a3de21724e1c883138551863d4885aa8bf19ec39f545da3f620eaa2dc775100151661f1861aa8af06c415b54558e0e4892a29c4c513b15146374924aa89f274c4a385d4a89b1eac15c5225a44a2172a25c54f0bb951261b6885b288f47c40b45445a4f61e6aa21c5a30ee220faa20c57b08f150fe911883ea87b254c282519f875615248cf543b8f6e216aa1bc367286b1eac42d543184d2240a4afc95f13c150be48589d2a84f190c0d351d78ee2475aa11c9d1128a11e20d2c0570349502e09087a105a9501e31c81a6a46302ec06a81692462500e44e88b2a7ff0ddc15d8252a56701941ff865d012a4acc1ea523589f6011491a83b8a7fb18e402681a8885f10bca0148fda22e09f447e53f7808e445c91c9322a7db19740db53bb8f361e5413693baa7d3040c13b53cf89d214129d8c23511da23629ccc5c510c94e5e3a28698a6ff140ca11424f80fe093a307c60f0f354dde02981a8a6db0e542f4817e9e6718c47995369802a06aa99ec75d04ed4cae02a83c4a63f107c1e452ef8c8a016c1e552c983f60cd2358c6b103f54aa61bd8864a27b0404149811e853b015c14e90b4a27748b41db51378c8a016c1e45135892e44ae292851f0b2d3b761168edca24b192c9e751238bd215a2219c637086626da890c059263526de02a89b68953129c254511b852606aa88bc27d222d446631883b6a22f18bc0cd511387ea0f4a888c75108661a62887c45b0d6544263318698a20f09b416a48fd91fa0bd2882d42f110d440e02a91018c6e0f220e5c0870395438640c90df887a1a7286ed2a90375436e1068334a1b30ab45ff50d788e2301286ac50b0bd215ba869c3b7245a1a12868c04504f6066a85cc06f055a4ef285bc3f300e2252a85ac643035542ce02383f3033649fc97250af84da0ddc16a50ad8c7206a281cc045207142ae492887b033542a627d83b8a0f3013449342f991fa0be2837d2ef07a941ae318929324720ee2834c43f013d4196220905d8ea21a6282bc6450351410610d81a890eb21e42878875125940fe1ca825ca07b171c9bc503b8b8e14e281cc4fb123a0ee281bc0751e6140ce03a8098a06307f4132502f80ea4e12799c04727d2066a798c04d012d)))) (q (q (ReplayFast.packedGroup 6 0x1ca401893b3291d3a1e2628e86ace307e4b0854e7897e539ab37d5fb0a7535ee6bd8d36acdb485484a566b8f424952b34c7192c8d599e2e694d6accb1b9c4275663819a535ab30c5cd0e325552b2fcd3701aa335ab2ec3d90961046625f83ab08ed0456258938f04a5000e08c80030229596eac89659a3e2059aa05d5912816059ab29c5cf0e3a594ab2bd1372cab16142c88492aca7039ca6b56518322583a48bc361122d58563959614ac9f20cc0fa8334ac9b0d340d087910541592e2e394d69ba716fc6e9491793922754ac3891699c71f1cb1249b99a2e26e4671562f8d8a07b41024dd1ac5e3742b02c0c92c0959260d087910549591e2e68866a42f485c459564581665812b16c0e32c59515e47a88e903620b94a2b4d7b99ae58f46bd5583a9ae1164071958284570c7411582b6ac870da40b45641a3f221029d9c0e5276558fe137920cac3f0384b0f50f9a2b243e4156917aa9c30474a70563d81aa0da4ae25457a8ae0c7411755a5a59e00543f24213869a084cad246e5869a1b940d08224ac771e541515639823604740185637a3ea0e2ab1ac90f071958ceae08c96ac6347d40b44e9185e2302a73fce912ad639faaedd5db071558be06a8d16ac5b0374018562b8aca567ab14c66b2c4f020c0e456258b9a2192b11ccad02522fbab10c32f064a0a82b0fc0db0061540e1d29502ac3b168c420561b84e21d92b0cc2a10546015c0d44da38d8a368ab0bc72b02fe58561bf95d72c2707c4073958524ca094ab08c45f0d65583e1378030ac1b1e4440e560b869a483490f82710c3558262d191f91085581e4a0889aac0b16bc0ae560381660572b00c223054d57363eb95ccabff32f4ae595d2abfb366c12e55fb8b2212b2211d21f08460cd2856c053215957de1ae95f6abf301fc94555f786b636e2afac271066957ce1d083a3088957c62d28b6a9ba703540b44d199ba6035468c55efab620a9aaf6c335243e07d430d551d874a5472af5d215258d57a604b8448abcf262c94b9366abcb01541e555e3804e0522903d207033557863af861aabbf01e40e255dd815a07eaaedc90f23f232e4a218ca2abb31c04aebc5d1070221a2aeac5a31945574e6cd8262aba332dcae7d4a7192d1c9e393861aab9b1f4430d55cbaada05faad4c6cd2b5157260fa910eab8f0d6c46a55c58b7a05a2ae1c4d127bd570619e88e1138e275418b95bf91060e2aadec379066941060299040ab7704a4adcc5bd02cd47ee36184c523f6529aadbc5910915529e36194a6ab6b0ef432355b38c3656ac0df82d2ab630cbc11255af8eda4d6aad6c22503e2098aad5c7c10f96186aad4c0bb0411569e10288d70326099c15055a582a60a7aad1c7110e2a186a452c26d114956862e384b2ab3f0f6429f523186d248c2a2ac36b28a955461f79328a10b20ac842554787e655420f4c41503d14cd632e9334a24b0fe489255238ca2548aa7fc33d29fd542e032950aaa1f0ffca8741cb8ce2072a859c631216526561fc8994925710144955429881250a24a5c3f31295538e32094e2a8f70daca3d513f88b244fa909c5b524254fae32593eaaa8b1884aa353d38c5e5512889c0672225125620a8494a22318dc88853a780fa4e9a76ec0651db941ae023906aa153011485444eb8ab24f4a0a8c39f09d5029e0a880a683df061c0f7486d830e21b2448c187112121ce0c3887288af0e7422b48db873a236a482c39d120956462df9590a8770d9ca1d558d8b865632abcc5c32af155be1a8956eaad31734ab455678b4e559aaa5c07b2a9544660239118a7db01cc9f6547f8b4651faacec40b26954dfe022937eab3701dc96d54958686525298fc059263d26160388984ab0b173cac2554d85225532aa4c6412a91415e02d9056a99716c4a65541d8876507293ec08724f94b8602d92e0ab3320b41ab88510dda1b6c2cb84ed0c35565e1b691f323de16fcac881670f42048429e55958b3a13042ed4285850a080aac9c9d511060a6aac8c36d10b550ee2dd943aab1f1f043e586d6a5531714954558d88b2134c259558b8b4e13842f5558986760e12a71c3c30b5e538aac3c5bf23e647bc0b382b110b556161be80e702ed560e25685972b0319b429783eaaaff16dc2ec513fa27e1232abec71b24dd3b9e7738596aaf704fca1055798b4e134c2f55099a132059aabbc2e50719500e0b4940301ed55d62ec9573a106216a909c547242555c62e8838110c955be3c7884aaadb1c64937556b867a510aab4c7250f862182ab3c45909a61242ab2c4db0bd5558e1ba8c70aaab5554259556180b251daaafc6f3109d557638f861aaab7174c0bf5559910a05a2aabc4d527bd555696780810959554e1bf871b10c54d8e3e19362a8030e04a0055518076188c32780951de622244439249252e0ee42a595188e131a8c384554f80721894779554d82064cf20f4c62326961fdc0f4554b88524e0a799c8bb1e65552602c83caa7d7187c9f545418c6e1502a14c1d728514a2603b9288a66b21e499a90b8a64b18ec99255478c9a1fac34355458502066a892c073224934be1168d2eaa87140c6a2c2811a89550626886feaa7f0ab40dc53118c624c42855c631008e42aaa9ec075095d4c5e0399316a623011c98850aba6fe0a04855553b808e18c494952c3804a4b0a988c3b724724a4a868d0d12622) (q (ReplayFast.packedGroup 6 0x59e6362883c9a370da41b58d1a9fcf0dd4b344fdf89b259e27eacfdf1faa07747f357078c82122a89dc47322755c169609172ae07174490a457f88f215fc28456ff8f5a5bd627490998b7a4262b76c71f2dd95bce9c784b6abd705c409d81352bd5071e0e396ff2dea095cb795701a95a1ca401881c104a55bf6a788031038604ec7fb56f5838e0d34b7a85b12df95bfe0e396f50b6205fc1a6837d2dfb514413156fb905a55c493785d10cce59b2748ce9118f15b6eb6d8c3cadf3199c2a156a1924e5a8404b42b985720484ac256f3869a557c41696f2ad8f5b1c63356f789ca12b2b7ac25b038e20b41a6955f07225bce2d894cb291a1b7410f915505220572b78c66b0e595bbe2e6886710ca1c7cae656ed8e4a53c2b75c34d0f261bbc42556e98cca1a5ab2dc5bf06da09b41698ff70f420484b2d5533aa6612dab71c0bf01615b4e38094aeada31ea4a2456b787b612c20e3c1c72d6d5b0e27687bf0f12586ab60c6d92c22186aaaec4591f7d3616aae90e899af361466b41c78722071ab5fc66510455ac63958252ad1f3fe48bd917f0882027a0e3c1c72d6d5a360738252838f09540e3568787e64022b37c4ab0a7d3fde13682d09f9b3fdc7e682b51fbd4f2e0d88c66a3d358b438650a38b06161c25b4dd1869a37427e1c459096d3f06b6a8cb69b0f099c46b4d859b0a361c3d594489f7f0f6468cc5c7095933b6b478fea8427171cb3741c7838e4f2c1ca8c78838f5adc12d8213031a071c1368ced2da23f0c16a866f0392009403f80791a3136e67de8fbf03ba3f0268cc26d069a34646dc86971ba3068431a82a09b7309b41a6964f21453466136834d2c9e428c6c18db9066a374468c820d0cf6409c8bf81db2281428e13696be9f875adc10981c719da09b41a680830492072430596c32d7a360c19a820d2d0e4b1a718cf5d1f4e077479b4d839eba3e9c0f08ed69af70cd42ca80b09a6f19bc03f81c899db09b40d7825b069a34dc6c181792cbe335c1b496d51b0e20bc8d98d7b116623b411781eb0669071e109905f2d6e096c0e39467297e577c0e294b50cca020c7e190a310c638c49e68cec9c6336e47188dd101aa346c9e687071a1a1edc8f450a390c65b4a7e1d6c1042536e67e190a303c24232109cc3d069a36e413696d12d6e302cb71825b05a25a3416987a12dd220bc3e8833504260834b1087950c6a5b34b58967bacf6411ab74ccbd2dd23744a248d16add30dacb73d5db17dd5b8e13682d305a21f043e687cb04da59341a6964f2586051451d802f2b5536e66dc8c0b2dc6319ab72d08d2dc23fe2b71cc3d2d8e06c48a756e180ea588c04b56df8d2e4a8c3308862adbb19843ef5623802e03a26dcd6d1181636e4a63814718ce588c0d88c3cac47588c8744db9ad6e096cb688db9187a0d8cb6d4db99c6236e2b6dccb717de576c65e56d989e6165ab6bc701294155762df836d21da059c15788b513c256426eac5cd2ad255744334ced9b72372c6ea8ced2cb316f41b6943b02525962718ce2f19ee38c4b6ac3692bb55b4e69b8d831a96335c6c383632bb55b460bc96b6ad9f45fcb66d6c503ae075481356cb86d65182b64c28d06695b1e1748cb8ad1b0d3403b968d012d5b168a78feb03b6442ab61c34d27ae5a360cf968cad830714a5a80830e195afeb2695aaad7b0d340cf811d053d5aee13687c705a55ae63808866ad6f4f2c63c56b58f42217ab59c08325d15ac684683352d5f01f493956a7a8ce52fc431568b80320522affc0792515576e3838dd323e252ba9e5c383279632eaae8c7c72ae14f2eaff8361067a5a2c16e838927965a9caed82fd147657440bf55bfab7e2752b45d6a72bb65abcb458a3f147659f2b57c33d2bfe0d849e5838b2d4e0d347ae817f241e0df490f95d1921e47e448691ef03e20d3451f8c672ba250ecb0280c901ce561422c8cad023a02c4a7c56ad89f245baaedc33d2bb657fab55c0931dad5aa62dd947aad4f4f2c13156a5a5fe249ab51c37d24194f2e12b93cb19755a763e695f7827e0b529e5c33d27965a741b0838b121a243c8f991f92d460bf461e8dd304da0d3451d8ca30b4620fc3b382a10546067c08d8a3f17de58b41bc85cf2bed5a8e19e969d2bb70d84aed56a180ea1c32b4ed3cb2d3a32f4b4fc71925e15a76748838d121e47e465c956b19455a4e1bd9668abef05dc09d815300624b1ca5653cb867a57dcb458385121a47cc8f795ff2d260c249e58c0aad23519cb485405930250129e5cc3d18ce374c0d8943b17de32b4b4b809f1912024c7f593cb28ce494c0e294b52d37020c9e65699819216bc9ef5693abfe57dc19e968b070a24348f79692ad2f172c349856509b20f642268445009e025c03b80e3262a14eab49cc3d18ce302ca1d81b1195a5a4cb4b809f1912024c7fc56978aca453cb4ad4bf24a60714041853ead27302c61e8c67036232e43d5914f297e461ab48d253296a12c2b47cfdd03a6409ab3ec26d2c9a483c418967cad1b012c14f568b98ce0b94605568981263222b43c26f02020a7ab42c33d107d3a467488cb8ad071e3ca65568191c622ca109c213066959fe374956eacc71c04b31422b84562162b3ec26d241e0ddc41995b2acf703ac7fc56798d261132b3bc7c725e62132749c0b3017605742d78e92aceb1ad4104567388b2124cae19136a91f) (ReplayFast.packedGroup 6 0x453c846911d01d603b40e9968eac1b5cb482355878b7e0db40b3552786da561aa8fc04927a952ce1b695269b0f054c6c3542f84b208ca853c4d90d160f6c2244e7f9972328c2ab8c889a9711dca1788e0973b2e742e39214938f5bcc12941718e3a535a06dccbb0466352c1bb826d038e429ca59817104ca0d3c06d882f0ba21c6c19a95d704720b0c0bb40db9476071ca59951f1a9605c48538c2505ba08cc63c838d2b8224348f78cbd06c2036a0b8c34f2966352c853951f038e08cc13683772e6e28ec7488f5d047a0cd47fb81eb03ee05c409a8c25138e31e47e0838d0062243ca7091f91cfd547e1a78d4b214e28ec51f823304da0bf4b9b8377038e4d34b93961903460a8c08d81531af552ce0bc90a6a953075c7f550a782fe08cc6a582fb04b2366c136823306ee346cb854e8f8d9a3a3a6a5cd4b197538a62e880e72b0a1164395908109663f0c26893ae9a97352c0bf81c71c520992717c1f701821172714c2332ca65c2cb198c789c43032c0ae4d8581665ce26a5ccbb02f20e5411982591b0a0e5411982591a9632dc0e3970b0d8a302cb638ff92302027c2ff94a909a2538488e809727ae01d403d914f0962074c07d917e9a9705e465d823304b20e546a58d8598ce08cc6cd81c7184a32dc362834318162fbc65e96891b0a53842688e21230245ec0b180ef223a42340e8823f229d38861b2958703b6078446e89a7040e03c439f4d858bfe325c8c081e123f5352e1ca823304b25c2c1b88345038e36146a58e2f0d8a38a404f8e21205219f481386332e46547a714cd4b1c523fe481485ff29c213440b18fdd039e3fac120823f296538a658c8b171b3638a4a7084d1012e007c010807500f6523c37f84b10b8e08ec39195f50c361f9c348960c9c5317fcb9d8e289b0b2fbc605823304b232dc6cd970b197a1b141b283951b0a027c6448ff9099619f4ac392669b0b1b141b28343046609641ca81c72e7a53842688d851ff2561c4e490a69b0b249c04b93d700ea01ec6c286ff0252171c656573d8bfe325c814973b8176052c82957338c7218d415256fb8cfa132c39f40db947e325cb7d813f01b558be35a87012c5d03866058c9709a25a2206dc37d0b9605dc07080db29c25ccc018811b29715ce6086815c9af700c4b0f81f71af55cde09d9486ae6b18ec37b573384de0cc40c8846329c23f04b0f41a3823a068c1525203a4062172b98c1f72959346e1a18bef197a32dc6518d170d8a346ab97c5c910d15cb6b638c0aa88f52bc1b685bf288d5cae14f8cf703515ca631f86f6ae4f09b43c887892b654d36419934cae4b1c8c394861aae47181c37b5715827604d401842b386ce16fcac882b302cd57d641895f4ae0f014402982a499af335c6a546b186a2522a056c0ad0d615bee65c946119595bb633a873eadb716c4a4696fb0d5249baa70c5af069e5382ac1d5d70ba220bcac156d7a6aa5a769c2815c8467071c119817904b908ce119839502fd1a7e3ac869f0f2959e63d4946109d257564af8518ab7b13bc2cb54ab84da5c22a4fc38f292b0cec1c554598b8e3f0aa05c4d124f9429eaea8840a14b12cc258845f28b12dbe1bc969c96d72dac5b780309f8348542d78b6e9b0f33dc9bb829e9a372724b0e4d178b7e0db48f991ef2815341e1bd949e99ef0a7c32182a2937f1e842a14233838e08cc12e49b9810a0522475c26d2b79210e18f8dd284670d3c119882d0b62532c4218375243e20b49d196ec908705e45f78c3d10863f0465e4843869e05e461e8233291a071cb328bef02f2309468d86b501aa07b465e8c971ba602ec45788b311be227447682072e2a03ca119ccbb187a5c2ca4a94ab046605e45f78cb701aa17346c34233997605e4a4a94ab06ea5c2c3b381c7068630f40f696791a2e5b5c36289b9108623ac11a823306c606bc67b91b31fee26fc85290a70c76489a421d1f91086168c68349b9adae345c3b3883d13a2238c44089b901da1ceab3cc1ed06ea0354b5c89c906861d9cb3c8cb6ab4f1164b8354aba92a05e461e8d1b2db552567f39494863f22d418f549582f22fbca5586b52e1652540bc95a6ae130a8431f9618ab4f05341a78cbb187a32f4414834303da346c6e988af11be569aa55d70b292a05e4a5556098686510aa75c0bb0d9a081aa55c34f197630f465e8bef10520d0c0f68d1b1ba6053445788df11ae56a41338c97054216bc0c994ab2aad52567f394950d6a30f40bc970b1a361d9c65d8cbd17de0d0c6e988af2c12328aa4acfe7292a30f40bc8d1b038e309465e8bef29d607b46e980d506de22ccb2d88ed2e1152560e38c3d0ece5c8c3b39494ae4716bc65d8c25192e4b9e0f692e6a9d732f465c8c6717de1eac06a9448a92b071c65d8a3f147630940f692e7192e0d3ca4a84d50ea61a4ca755711835e0b4ab17d7111081361e1b4814d06ea0d14414834303da5ae484d88dd0e0258bc11a819311d6361c150572186c20e2ab8fc07d028508ae1b191ef11ea08ac481571d83da080ab8dc7c705a941fe22c907eae331c0497855f784da57dab8bc36b0e0e08d2b8accbd18160dac0e8822eae2719e439f57118ae62172a4ac7910f12568a973c343292a4b9cad4570f8b9e535ab86c66d0fbd5c2e0e38c24ad730da48f988e902d208d42d996b8addb5bb4a505709835e08ba438c8710129))) (q (ReplayFast.packedGroup 6 0x4854af085969b674b0c01580e899e333c406a8db29b7336e40f08e4ea0e3419c84581df1b713f060c8802d0046051416d4e938b9a127484d4e8f8dde1e344254e3d820e1d8413b4e0385c646126e9c63b0f39368e19e82df28fe482c4e5428986a65812070ccbd19ae368c0bf828906a6036c070882d0b62532ca46863b0dba374c0f8837d066a487c3ae837d0b9e56140739215020e186cb92965b04ed038665b8da301c231e465d836106720e2c48791f92b9d03866e98da30512118c7018c7919760d8419c838b121a243c8f791f90b9e039c22c80e12d3258bc2594e038512374c06d85af06a65814231837d03e2173cac280e708b241c40808ed7066a487cbb18fc10b2e1d8c37882772e4a0b141294dd384c6368e144825502f232dc61e836b1d1d346e9e58c3c939f0354a0149a986d6374a144c28919ad23ce3b88e0285130a241328c252742036c1a488f3284e302c0ca89a891e74e841a480db1816065472688f29353393488e428984ca036c1a48c0b0512509c4d489cf032a30924e7c395163244724d4c289291a1ad4a6587870f1a036c1a494270b6220b4605836f05fe32dc0bc825f27b20cbc1398c2501b6065488e8bef135202cc05d815d192e047c8e2804b281a03847ee49a9840e410c46e88df23e65a244d494b3037a4e147ee81e101de1cfa144cc0b051230941ca81950692036c58c88f39c7a4474bb580b3034a3a4c0ae85af1b450a266128cbb1816065419f834905fe05e41b78cb70d8a328c68d947f0ef6099c4e789d111e6238c14494eb040e0434b228c96aed746040d3911ca84f509c0d3884aaed34d540258021023d4f6690f934d066a08f4ad993d925ba009401797678f9a0512bb2c0e702fd5d8e1a980c92c0a173c22c8597092604148e25761819a0452bafc13f2b095d7610f8260a8a70cf4a29575b827a0f940445437867a2102099d1ef026615f4a1b575989da165ababc7bf09da14e2baac7bf0f921b62953c66d254d5d4e3d491deae2307b419f88d6adcf16944b441158b8e0454ad0568b819a5a2a747ccbd2dce30f26d4c8af1166235c47682672e2208ba6d1cda90d86368a6d4ce8f1b51557e1aa955e91f309a41ad8e4711f20adaba8c3550f0e2132ba7c35506695d36320879aae9718fc37a57498052008c07457478ad614b4b9c4e9d8eea3a72a18c363286121a62e6861b2b9a1c9443457458ec613bc13b574384ea0b4a9f8c58327e1480e1b09202ae8311442cb573f89ca12bab9ec3392e1108aeaaa9556826709a4115412f82660024097573b8682529ab9cc4a50e195cb62fe872cae1719449de422b90561eac115507fa0fe2432b84c3612dfb0bb41c456f38dce2122b63c90d23de5182b44d1f323de52cca5780cd2d115a3e9b196418b5a5902a05c45904823f0ca0584b2ad1704843d0870124415a263808252acb706fc12956418dda58d63c6884881a316b4427884d0db61bb406856198cc6186ab06c5ad0dce555aaddc75929da1f7aa17c29b23ee243c2b9964099c70dec6714b9d8ec22e72126c35b2b1102b612680aca4b318ec92c533980a6467e31c81aa846f08dc9ec507fa3e652ca838c04b2d413f363b9867b230a45fc31a96de9d2351fc6514e4f83b641c2726cc5305de32e2723c35b071138fe1b295ba9c7b411c976911c9c67077c8bf4d7b8cca207266bc0db18a52e7600c82769633319c1708c528f0b18d43cb47818032008404b472780a642d22f8c7850be21e02390c33b040908ce3908726838f5864b4580ca82d718940cd4115896e0f6427240db81b6532c3c9948d06a220b4119816b02fe0df42d881c7022a09b49a68b19173a1be25ddc33b04112e7607395850b9e55ec83f4b19973a036ca4694cb0f160d44416823302d605fc1be81c70f261e3c08a93bb0b622c6414b815d016607ac74886b5184a0cec10488df2c692e7606d948d29961e2c1a8882d046605ac0bf837d243e071cb3287930f1e04549dd81f70b622c6414b815d01960074a79805502965b6c7278e3d1c9a38fc07395852af6429c99c8e470ad638cc3d4919e963308cc06d882d29961e4c0b5817f06fa1e2c3c78115277607dc1a8826d269a071c90f85b11b0e057408e811b147e5bf208ac16b038e09940b580db29961e3c18481c7046605fc1a894cb291a20b41be921f0b62039cac285cf0e3a485408a815d0522047408d8d7b0e9e021425841158e3a04546c34a7f8d5612da08ac32f06521d3c08a416b872a08cc6cd816b04da036c0e38233285e05e42d8837106a220b46c3815d023a046c11e948d1fee249c58c8a7f2cb62eea58cc35106e209b49a68b190f261be47fb878f105a0cd40fb921f006253c40a0856b08c6523c26880e11cfe408258cc3512e122142556c2a300ae0a820b5c0db299658341378271065e099c119837101b60d44416921f285e1e3c3c98291051e16c40bc948d02ba335ca70848709125cb40b58115048203ec4eb9725004a0e8c58c8aad270a050c22496891f9905ae06693b314fe2c645d9816b1739335eb968233038e1be430386a90d2e58649458253019a453c66b911d03a645fab0cc01f002a032ab06c0db06a2071cb06970910955836119837101b60d444168335047208f49a6942f038e1e3ca4691551b0e53840b196192c1958ce3f09186ac33036c3c7972d1816) (q (ReplayFast.packedGroup 6 0x13e4919582b81c218e4348880f101a027c17cd17d05f244e2c12c66100f24a2c3e6842f0c6e18cc34893712812547c85194d485f3076c81040e18c6e18cc3478639101e201c4069825305655e44068807101e1a4431c868f0c6618dcc12982b0c3a1fa417c97fd01c10be623191a123ba60b48d0877b22fa44e41c1804705f2066ac16d13923ba45f40239117247348e41dd582b981a301436183830fd247948c09143234e09f402382f9222d60a68ec84f9234d609e95e85f0b04b201c3199823182144c689883f12251126e19283210d22125c24f849b138e094c3e6927cb0470d2c42558218b56057283fd07f0719607e16e8820b03b0cf4abf957512ea25fc8fc88832d0a1fbc1c449bd937a5a12234c5550ee2169441484e90b6a526c4b9897512a247e4282883f10760c442348938b0370cf4362946d2929606639d9817910225e2c0ac34b2cc9604eb028914b0230dfc431580fa1061772c06c7250b9a12b2c05c68d088960261b69460adfb0ce4b7e57e38b6a153c2ec5421afc612c2838cd37284136e66dc9070b00f0dacaba56db86ae5b6ab5dc2fd2d75584e1be9612aa8f019caa3554f83be553aa87c0392a1d3a3e1aa8e8ea7a7010c9e9573181be5cc2b38c7232ce1231603988c4ab3316c4acc4161829a0582142c33f050951d619e9474a99b171ca6654db8b7e536a9c0c3992701495e2cf9256a9630214a585805869e58e4b2882a6b0074c742248570b00331c42a98c749b6b0d9c6da54638b6e518c2ec57ff8a565faabfecc070aa6300a9d6cfff080a407a2acc55927595fee1a1883eaff316dc2dc8cdeafef16dc2dc85b51a295fd62c784aeafe719041e556e581aa5b92bf8c08325b5590e06a9642afdf163c2ca84b2afdb171c29d5645aa9258822c5c58b2c895fae04283eaafd3496c2ed57e78ce2186abf2c36d21095f8ead083eaabcb1224af257e18b3a166c6b455e7abce4faabefc5530a9a3282beed3eb264e444abd9c7912f6557beaf783c4af67068432356c18c3607d4b6057b1af625ecabedc59b180d5ece7ff97b3203d5f662fe83eaafaf5dc44f05573aae6176aa31d46312e549162ec92450a355f562db9480a8434994a1094beafa70ca419082a0a6fb4df425b57d18b6e0d8419d90e6af9f16dc1b090e6af9b1674be5c59b19255f262ee97c788fa0e32be2c0270032032abe1c44907420ef430d57c186c24212bdfc3a32f795ea603f97a8af7b163c2ca84acaf770db469f57b987b619cabdbc40d23215ed66c785591acd5ec6bd8919d07ea46dabd9c3f320155ec6200840d23155ebe2cf859b17215c8619e9720af5b18fc37e568f869e58e4b28968eaf57103462f57a9a96a133c88357a786da5372afdd5fb0a85396e26484c31cae155472d57a58c6a18e415057a386c24872bd0cc750a8e31dabcfc3612b7d5e76654854719655e6e2cf97998b3632a2af7c05b2bdd5e5e2ce859b16c95e562ce94eeaf27173c0bf579186a253c442857638b065d8aabac5b72ae95b662d6848a84e309bc19882712db15e3e1a7965105460a840c59638af1b16bc245578b86da0d9463757898ff23bca1e3c3c70036186abc3cfd513e154262fe9508af0b0d7c1c55783802e005407455ed869a57b2bc0c5470f3d5dfe18482a4aefb46b48e0840120255de631e83c2abcb18f4af24d9f88e6367a92dd25b02cd082e2dc820b02cd58c61af9630ad9f5de42a7855519415b3602690328a4f20bc1368526a1ff16d42ec4fd5ad9e5b3487f81d303be3f5287fcfd703b243fabbdcc030ab2303aaf7c34d00aa0164af757799962151c653577787d6182427957758ee24a727fbc07d00fe3fda568c33b067a2b42bb9c59f2d09583e1a7921f2c1e0cd2bb8c9470bb55dbe905838caedb1bac26a9698aed706c48a657638b0e12b2b8fcbf30aaa2faaadfc33d2b7e5a12b89c67f10092356ab5833d11a95c462aa8c06adcb0da4a6e4a6194e229844708a8a9d07167c2ce859b1d055b7e2a785471c855a3e0ae80310b0a042ab2fcc750aaa31f2b22c591096d13ae2758cb10a9a3232b1dc2a30eb2500ab02c9470bb9578e26484c31905500e67b963aa5af16d428c401f803e578a7e6c6150c161f8a25ec4bd2e253936ab485cd1c9a1b6c84b4e4d81a25a3c190886485930b240bb4d1b8c761be2678d2a30cbe4b5a58cc2692e2123ceb0280e181b60e5407083751b3623ccb538b19229e346c6054b199632302a479c39501c21734683882f06920dd490f886521361c7c392966d11e6393460548f3a80603846cd85cd1a0e0d241ba8cb710ca20bc65c8cbb19e24234b2d88f299e3500c070965f1f9a33c2479d40301c2366c2e68d0706920dd443287d10556426c392871f105e487c06684ab1b6632e4b228cbb11e64612b22c9870c6a5b948a7964503b245fab36c5b12cd9489e3199226acf70cf48fb4e9d8c861e5a707c8f31d3a383a479c77311e5434601d90d0ac8b45cc8bf964507e645bab2dc08f059936ceba48db30c3559168a7939522e5588e03a962301310b261648334ac5f03ac8265605a80605faaf0d08b2e3d573e1c0882f06ae487cb6d540381c20e042e8926f2ae220bc0bc826304ca07c41238353066a05dc06d82c89c7b10049ca42c9859238f29ecd67b21194f2e31c96de973b593c5ce81aaa117009c01080e89c9f) (ReplayFast.packedGroup 6 0x382c2a491a11b2f477428190ca8be32034403880f0c7218dc0cb86d30c3a1fa46cb880d100e203c348868f01c2065c0d986d318561fa4131849b0c6e18e430e85f1226237cc02593d5307a24041f881cf22dd37ce31c863722625ccc70482eb1d2645ba24dc1f10c6618e4aa5849d093608926efc047033917c689c91a123ba45f4023827d0be1365e8b382f908163f747fc902b008e0bac2f8c5f1257a06725a5c1db20511df6894914709f244e2369c0e10d1e40c20d9c0e10d1e3a3c132419781c218cc34881b3032e523471c419783660bcc31b86330d22201c40681971aca3a3cb208d5b1a4e377c6ac4197901a201c40786910c7218cc31b82f303662d2c175911d0fd22034403880f0c3a1a4431c868f0c6618dc17981b316961b4c175917d032e18dc40788070fd24614919916e8da70bac2e9917d230a45bc8c0911d1c92011c0ca83b9123e24844cc89b30efa17dc369846309821394c1a4b4b969637f474796411bea365c6f98ddf8d8e47925a5d56f191d06ce17980e10c6e18cc31c86910c3a203c4038fe918e22d2c0d98d431fca0b946ef41b39696201c40786910c7218cc31b80e105e631c419e861d0f4237dc17581b322de46148c0911d06c20e643b786c30d6e060ca3e9119121a246c8f789810e0a21626fbcd4705be45bc8c0911d0d861b1498841b396960bcc3308807101e1a4431c86330c6e0384638861d05d645bc8c29181223a0e643b786c30d6e060c88c891b252e26046ff914f036637dc2858e6c9bff57e49c794bf211a45cc1209367230537de0e8865d1ff210bc8b94b4b85e62034403880f0d2218e4319863701c23fa463887a10f9a1f1c6fb8b4b1ace0bac8be8e491ccd2d2e3d08807101e187434886390c6618dc17980e11fd231c43e687c71bee0cf41b08dff1aba2d2c5a782eb28fa45bc8c29181223a24343b786c30d6e47bc88c885912361c144c04dff8d22038463887a11c9537de6ff8e4b1bed3fa663882790c3a3f947f48c5f04da0d3c1504fe985ca300a7f2d16f2302447436186c5008e541a7f1ce4922f93f86136964c9cdb3f843e687c71cd93f8670f87c51c4d392e1b085bb29825c826a6d1b9275e4e3c87d82ad22b50bce403880f0c721a3c0708d4d05e631ecbe98e4b18d209b4150832727dd392e1728c0c85e70bcc403880f0c6e2034348868f22fa3984724d6ad23090bce6a68807101e18e415286910d1e18dc406917d181a32942a48caf0f9a3f84179804b22de0fc4205917326063fe26a6c68f18aa1a443478d4d191538662db97d7290135f68b7827d2251355631b8639227244a4898840b085e3f726a6c80d100e1a3c31980e1291a3f8c70c8d551aee1dec6be8d4d05be3fd26bec7cd1fde35f270ccfe5101a201c407868f0c660384a468fe31fd239043bd8e4b05c238643e68e491fdf15248ee4e4ba2fa154cabc8e4a9fd32034403880f0d1e18cc31b80e10d2218e4a468fe31fd20bac8be83f108163fbc7fac807101e46127f7cff9223a45cc140807b272242f27f4cfe91c820bac8b74fe5901a201c40786390d1e18cc31b80e1291a3f8c7f28e411aee3a04175917d22de203c319840307e2102c8c084731ff245ec8b9954b208d3f963bd982d1fc93fa63bd91a122da152417582e11c921f3470c4fe58ef635546b683ab234245b42a482df1afa1f346a64fe38d1e33027f0d11f08164e3c88681d122950bce7f684f91fe90386319868f100e608cc128cc1101a201c348863301c26094c21809305e63f6604f90209d270fc48b890bb09f26112480d15707e2454a179c691100e203c31c863301c2609404f984301263f747fc880d0d221984403880f0c7218cc31b80e1304a027c30098430126132c749982307061fa40e782f30f9a5b1493295f92d2a4e3cbf682410b150bce0e780930fce3fa4155827d2d8a499493e82f31ff63f3c2878cb285e713e42f889b512020bca749c7c7013e366c74994bf1fca44ca749ce931b363f64a5f8fe1039e3fb41f88fee9fc33f8c1f88fe0b08b0a047045843b046323ac20c5b90bb6420cac84fdba266404c0ed91749fb33f641f88fdab04b2034403880f0d2218e431b80e1304a027cc1c582da3ba451c8c291ab0a92073c1d583f11d12458cc1691beb0730be48b384f92056451c0ed9184b04b60943478ca4a2cf60e48034fe59fca073c7f8511f88160ffc8b381db223d403e8078fdd039e3fe2807d6c5200e49f41f890109fd3400c7f483f124fa403ac1fc093191560ce049901cb05313242618e58a3cb60a48f258318d22027ac15cca5196e154c6455825901e18e431980e1305660c48149833304a457ac1dc047039e60fc8b188c109f2248c1dd582b901e60cc403861d0d2218e4319863701c260ecc15583f833a073c13e9162b07b44c48ab81cf22e555ce2db9572b077118c04f983b307a1b1404990071fba3fe4815929f808e13e413e929eb07b1b1460e583b88b203242d78492b07344a40ed916eb06760ac07086370c721a4440798330d861b1460f983b04aa60e2c1dc6c3190560e604f8093200e3f747fc83f1039e404482f8feab06f44cc8cd91d1306a011c27c929fa53e0eeac1ad13323a209f48bd583381c218cc31c8691101e60ca8afd1812286073c8af5833b062027c8145831a286076c8c0582fa4fa60b63e6938ea467))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc3f88f509afb3de47b383f51d99355631186211ed935361a5884c80f301e4026809a93671304361925692c7188c1f992e4920313e43168782912b143432c87ba90db0a349f4486b8ca21a1a41cc29325d920de23e8e468efb0d842cf981c8eab15542cd957e8e970e2c18782348e4f1c1c84245f1899a03542f846d386be16e487345f386861b1492b45f18b72167caac41978d3a065c33086988abf0d442d4948a8ab70b9c7234541807618a41dc443b887e4e0a213c2950e4d10862138541202107e61f680fd0cc2203434c8421003a005400d843b009e157cc1781c92516156cad5874b0e8a07e4887907c8abf20340018421087601640278807101e016c00a86610a92444415283ed0ab60f341f587cd17fa2ffcc1a8d4d082240ac13e8fdc8ab7156c2af91b907f6471a2afc3ff082246d22add021203a0fdc8084549ad8a07540e78fdc88770fb44068549013e10ea179c2f3236a463c20191b88a9303f433083ed20b9108607e866107da1a64406933b08421d4421d4541a31e102c8dc443b8876401c8108403203910ee21d84110816466a21dd1a1080e471a213c42720420fd48d0442787e20ffc80342f385e646841f791c685e70f341fb82f288430fb407e83c885f300fc13e819c800703f44078661101a45f400182f908423fe42a0917307ee157a210c6610822108217cc80f00060be47fc843b013d0be6001880f0cc20be482380f1084344448bd42f9901e000c219917b101a45f417c90ed084245cc2878807230a1fa4077908d26e2453c24d892d24824e7c0a990bc8843203c00180fd100e10841e4918500b2016c15290bd223a0a0462542f98006203c17c917308424eba17cc80f24ca453c001880f0cc2441417c893125810be617c908d222203bc8bd43d78436415a17cc07d119e05b417c81d1223a444482b917b043603c482342f980ce4ed49a390bd0556497a001c80f22de20348be8807230a15247fc959d124a223c01d82f907ae45ec00190ed00c6025407780f1211a411c9b8914f03a244741ddc21b2159000e40783d722f645bc406917d100e46142a48ff92b3a246c94b82f901fa19843f483bb088e1a4c1d19265229e000c8c184ab01de4232001c06522de45f48c2959d124226cc451891b240a18b472487010cae17c488e818b084e09e43c187550c36000c85e953100ae0a64146961103520cacb274427a2f645f4724916f280e4ce410e9047091e460423887331d010eee9d783bb22e50f5e07e86610ea21a64407916f101a45f440391850a923fe4ace892124820be472487e9084e45cc2ad8ff92b3a246c94b83d68be3074483581b703fa44b22a4c2f9100e203c406917d1c9245bc8c280fd0cc21fa42a4855fa0ca45ea2a4c62d0abe142c21791730a1e43b4932914f0be2152449445f1885e5c122afc62d272645cc2f885f30766246c94b849b229e01e49aa855f217917ce231846f08e2460489790468be318b44b18549a4920ecc991846f08e2011c8c090470446447224dc65d257d0f5e28790ed07774994960914e85f3203c8b7880d22fa03f433083ed080641748bd42f3a3360fc48da40fdb062038631b880d01fa468440680fd204220344078691032e03f48be80e10c72201c01d83f50fd244e48ee88fd0556353207ec0e1032e0bcc31b86330c721a4430e880f100e1fa407e82f9077640ac7ee8ff9008e13e413e9827222d0eee403880f0c3a1a4431c863705e6065c070863301fa401c17cc3ff081644a48d5916f0fd200e413e819b11fa22e445f82ab240a26cc3bf85f3231e4ebc9c79153217243ca0d9d2bd033503f607e90290816469a07ec7e901fa0ffc205916f231e46ac89493af007243cc47e82ab055a05869c7915281fb1b143618fdd2056401c27c953b008e48e2070c1970c6e18e4348880f0cc2203407e80e122ce0be420583f1201e3f743e681cf2d8a4044043928a81c3203440386330c6e03840b091a1073203f417986390c3a198489c91dd23b2060c0e7804704fa1b0c35b86c522b60674a0495ff117223048ed87cd124610bc1dd91b90eda19544c0416181fa038417986370c721a4430e880f100e19840b086c5036646ac8948d7d039e454c9b8951f28124994aff9091209246a487987cd00d200fc217819d231e22e42878655252e0f5a0d9c0e105e6058436286c301fa065c31b86390d22187440788070cc2203420183f1306e06cc3e695ff307a60ec88593af2a96127c24e877d208641cc871806f228a0104156822d0cae0eec90d81ba83670fc430e842f1aaa4a7c8df4161832e18dc3198639101e19848d3915f07e201e494591bd0f9a10ba07ec0e1032e18dc407880d22fa45bc2058ff9032e2034403880f0c6645f431b916f07e2100c1cc882905e618e4348861d1fc645ec8b9911d2302461424f93af085e552c0c180470d861adc3628839106e4234876849d0f9a411c1dd80690146460c9c7891b10d6453c44a890501fe03f411680d910da0582070c49b0366038463f449b8da606cc0cb82f30c6e18e44078807101a30ac24d98310a92132c7ed916908163fc22a4c2eb05ca60e47048fe11c55126e4068807101e1a4431c868f0c6e03840cb81b30da630ac2f8983904c6126c7f1877d05d60b940e7854900964f54480915a8a93065c31b880f100e2034b998de30f9a) (q (ReplayFast.packedGroup 6 0x10fc4c68ef31b0510ee048800b0bfa00d432c87a1134a1fa421d8d55103a1a044c68ef3a49239d4759cfb71eea412478c4e7580ae446a21dc7e9079a024400585fd006a3e743d087010ce619644d28833105a0a7474e8f751e32188c0228681131a262c9249297076e26142318f2d0dea020c7d684731dde10ec6c18ef31dad279e7aa81e11d9d0eee026843f27a900d60488fa68017024441988310316279c005861b258600740d48e751f4e3a7432c839b134a20bc04e80350c3e0eea04ec7a11bed00d674e829d013a3a7c749821b1ed23d5401a86232a25027600e809c9ceb062c41888330c36024473a8fa69d3f3a4c7674e75905e26941cd865901221c246aa8bbd07771cc41dd8bc30aca2d425dece931f59027621f809c8017024431f800b1f5a1cc47d3400b8122190c384863f0c3a19644d2800b1f3e3da47d58681131a262c9249297209226149b38f111e4a3be4080807d274e3cc428595191d9d002e351809113ce190c384861d0cb20e6c4d2800b177a15946454bbd905a2ef47598e9f1f4e3edc3b694048e133e9c0e4c7eb1f6d002e321861d13ce02444d28fa70d4619641cd882f0d02262c94b899b130a4d9c00589810eae3c9c77d807d1fea1ebc73a87091b1a10fc1138ed3039242c60ec8f469feb39a4a8c843f1da5002e32c868113164a5c00593b893cf19643d08091079a0e6c4d2858f0b263e447b285390c46279c31f86431f263e5c39886a30eae1fac340898d13164d6c94b8185177a26147a08821083a3c824f3c623134a20cc418882f0316186c1dd8e931f250eee39886a313ce2f3c5d087a90f5e5012048cff5087a18e4749875101221a5c3308b690776164c2c783cd0a723eac7b48f93221a479a1ddcff5087a18e45b491111d261d4495186970cc20eec32496e907361a8c8588f6d1eca3cec7b78627030a4d843ab9464a1633e7431c87510d2e19245b58fb6a0f707549624b6baa5a56725b4c831105a1e521ddc9a51ed63e547d48fb1007618a49b0892924924c8c8548faf053a3c4a048c3bb0ea23a4c7fa843d222218e44d288331062062c346861b258600740d4821b148e2da40488b6b145220b43618a5496d73ea477584a501d63be25b4c82d105e2dfc5ec8b970d863da47c984fb09f23c4414e8faa87a711cc77340918caa1c0421e80670e0e0f4c49492490122201c35ecf751f3a4d2c7db4091887a0f342c785930a7210f42ca858f105a54cc26b937101222e445d48bb70a8e3e72048c02f003a00ac83b8fad0d7a1b0c5b48b6b16ca151c04883b71ec941de8968aa49feb444431c8675079a26942ca858f105a20bc7fa90b11d261d441dd907b096e41dc6b38d651ac23564383912d8d864c5c7a25077905e41dc073882f065a41dc25c8333105a60fc5f38c91191e320cb4486c324cd41de83b983ea23f359c6b087071a6142c631c8ff52222019c4d2875107761a740cb84e50fd23ec42e985e921623e52888ced70c720f342ca858f08823fd4b6684b6a21b13e43f6850d1d313fd632f9396877743642ca85891d260eec24949a5a67626941f691371fe943662ca8589091a088c2454e0b9c163b1c1f98ec49eef4ac476484011eed0f5e2ca85892a5e0f5c24849a5934a0fb46a750438fd220c44178f651cce410c7b74e678fd21fcc3f58f4b201e3db26a7d1371ee91b4635187310da134be1578d4e934b062c41888330746436430d86690c92163c2c48595254e42f4697840508121034311839907da4c147658ec91d823b54768849f1d7608b403581851cce3a4c76786a30e1626744d2935b119e1d5c0db8ed303ae3a7476150d99a5e1014204840d07da3d4c9828ec89ea7190c31f862307320cb4198849f1ea6017c042808700f63afc7608ecb1d9e3b4c75d8651093a3b44351822d21b23b5482e82d11c5543660c28757056a17ec46781ba9ea70c9c2c48f5300ae014c0ae4f53813a3b5a697cef71a5e3b341f693049def062c31c8fe89a5f102c20383a907da3e1c7c88d2f1c6e3d4c791905d1f4a4e3c7a182b506660cb424e849f1f42094c77b822d18613d4e82e832d06620b6c82f958526d938de29591229a5f022c1f68333065a0cc47a990d91c6e0214831852b1f4a4eac33894b1093e3e847a182531dee07541578d2ea1b33d4c19683311e4644347a182d103aa4362715c831105e19b4715510da71e541493e510580c638e2879c49f1df543b601d8514a17b20cc41883a32fcd265e4cb95af0d9d42ee286929aa15b14b4418882f0cde0b3c3f35091906220bc33787dca0d7015c89e505d906220bc4089042a0af20c4417970ca0930fcc9bf500f906220b480750438cda14a43ee50318fee49da814cf6d0fee3d927c0cf7f0fd63e0274ec831105a0a5440b8e9ca01f0a5474e4e498e86392271bc3ed275e35f2711c831105e1f743ef850b05563fba709c7a91f7137967118e131bca0b8c71b4ff59bfa3e127f7d35909353fa64198831074658627f2c05304361f927f1c40100ce4ca27f0cf691d271d3c7244e81906616542c785891ede3d841d192a6806f20243ca4035806a00dc76d4e6d88e60eda724c833105a3922733c833105a1cbc3988ecf1c930874b944e39881a4c62715c5290fcd382e200840d1ec137fe30f87310d0537f67ba83f51dad37de7ae87f31f7137ce2b285389bc7) (ReplayFast.packedGroup 6 0x2847ac81e90e5e1cc47fa8f56814326942ca85890c860a748208f070926028477040378c9e02440058545079a002422589a50b2a16240f081d70ffa3b147608e9f1d2600dc321829d20823af42498eb9014313ec2398e56806f3b1416e8545079a112c76984f910ea398c75f9265104100260058091134a013401b8643053a2da405081a90fd20eec08b862300123c1c0eb8f051d26502410d8f111e263b6c9f580412275045e4d280910016013401b829d0c862da405083bb0c9e1fa47a58fe103ae3ceca048f6b27d6262c94b88791e3e499485d8f6e80132694048800b009a00dc14e864316d242d413c83bb1232246c94b89211146045c00493b887771fa47b38f0f09f6249c791850f10ea17b491a40378016024401b8f671f460eec83c8f22877713e42a283cd0b1e164c090850f0a76328201bc00b009a26943278d55006e3db41dd889590f2249c79343bb934a24a44979249132642a478a80791eb2075c3fe8f471d2650247d593eb1f5d00de01b83bb112a259c4d2864f001621e4494924900f23aca4b3c00b134a193c43c892f1326164c1e6858f0a8a048429d87f710620cb4417833105a21f9c333896703ae3d5c9f58e931ea9259e79d84f910e9225601b804d112a249c78d81d71e392256026800b134a259c83c8f1b00e601e478092d112310eee01b8d55001626941dd889509f213f47b78f1f1e1241ac88d4895806e0eec00580911129259e4938f1e912b1fdc798858f079a15142c9853900ee3ca428688948777163c1e6800b0a8a164c29c87f70c9e02444d2850f10f224b44b383bb09f2225640d8e9887773dbc79d8757056a225201bc04d27ad002e4d2800b139a00dc01a83bb1eca3d447cc87f91abe07840eb8ecb1e8219bc749940927e63e4c7ca95e71de9357e7a887f91f3218843279425131a262c9249205252e41248898f0d1d96357c7a09265216e3c826afc073245e06e424d8f210556142c94443bb806a00dc4e689a5077610fc6af8ed71eba193ca12898b252e444c7ba4d5f877610fc4e680911b050eee01a89cd01223d746af81d71b060eec7a44d5f806a00dc4e68f5d0ff23dd42f486210c9e1d9c00589a5105a20bc19886871aca359c6af898d1316167cc03957524924a5c698836706da3acc8898d47199e015c76b9737013125f63a48ff4806f002c0488831105a25f47c88fa31f4a190c01b497d92fa188c7ba497d939a3d6c4c59205252e3e748348f591eda3bcc8898ed31ce23c9c4be8e9ca227193c8895069801641a2888d297106620c454f861b0cde4b0479d50698c8620c4416879510123ee21e9c5950b1e16242c98e9307a53d6e7ce864f134a20c44168fb70c863d6c34387e90f293d6e32189cd001620c44169069006e3d6a834c1e103ae44448348ec0a223190c418882d077600dc76a4ef383c2075c7698e9d87763d1a4e6cf9d1d3a3edc00589cd1f71378e418882f0cde0b043ef49cd9f3a204404889a5106220bc4e68de30c9e44443ee87df0a1614b41608ef31e763c1478d937f00e24cda888c66f1e923e744d28091102227346f18ef39f3a3a7403989a52772399e49492491d65378e7b38f0f26fe246c94b8de30cde4b047a14de3906220bc3ee87df0a160b0424d8f42939b204404889a5106220bc73a8293034a18742fe863f060e1f74160850b20d227347b38ecd1f3e3d0c01d849b1252492410d83b708e63ba24e6ced71e92076471149859de61a1204ecd651ab61dec6a14079809a0a4c3c0811e801702441e6800b0e5e01e44e6809d1f224444225409d939a01e4005872f0cb202444d28e9d087e3dd404e8ecd1da6188c3f58681131a262c92492972092261475e906b1d7d02760058f7501223e9c0338659134a188c994809c939b01e4005872f0cb202444d28f9d1d3a27347b38e671aaa1a044c59297130a3c7c73891231d89273674e8659012226944e68e711bc6188c896906b22623b4c04e898b252e44f204ec72f134a0274340513d8cb2448a898c6230e5e19643f585030d02262c94b8ebd224754642859122a25b26946424de38122273474e89a51f463214281906b1e1d27362c787a10b260f342a1912287a73e4c82083d280f3002c397865901220f344d28f75225a3e447a88de30c4627343408f4113164a5c4c28f21225e44c40f080791d9544c67c88de30f42208c6b1512fa0f2112a896c0351eea002c89786230e5e19644d28f5d0fe627340f0868113164a5c4c2912d1dad44be3978659134a4edc4c59297130a44bc78e8e7122263b0a897c9a50cb21cbc9db898b252e261431189cd225a444c76b512d9ce20eec78d511b9e763d2c4e6c073139944460268f650c4619644d280a11f2e1fac340898d1316492494b9049130a3c3489e8f20a21b086c2494ff5906620bc12096f09ce3013421f92908017002c0488fa71f3a3ecc7ba809d1d263eb44d28833105e39c42fe872d044e09047a4931703b241a476b4e718c46269473890411dde11cca9c891b24924a5c4c6898525ca3cb47fa910d2d663d22886c1d9124e3b5a7fac8331062007402692b91de73b5c0ec8f489ce300cc02081a90877086c777409d8f421c2474e8df6801700d400587311779002e048800b0bfa00d47ce89a508763bcc74e809d1ce2362421f8d829de7196404889a50e1235547388d890d02))) (q (ReplayFast.packedGroup 6 0x3b8c0b1c21b1b0e4bb2022c001008a3e1208bcecb084a3d4a04ec49f1de1024685e8f0480db4c8c9169030808b10a49824041a20a3c9201ac833105a5eb2005c00b1a522a4435c898080171aec3668aa1130100060488001079a20cc2ca858f105e045c005865f0e8e058a005c1171eea010423784710016000486c83cd134a16542c78067006a3e7c7758f45043641047f281d725da190c77c8f550526399c0224041822e3dd400090d9008202741db8f9f0c5226947fa8f4300da3f9435b8ee8813b010400090d9079a26942f68e59089201344d6809c8bdb045c0208ff5000243641db800b079a16542c787371e8a07647679037095d01062f681170016000486c83cd0b2a163c01a868b104201047f28edf03b240dc75c40419de23b640ec80411d7520861e685950b1e54a2345c3cd0b2a163c774805304361f9425745ed8e5e045c7ba8001079a26942ca858f0bda00d43458f9f1e8618a435bc91d006d1a2e2c78595079a000408b80351eea03b49909249131a3dd4311864f134a3bfc81b89848bdb00041ddd0d900cd0ede419882d2e950bd61b5859f2ae90a5632f81638e5a052e12384ae822f0f3400097bc813b0004036c3cd0b2a5fd2033c833105a18fc08b404580da4ee201ac24f095d002e7ba800121b20e6c4d28833106220b4417818b006a0114005862900ce18e4048846f1ab235c45528aa11ae60edc30d891b0c921a3432f86610d1635bc6b687330d6e3ec43d18980812300047c74067801600d4022800121b2269441680670c860244327809d1f16140c6bc8d690d864fd204ec515245a0272048cf871f4611bc2818d6880cf002c3148035008a000486c839b134a20cc418882d105e062c04880671f0e11bc6b88aa5154235cc1db8d6d0d6e186c48d87330c9248147d089812572199c7a18fa50f624d1a033c0910016000486c806708de1cdc6b640678c9e002c3148035008a000486c839b134a20cc418882d105e062c82080671dca1cc423980371f1235c45528aa11ae6246c92486b70c3626344c0866712c61e8c7c64091801600d40228001134a1cbc048904100cd0246397800b0c5200d4022800121b20f344d2883103163e1c2378d59154a0edc224891f009a26640d481fd26ea568c7d040678c52193c342898d2492145401b8ee4801700047c78035000243641e689a5106620c40c5814b00ce190c05087e90122058c27d8d5b154e002a0b1c833106220b47c98f910dea1a243498a9f0c3502462ca858f0b12164c32793d1132a3e4c1118ee680cf00d40a58001079a26940338675088a356c27d85031f2d019e01a814b000243641e689a521ae019c2818d5b154e111414a8090829700d400090d9134a052c0b190d700ce140c6ad8aa7052a02447cf4295906620c4416818b044618fc774861b0d161bd20b1c00121b2052c01a864f02c611c44958d690e6a140c7d78e491f55058e01a800121b2052c32789a500ce140c6b484c527e9052e418882d0c861e543f488131f4e26547d682231ddd045e10e86fc813b193c39b93b680cf3eac1118eec806b000401a8f8e8083086c0a54037808239b201acf19006a11bc2388067006d024631c90411dd5019e02b86392082058c775403788e211bc14e89a5006e02446ad83ad075e027c04e8ee11dda3ba475c87f900ce55444b1409d853a088c7aa8f9f1f565e24767409188de00dc00083cd089211c414e8057012e017c0a98ee11dda3ba43fc894a80f34e147754037853a00041e689a5105a39d4149863f1f56027403c8448806b000486c8c048017602c30d40098d2657ca000c9a50016002401a864f00020a7405087e9006e49dc9e8898b252e21e478080911e2e49949608f048123193c85d40378002190c418882d0016151414e879d052a00d43278009079a2694419858f0b26062c7848f4b006e14ec78f80710a1e21e499a8aab125a3cec30d88a90cde4dcc1588f6e806f0004321800b053a062c4d2809100123c2483c8545079a112c7628067276a221c94b911126c23dba000c0350c9e0024005854501220f344d28831105a20bc0c58d55000240a47b686871316264494b88ff10f23c7c01b84fd1e1241e42258ec5013a4d84a8c827905263dbc2858f4b22220bd42fe9312806f15144d2912f1ab500060058545006a193c0048091079a2694aa38001006e356c225804d00f2045c4d087f713164f4494b8879124e3c0208bc64f1e2a246448d9297112900de27c84fb1da601e478a4001806a002400595470c9e269400084f91eb23b4c3fe907924ee3c9c4c5929710f1000601a800b0a8a002404883cd134a356c22590790c9e15141e6858f0b2614ec6ba850f1e3a1ff4000894a801302447d38009001615141e688310b1e20bc2c980370fd21fdc3f880a11da63ed40ec909d1e8d02863218b68806f193c004800b134a00dc76281d91e7625f47498f6b1ed24fac4c5929726c221e47b792651e3d00de01b864f0122002c2a283cd0012112c418882d0142045c0f4c643052a1e7208bce930016193c00481171f562dac7674117801615140488009079a112c327811703d242c476941e9934a16542c4882d09f239940f486c50d8636848868e5683d307a476b4117801625f476b864f134a045cbee8fae822f193c0f4872f0e623fd47d940a19d863a4c0ec89e71e72) (q (ReplayFast.packedGroup 6 0xe8c1d086bd09ae111235ec62914411ade911956a8d171a2c5b986cd159d1a2e36186c5158918a600e83ed004a02643144685ac0a274a340d3c30a0d190e2e485968c7f2e443ba8b088c530e8c1d084208c3f16b442645f789f228ba2f8c3a3074e40ea28ac3a5074e14522f6c5b906ca5fa22f1c8370bb915062d394f485e7170ca8e41c983920e8c1d283a705e6109c2f085e507de3e142cb42f385e607241d18f9d07e23e12179c3a3074a0e841d382f30a2b179c2f1859683930e8c1d081c909720bcc287c3a10bc217947ba921488771034b434189804a007404c4187830e062446b442986d217c2213c5e90bc217947c79214884b1f640a143d78746009400e83a107a7025c22343bb87460e9c53d9511151d07261dd85e703910eee1d0919a8773251423a43b3876617621dbd4a714510ece2db85b50b6612e41d183a5175e12b438c84cd17410af651b8547145d0aee526854f146d0a56517855514990a4e2618a7083d320bc2e2921483930e847ba85e3242906ce0e793f6830b11043a8869c82c70af415d41178bfa181c37c40a18c5e011c0d9890080f3018c03c409d8c4a1a1203cc0392a19019eaf2954902b9016e1a186c50b3e2102022c7f911f90106354972d0de9001602383b880030004002403b8f9214e201bc50f1e5900d67ae87fd1f4d0006000805b0c8a4a12002c0050001002e2618e94800b0f5c9774001808a12e404e800120be021c0054001813a3bdc7d38f75134a000400280450e6e43b4924898d2a463d22002c117008a00147b484711dd6000425c90d901de3f9477c4005808a12e486c80a1013a3bdc02284b921b2058c000803b0116027477b80450972001422790d9105e188c947891b124a4924902888f131a00d46b981170c4600d404e8001134a00dc7a2865100ca21ac9de82ab0f5638ac8f340378c4600d404e8001134a062c85e86431f5655148f390ad008100d604e8001008a12e486c89a503c207640338f551e8a07a482e808725d23eac8f38fa90c9a1fac39a8680800b027477b8001008a12e486c89a50b2a35640338f9f03b23d1482f8671010e4ba411f9420800300140008ef71d8e4ff40fe8f610c72011425c90d9134a20cc2ca858f105e062c03390411ef63b8c314846f006e247c4cc80350e5e1ccc14a8f7c806b20cc41893751efa197c3a38b730c35001600080051d8e013404b8045097216542c7953c800b011425c90d9000a061401a80671d9d00d603d811700f200d408b8fa9008a12ac0768ef8822f011425c83ba806b011425c90d9006a02860338f68806b269432580450e6a188c08b80350d022634924932100f612e486c806700f100d61d1804509724364418818b0fd202840e487f70fe23eac7da83b7006a19b436c41c9874620cc2ca858f0b12062c7c98f970c7e1fac9538f98830b001402284b921b2058e0338f9e800b058c002400ba5d208fcbf74005830a0e8c02284b921b22694419883103163b347688ec50c3e1cdc334839908de186c3218ed30392109c75c8425286626344c59249135e14549bf83b3000a3af44cb85f707a63b0410d92ed04f20a4c3bf8ec303ae002a212c4251d99109e39b861f264249244c68681084b194476083d3810e4ba20e4c7eb0fee1fe476a8ecb20ba3b0a0c2c045134a1a8c39981631d9a3b1430f864b08de072475c892b2642246c48f924913322634367943301da3aec0c28ec1047e417a0c2cec5073206140eb89811d861da40f48ed28393011438084b921b23f94bf7416380f63cc208bc42d2609011604e80451dee3e9a022c045013b00047c24045808a3e3c048c49d1f6501167c7809d084e01143258bbd0e62187c4d2882d1dae045c92481c9012210940b181e11aca353c01d80372a721b3421d8d2681232ef430f8001134a062c21481e10d0a262c4c99205111a02447b68643217a3a0483d8f3a8123187c4d2803b006e54e40488f970c860f4a048c9a5007654e423181e11232542c71c806101223bb47f28efa8123062c321829d012110a67a58f511eb2246414e8f0683933e3c5de8427013a011476b8117134a07243b392490d7907267c78bbd084e027432580451dae045c92486a30c3e2694416842502c607846a78d6515322a74ad7854082c72ef430f89a5064e0cc47a5803702c63b8208bc64b0e621a8c30f89a5131a2674342952303c210a479c409d884e01143258bbd0e621a8c30f89a5022e26344c59249240a266c0f48429013a3b14769803726fe3ae40e48ebc88534dec82f409d83d249245de861f134a027476e8f3b1e8e00dc9bf8edf1e0a072610d8838813b2ef40f4864b0d462694879809d030a076403293bd0556072421441e9906220b40f44429a492192c35187670852417435e44298ece187c33a84290eae4d6c54e8ab3084a206a214c49f1df907269248bbd0c3e26943f481c9201e415c7b78fb5073215043b5935a822f2ef430f89a50d021fa480783a3177a269441985950b1e16240c581c908521fdc7dc92a720ba378c7a09523022e410a214ced31f6a548c6f18f4683931fa480781c8884f01143258bbd0e62187c00089a51ec23b1c214842724922634a9186811e7a1fa46f1900f1f01109e4d280371dc6086c21392ed1efe0a4c9bf8f0a8853192c398861f134a0c9c1988f4d03c24edc4c69249006e) (ReplayFast.packedGroup 6 0x29c426888d7084929c64168a70911f382c6be462b967620b44f343a78bba176c2aa85b9150d056e69484b907a628fc31487010c22182c1d3872d0942225421289e702b605e44f697e514b5056e69483a7094218ac90a83d3147e225438086290c22182c396842513ce180c37a84b907422a3c50d833d02b61a2c8ec888f234e13ec5cb85b724ad056e38083d3147e34a425c83a70942225431486110c161cb421289e7151e18ac90a8a1b067a056c0ac86030dea00741d081f1044a091419a81ab051e2a648f291fd17112a6652386c31451145627c85148c570f4c51f8d29074e128444a87010c521844305872d084a279c30186f509720e8c1d08327066600045388fad1f3a3dd47c28f370c562a3c34582250482054c7a490391e312a3e5a097c117b129c64f3817904aa17c42ed85b70b722a3a2f8c97312ea47bc8fc8a61295e1cd45ec4425912a12e42688b5116b62d7c2cf85b7210a17cc1b08ac304aa2c8a1d3ca9902f20f4c51f83b7105e34a425c8603074600bc0128615074e128439589cd112a2cec3ca8a710b72176c4b991f315ce2bc421285f095e312e430886030dea0f4c51f8af116d62f0c5d0846916e52bc65d4963d15e12dae1e98a3f08522bb45d78b6a95cf2e245c88ae695330f4c51f83b7105e34a438086030c2a0e84250872b242a273444a815514361e5454c91a11b2e21d254cca9917862ddca298bd0972310a45c84d4f874a0e842d780c909192ede4b991ef176d34a631483d714412ef61d183a50b9e039c2574bb793da52bc52d4bb38b5a1bda5c1c4cd09862dca538c6110c061bd41e98a3f150a2a1c5388a8b14ea1b0c5b5c55523ad1096212853a965b1974039906e876f2cb40bc8a1b17062dac59689a50b3217444178bb3139a2edc4ba91f914aa0cf41db4bb7857a16d451b4bb38c325b6a5d7cae30d862bc25d1c33d294d2e0e54e8b2c96d703a45234b69867a487254fcfd5154e2a7a59dc59924292cb64f685cd2ab60dd4a638b2d1b36280a596cad70b7203a441780d506d205a48f98973139a22544f385d72f3a10a45234afb905e1b4c2cc93a295bf167c19e86d295af12e456243b387661772567c36502525bd2562c5cd074600941d2802b255612b2559c4cd30512a9e1d183a1154e534c1f98aab88023ff2553c3a30742462421d91ae954325144bc487590ea2e424c8c3ed132111f623e8388953b0e04a634a998aaa28ba548d1f31c7d03a61d18025074a00ac2e68719096e55b46cd80e893cf167c2ce8b78939f17247e649cd8b5e48524d7c369139d258e2d883570746009400e83a1302a5234374817912c6057412c874f0e9a025c22488950b6628fc017801d135e18a42b89683023d26be5618b4514da48c456f49a5905e5c0a4cdc6e72919265e1aa86e9109526561aa9450932315c43144985921e56224c0c11f051125f62e6889492cf1ba4a5b48fd86c223f24b1c01d00566054065894b8dd25232492c35702b924861a282a2923309b41bd971a91471dc445148fd86725b1cb8448a3867a51ca44ac82d0b624852447c155219921d65b28ae7165a130cc09829a8f771dc43b98afa854709b417d82a28c5b09b417d85f786de0b4227fc36b28c50e5e90a85f707423dd40008327105a20bc198860b005e007430a88950a0621d478c811f05420e5c27f87dd0ad63ee4316877117b21ea45d4462d905e185430587dd1f720e8c7c2802f004a2e8c28b8f2d02f6051227fc0011e6e0e8c7c283a11eea182c01287e905fa20647d3928b111e42ca1cbc895005e00741d08f750a063c6408f85f707463e1401283970aca228a1cbc50b064e00041988895005e00741d08f750a063c6408f82a110ea13fc2fb85450c5a0e8c7c2882d0c1600941d388fd07da158448c8bb317a21db449085431f7219643dd83971252126c9458f48872f0e847ba80011e6e011c0c1882d0c22180c1cb924911764d6c88c819d0d76118c0fe86fd1f591eee32c82ab057e1eec7a489bb125e126a490c82f17aa16dc4168bd10c1618543ef82fb16760cf4bd149198ac20c9c0008331005e00741d08f750a063c6408f82a109fe1514416882f0c1618543b88bb717b224643d087df05f62d0448fc3612ae92466416832700020cc41508f3707460e9c2a18fb90e124d142218f491dae074455b48fd905a235c5ad877116a922562fb83a11eea18b400083270662225443a8afb054223f448c891d87da235a48cc50b07423dd40008f3707463e1430583a7000a246c94b849b1e92378c20e854291fb2e2c4178b970c1618545c187dd1c25235e1d18f850742009400e80991bf9228e3f480011e6e0c9c1988279054220649c88fa71dae077c859489580023cdc19383310c16009443a8afb05420bf440c8fa7154e4a2c447c1d31e9121d60008f37005e007413c8281023e3c622fbc3a11eea17dc7ce4839874a0e9c7db8596906f2724a3f482192ea47e4a3f42bd857a17623fec4c321cd0eee2d985b70b7216d41dd477f86f65aea3b5c4c30bb51b3e3d085f08bcf420c2ea451589f6433a1e9c3d30d9e1d443b543d38746009400e83a10a2a135c1e945158c52170cabc876b0bce1dfc41685148eff2d145a886110c060e941d38b5b0dea1b0c7d685968ed7170c2d585ea8ed316a439bc5c50bd507a62d581e88e6b2dfc4708ad68d9f)))) (q (q (ReplayFast.packedGroup 6 0x184430186f7005612e4012801d072a46040d48097084e2d2c8a141e9947e5ebc2d985c70bb615a44ba862923f207a23a2c6f9296d1cd6268802a8d171354015463f99da07440ef915c8bc307840ee8fdc8a831a4c411450fa106526a213ca9315625fe42f98ab687af0534415836d10850ece0a5837510ce273c149c37510c507a65618b4511c22d6a0c4c63f17a22c1c3bd8b8a805727ec015814b07460e844c7814b07465d8c1d0802b222a1ad425880cd074a12b42e693c903123efc0f481c9147e291cc0a84270a8a0a4c545859f068654dc1d942938a8a296c52a859f2f4d07a6015872f03d202cc0c481c9147e184430183a507425e3437b84cd0526052c1d183a51f7e12c415d80cd29d10a4e1d180250742532c9c28447102611220f4c3a507421234345848e831328840e48a3f099206241d183a115e100ae0e48a3f03d22d040f483a3004a00741d0829307ae46c48ca809b202e0fd401543d78c224bec0e486110c060f5c37e89630df10f5e14981e907460e848d8919523920fcc015cb451586007401580cb20950a4e0f4814b0d6a0f5c3a9829303122a9a1ebc1e90c16180c34c81c912c6007430181a9226600940f4809b07ae1d2a149cac3168a1b1c5a841e98c22180c0f486f90526052c1d1850f0c22180c37c8619239d143ebb194b683d3072451f80e90526180c1d18025003a0e844b1850f088e11242a281a9226607a41ebc259049240740e8915883d307a42db8aba85270e8c0a584b1019a0e9425685cf0b9a16cc1eb8545039228fc5c1829312c6279ca6e85d906da25d45ec91f90e69143e012801d012d0e5e0a583a3072e5ef2213c3a3004a0e849c28446872f20b441781c90a1e0e5c3148a3f084e109625c84d115862d6c2128b5e884f20b42878611084d143e26c84d5072e18a44168b5b1586184430186fd168a1b347d644258b6e17cc5a843978a1e10940668397097215142c4882d039228fc1d283a10a82124c05994e88a831844301874f0ded143e2128397105a184430183a3003a0e8437e850f1f5a1d4426c9033111e2d1456186cd16b5143e308882d084f180c37e86191f5910962c7814b2a050f4e43e8840872f052cbdf42f387f2104c7fd41c982962a7c179414b884a28fc0be814b0392109451f85ab0bc2485441c883507a6180c1d1861507420e5c7ba8f851f1e0fbc2138b22829707242128a3f0b56178490a814b09c61d1459141c9884a28fc0bd81c915d9109e2b3879483930d8441c85e1084a28fc2d583d30e0217a40e484270a1e0e5c3b38541139247bc53d94af0ac229b22a0c33d107a5a1435a846f0b4615045b245e1884a28fc2f083d28e8b052c1d18025003a0e843a28099111d20e654c8a54872f0e5c41c4a9f8bd20f4a54cc425147e0f4c2f085e5105a485253dd4af10ba16ec53d474b954a2adc3668a92884b1d2c2124a29805e007401583570b625a0c4a5811f1c411d2e0a5825b0e962b9c0a58603004a00743a38b39012e4ba41ca81a9153d00262a2862900122882212ca1b0e962bb42128701153228a23a5caed0b6e2b9c212814b0e020e8c1d284c30e3a2b8c1b5885d13be27844f188ed116a220c4d482930b9e12bc0668b6b0e962ca25b5c4c3084a2bb40a5871d15c61c042db836b10ba278445a89a902f20a4a5a0c4c309922d1259dc11f02b92ce60a583a3004a00741d087472bd12bc68cd91b507ea4072576c14b01d2296a573c74902952b4e39a948d17b12b1625c87012f812a662ce97c08fff0d9c842442582960e941d084250e865e32212c4d50295056e80387ff2021052e212814b105e056c2e889cc82b7052c56b815a884b10940ad8b83147d21d61af94948f771eec43a91e30fde45fa43ac7eb0ff2461a3ddd18523d61fcc8f0463f8f7618fa3ffc3f3204d1a2e308860317661be230cc68b17922b4c3638b7882b7052c0ad872b04bd07a65498aa509ee2ada0adc14b0c32056c0bc8ac482b718640bc815b029607a441785cd139a139421f872b0c3220bc90a81e9147e22541ba83b70a8a21943d0856b0a1646cc29680250c16498c52a8a990c0618543ca83a30bba25dc0aa887f10ea1dc43ff8801237e433c8b1902b21fa193c0ea92f895332b9c53a487597862bb42148a868c33052c0f4861902fe052c0f48a3f076e056cab883812e8d18660a58ac5029607a451f83b70742466c6a7815b0a8a18643018615134a5b6c3ca91d11532055443a850321912a66395814a951f16e42eb44a186ba0e2a212c14b02b617a456285e51349052e523860b0c221cb421283a3074a052c250842502b6151438083a5074228fc266978d0d6a29c6c0c85dc8297170c0a5491d84aa05fa315c36d28c517c6a6894ce8943184430584a10b861cb42128bbd02b61c0451f854517062edc2ee44a18c1618443968425074a0e8c0a5442582b617a421284a10be2273427245f18c22182c250872d02b61c04268862b09a228fc25c85450bba22540bc82550be118ae51f84a10972056c2a287010bba25cc4bc897f23de22044418895147e18ac25c8a8f123a16dc42e9721061a2ce44d98b28923b2f3c5bf88d78d861cea212ca3f094212e430586110e5a089c0ad87010c060e8c012882d0002235c7c28f37123a1094272862b0dea10fc21e8a8f1dae3e9c0ef8ab125d241da46bca3f0972) (q (ReplayFast.packedGroup 6 0x3d2416982d1275e3e149a388c7119a22ec44691172a1e3edc7ce89a50a5a066ca0786251f4d017e7ae80011e6e027c76b81db00720cb4417833100be0aac32d89ed1e920b440a080851f0a4d1c46388cd1176223488b950f1f6e3e74a0789a502d63e9a4f6c05f1eba000479b809f1dae076c41988310b1e0cb403f80870106070c0de8eff02ee3e1496189e71f4e100469880d5199d279e7ae80011e6e027c76b81db064e0cc431a86372f4a3edc6fe827d1a85196e196833105a6020c16a405f9eba000479b809f1dae076c2c7859300be021c0418f851e5a196c7dc85430562145c6a4465b810e3e1476b80011e6e20cc418882f0cde4b0c3ef80e10fd2553c7d3405f8012017c0118f5d106616542c785891e92196c7dc89e71f0a02147159057254e3cb47ce80fd104a19041568fa728523dd24f3c65b1f723d247ae80011e6e027c76b81db106616542c7882f079a19744f388cd27da42e41138f2d00fa3bfc1168fb30cce1cb43a484ae93cf3d2432e865b1f723d740008f37013e3b5c0ed8039106220bc446950f1f3a279c7db9117117248149f690b91e5a01f42968eff0fce08b43338fb293cf20b441788090d3d196e7a4805f1eba000479b809f1dae076c01c82af0cb6231c45d91171f6e279c0428f8513da4e524f3cf5d00023cdc04f8ed703b600e47a4805f0cb6231c45d91171f6e233444682af1e5a01e44f68f8507ca279a4f6d2091bf9279e7968f4900be000479b803903060ccc2c7832d01023bfc0bb80ef1f1e12747d98253045a2b6c6738db7024a033c43b49cf906220b44e7478580023cdc418882d04f209f47db88130f09273e31a8794939b20c441796dc934b000479b882d04f209f47db88090df52646004818d106620c41fe83f11f4e3dd433286370c3510ce0008f3707ee0ff41f88f8f1f4e3dd421984351dde06647d6498f8cce20c441789d70fce142c1ea83fd03f23e9a4bec32d06621e841699294912b000479b897d1eba076c0e788949303100c7c7497d8012000479b88331062163c2c9809f1dae077c0e88fa71e924dc40c693450cca3bfc796861b261618dc7db8f7512c643843a88f9d0d1613e42058fb90a7a144472f496381de3e3a44aced727c23d22447c0011e6e438404f8fa703be3b5a431cf751f5a000479b83330b2a0c9c2c48eef044a124c1008d9e90871c64ac1483d853647d44d44839899a439a3a5c3752e5d1cd61f193cc8d9f0cbc192829e8d171a7433080e10d3118562ff863d0919182e0ca82068c07300460782ed17f90ede603943918150e8ebd08c788743006497e42bd8eb25d0a14ac54f2ae90726178838c8313060c3188047290900be19c947c805712e4bb840258f52520200ec26d1a2d002600481c9147d0026017801d097213340048a46803b182c00e85d3005e0a5401580252f5e0edcbe78a5a804b0cf419c8b08803b00bc2a282bd052a0edc52d85b70c160d3c00e85b10d16214435a8a47099a00942ed859b145d009626685b712e625e44bf91ef1102220ca40873f071a1e8433a981e803b182c0178295076e296c1b085b7031215141d18025003a0e8452a97af067a025c22384b921cd00ae015979311290af60178603052a1d9c305802f0a8a0edc3c78a5514b65ebc2db96851392274c8f7894729021b3c15e46038c06185439a88950f391d162cf979e805f00ac0178a1a82971334be4402f805e296c3a2814b15ae295456f89ec8e8b00bc2e9802b0b62296c4d2817e805f00bc3be8a55112a1cd62e785d3005605fa017c02b143600bc3a2873512fa2f523a2c02f0e6a2f545e8814b067a2b5c57d8a868e6b0edc52d46bd8b364872017ca4d06c216dc01789fb0676525490e89150b36251c2ee84cd2f5e2e24345c3572cca28a2017ca4d06c216dc017868b105a280c35e897312fe47bc441948107160ce444a8a0b0b8e483c51b87b714251af62ee84b91296353c5c141e986c216dc2cf8b68805f0d842db81e90d1600bca31921d0e0e0ce44a58b02805f00bc00e89812f2d07a60f4868baf5e0d842db921d067a29520f4c5b72cfe1e3c90c8b830bba25cc8f991ef135251ec0f48a848c5313342ee46198a2e3ee2308c6b52919002600482948c1700ac50d44278b8a21820a5c14b24dd10960ed90d0874b0dec43341e98b9e2252015c179005607a40a586110c16180c1d183a50c2a36cc25b85cd084903a61b780e8884b291c52d89ed2daa280a1ddc2fb20d90ece2db947a8057095401543a7899a0e5e1b58726857716dc3b542a389b23efa0f4c25b005506262a286bc81d30bec883402b805616c40e489630c22180c3a2802b112a072439a85c70ad21af2015c18901d2274c4a382a3039228fcbd7802b097205e42ed85dd0a8a0eea0c4c68b031103a630886030dfa06240e480e9005605e45308ad3147e5ebc25c85b90bb625cc1d183a509b207a4a6d42a3839228fc0c497af005612e44c88179074e25d48fc84d915862d6c5aa9609169106261d283a1084e184430186f70b5e124c1cb89cd0c2a18a43ca81c9147e0d240a9842507661724151856b057606248ee4425839228fc213802b0c5226442124427829618640bc94a1084d0e9e2ed83a70b7229d2314c1c9147e00ac1cb83b70e96273451f84d1084a171c2b486288e9707240bc8619147e0edc213c1c9147e) (ReplayFast.packedGroup 6 0x16dc45d899312e217cc04e40a180be01447ce97ff0bfa127c4db8eff01d63bba02fc0511f3a01147dc80351eea017c04f8ed7014243847d381511c6e3cb20a8d1050c9a000479b8631008e20b4444888d1176264c0cd95450d0e09e47db87e90df502867c7809f1dae017c7ba80511f3a01147dc8eb71066209c416882f01423bbc6b28d6702d63564236846f08ca3eb410f95090dfa17fc8848d272ffe18ec3a18fa711c23cb47db8fb313a61d5caa288551212262c07f84f50a2605420b5c05f013e3b5c0508eef00023cdc7ba8631008e01147dc88330b2a162441684630916446410f910924923e9c4c6864d21a6551439797351f6d02860788f8e80bf3dd402f8fa7081a01b202fcf7500a23e7401a805f1dae101c03cd0e11f1d017e3318f7500a23e740008f37064e0cc403d9391261e3c6415395431f6d01460228fb90b1e0cb419885930a8a017c7ba80511e5a14f4288927d1e920b6c15a8e1f0812102c7d3842f1dad014602f8f7500a2102c036c09f1dad014600480451f72017c0288fa70cc620cc41880791eea18d47db84f91ab501460008f371eea011c01a8831105a19343f8840900da4f4493b8fb71e32263414b81011e6601446e9886280bf011402f86710cc63e9c050816b082a08620b5c04500be19c433180a1010a3d240b58219a74a3b5a050cfb91f4e1fc47a485450b1e0cb419885931e5a14f416d8511056a38b446582f71035017e2a280451f72000479b858f0b26017c7d38625014254544c5920504323cb429e930724fa3d2210cc04500be028401a8085274a3b5c0b5841d1e9105ae0008f371f723e9c3129515131a22ec01c819b04f2264c446898b240a19342a2803500ca12549de8f190556448492f881b02f20c12050c0451f72017c7d387f10c9a151401a858f0b2610542078ed71f1e01ec24e8435093e0fac7d98fad1dfe14f46ff924713163d24902822d00d606da02fc009106620c431b89f10c35011602f8045180501e650e861a808b017c9d78f2d006a0b740228fa70006378c7a4806f105e20c433687dd0a162734155905d1f3a22549ab869b1e323dd430e938080bf00d416e80451f4e000c6f18f4920ba3e7433680011e6e01e402f81d126ae3b5c7ba8185130101e6419883100f64b0c76b863708163dd202fc009006a0b740228fa7000641747ce866d106620c402f8ed7081610447ba8f8f0c6e1a5426a83c680bf00d416e80451f4e000c82e8f9d0cda000479b832706624d5c98593911eea3edc78c82a70a2a3512022d3af1e5a00d482e8f9d00023cdc0228ed727ce3d240e9865100de017c20784091f1e3dd424e8435093e3ecc7d68eff0d461cc411693a880bf4ebc7968035008a3b5c9f38f4900de000479b81d300f6189402f886b0372263415588bb20ae202c7db93d326aa3c6202fc0011e6e00d40228ed727ce3d240e982d90a164ebc796905d1f3a20b43f487f720ae3edc15588cb1e320a5c37d4045a75e3cb401a905d1f3a000479b803903be018c20a8095110e481402287e91bc6415c7a482ab2e15011601a905d1f3a4ebc79680011e6e00e420a81df00c6025444689930c4a21ac7a4808726a500d60008f371eba027c76b81db00be00d402280a11f4e18940b582191f0a38ac9d78f9d1e5a105403180792a7e22347a48993259a1a1c32582411f650866000954f1e6d05ae0008f3701423e9c01a8045013e3b5c0b582192a9e3e120b5c0a11f7205ac40e8fa71eba000479b809f1dae076c7a4907b12fa231c20688bb1eea49e417bd1211e31086601a938e82d702847d38035008a027c76b80011e6e553c7c2938f008a3d740008f371dae076c6978f48814300d40228f5d00023cdc04f8ed703b60c9c198816b1f3a08647dc82f71f6e0a8440f827d0eae37ec58288fb01420ffc7a48f751f0a18dc85e42f7801208647dc809f1dae3d740b58f9d00023cdc0ed8039106620c431a82f70c363fa43328f8525663d2217bc2191f72027c76b8f5d02d63e7401a804500023cdc0c68f49055e23ec587827b08163c648908f748433002401a8f5d00023cdc4198831064e0cc433089cd01fa201c0fc861b1f6e0a8413e8af482d700d40b58fb9101a27320b5c03500be3d740008f37013e3b5c0ed803902d6204c7db91171172481483d93431e9105ae0048f5d0f0a00d4022809f000220cc41883270662273c1508dfb1bc22c1415782b11e923cb433297ff0c363e1431b8dfc808b3d743f48045139a3ee43f789cf1f6d01163f48f5d105a20bc7d387f91bee1a7c7db403582d6196c7c2927d04323e9c02280351bee14a47ce4045813e3b5c10c8fa702d6063432d8f85217a000479b8f5d0072076c15580451f6e19047ba840d24fa142c338832d105a20bc19888c11e5a0b5403c85290f9a222c7ce8e791cee23fc92082f70e8a1572460d3af2ffe208c646421982d6063432d8f85217a19c402f8f5d00023cdc04f8ed703b600e419683310c6a18dc7db8f75222e2304491959d1f3a0864bff82d48cb700240b5818d106620c432d8fa70cca279c30d465b879a05ac7ae80011e6e027c76b81db007220c42c7832d105e0cc42c984010c4a196c79682d500f2553c44487e9117642744d2819a8cb7000479b809f1dae05ac1678df72a9d05ae1558f5d00023cdc04f8ed703b600e4196882f0662))) (q (ReplayFast.packedGroup 6 0x1401b8fa7006a000479b809f1dae07447a4937121c2258c77f4051800a00dc7d3803500023cdc02884370cca3d240e8806c80a300240218f85006e3e9c00280350c6e50547dc8659112a3c640008f37106620c42c785931f3a14e4286807900a22d34496861b115219947a481d100e63b5c02792911e5a0ad49b940799f3a00dc7d3863700863e141ff8ed7009e0f22002c0371f4e010c7c280350b1e164c0028079101e206404885391f3a05441ff83f11dae4e947ba4079800a00dc7d380431f0a00d42c7882f0b26027407080791f3a0ffc1fb8ed71f1e50749a7869d1b1e5ed427085390aa23aaa03cc0371f4e00d40218f85000a038431b858f105e164ca0a8fb900f23cb42a185171b0103867ba83ef07e23e3c8708f9c813b001401b8fa700863e1401a858f0b26027433089cd008a0b0c29d843701c1027600280371f4e010c7c280350b1e164c04e85390a8601e4070c2a91bf901e69ee8ed707f601e204ecfb901c200140218f85020202740a8cf2d1f720cb419889911e920b6c15a8d488203038400280371f4e010c7c28035268a3d246bf87ab268e231c45d856d1f3a0ffc2198ed681c300dc7d380431f0a142c0228fb90a1a02762b68f9c808b20c441786610fb9001601b8fa700863e1401a882f008a142c04880051e9242446b38e131ac5024640788191f7214347ce4005801200dc7d380911f66197c022850b00863e1401a80011e6e20cc418882d105e2a6c6b28d672616186c7db861d0c6e3dd400288c7268e0aac3db87e71f71024601b8fa700863e143808091262d011601b8fa700863e1401a8d5d008a3ecc32a80511262233c02f8f4900e606dc048c2270b2a163c417911f0ea212b202fc58f0b264d142a1853b1022378a028c49b07aa3d2403893451e5901160048d5d006e3e9c0218f85006a000479b88331062163c41685930cbe2a6c6b2930b0c363edc30e86371eea42ac78c80051252126c7a4934527c2150c0708de2800b011c92488bb000a1dec0cd403780863e140008f370c4a01447ce83fd006e3ee428687f1008a0f3a01bc03500023cdc01b81d303be3d249f38ed6806f02447d980431f0a01447ce83fd006a20bc04e8de31e92388c2fe805f0fc20aac16180371fdd017e0218f8501223ecc0288f9d07fa000479b864f0b1e164c285853b0936424c02f80391dad02761fe864f00023cdc31287e910161a1c7db898d131622ec94b93d310f24d9c78c8f2d1dfe0404161807d118a05247a4850b27ce546476b409180863e140288f9d07fa193c01a80011e6e20c42c7882f0b2602447a4866b013a427416093e710161f9c76b8fb70a16077ca8c93271341027600488311066010c7c280511f3a02447a492b907fa19d42c785931f7214e428687f11cd6206c3208e5f1eea13ec78c88951ab902461fe80011e6e18940e9807301223ee4a8a9327267d024603980011e6e074c1fe864f0c4a199c71187e910d606e44c582ab252e263a028c06d006a01444088de31e9201140218f850c9e000479b86250072100471185fd0cce3ecc8928f8f00be4354a8c405f80023cdc419882d125224bc45d899312e202740fe872f0e621bdc7d64051808a010c7c2858f0b263ee404f8ed70802014479685430a2e3572028c0431f0a027c76b840100023cdc01c8fb9008a193c31286750736060c416882f00a23d247f192e50fd21c2404882ab00be4d1c7f78fad118e233c3d487a5117617ec73d86bb12e102460218f850802000479b80390c9e1894417809102d61eb40a8951925324a4a0b5cfef0f52389a0a8c1fd0cea1c243f4840100023cdc01c864f0c4a0e6c0c1882d0f5a1e9ca8c8929125e22ec9ad899303361aec04e82791f5a1cbc92c4091905a20bc73d87ab1c49017e418882d0c761e52028c0011e6e18940218f85006a20bc15f84010c9e359c6a387b70f564cbca8c404580023cdc0ef806c808700d40008f370b2a163c2c98045008601447d381d303be3d2476b940924fa491c33893f30a7a223cad040518086225478c80451f7200d40008f37064e20b4198866326163edc153828100a23dd42818e0915f237d47f486331f5a017c7ce82a92d55017e3ab862f0fda240470389b50d1e21ec70286c51bbd01460048f1900023cdc7db828106620c9c1538833106218dc21b861b1f3a13f457c4043806a01447ce805f008654ac7d34063856a283a021c05f00c6010c7c7841328263b5a021c03500a23e7402f80011e6e18940488f19008622ec4c688bd133201147dc849d1f6605ac24281511ddd05ae32680011e6e189433a8833105a546c38486831bfe1cbca158fac82a3000479b862508c6120c7d682010da102460008f370c4a017c0288f9d0b2a162498f863d211e3eb423181511dde12441008199117a2664368809082a3017c8478063090a3e3c2098ed7014301ec9c1406380023cdc312805f00a23e740228fb9006a16542c4806301423cb40a880431e324c7c31e908f02a612420a8c8b9117648144c693072a8a3d247db818d0c8242f2021c0011e6e010c418882d03364f4c13c8fb7102e4b7a050c0511f3a017c0228fb9006a000479b97ff0a5617f49df931f1f6e3c64aa2927f27a5018e25c80451f7219340288f9d00023cdc04f8ed701423cb403185e9007220b44178095191e32446448889111a) (q (ReplayFast.packedGroup 6 0x5232530c94b140d232e503894b119623ca52dc3391071295652a8375113d29565038355130228fa523c33b0b365f3a503c82d140e0d2c1c8921e947f232c0bf4a2fa5f65232503c25d11964f9444f49e98b7248c2465c89f147e27a4a3488cb06ee27b61c1825c91970d5c4f4966528d2232c51f8383145e27b44fbc9cf04b927b630686170fbe295c4f689f7144a02ec82a49e9947e227c5178a4706fa0ddc1bf8a07071a24348f789e8949b1584acf465b87b2196a4f4ca5713d227b4ac84a499486295c4ff95db13d1291e51f838304c528fe0be8a16946f0da45344a3386c20d745794a2f8abe0012359c18d031e1aca393c4cd0e4d28ae56e8b3514d2576c5a14a2989724de426184cd16e128863d380d5242d28762a3820a943706341a383911e92487a509c19103160d3414f4a0bacde575a503ca4905ce283a501c19103164e724fdc2a7102e0a7a4f6ca490f56283a4f3c5c52b15273e2e294c2939b267438549c385be26f619e95c7107d26de2d187710a9626f24dad2432fc522260948888934b154448649a18b5a5bca4c9c5550bf526468fc94bc931f0d7c1ad8a66931b167c2ec48019002270c1c6498b8b3e56fa4c0c82f0702487a4bec9e914ae26a44ff49258b6224924b8c3891386200a45cc8b9141d258e2dc8931868626ca497c3430d8a131c92b492992522bda399c85d0e66176a494c77316e90b86170911c92472c045df8773178924065d88afd0ee62ed2114c2ff0451233658f8abd2b822c4a2fbd28326f9010e56688e116e1001602182dd1202233419e891b2a0216ac48d814d0c1a006c011802d0c2e243c8fc85c30bee158c2b385e9103228ac2798a33143a02641f584e90b7a0014ba0887a8bef16ac19e88ff0bee290a466c8cd14a124060218395142d223616f838c8087010c00d802d023d17dea539579144908a60c68023005a06441b7888d0bed010e1148a07119a181430b83930722487c3ce8042845323345288a0702f6246c50b834106be08a4480838b121a47cca598a569203062c6cd9749124508a61af83411202186c6cd838b121a0d7c0a6834110520634507826905be240c8a7822913fd24061af83410716243452b91ef23e60634ac389012b21248e846905b04f641ca48dc17b13d1240609087a105ae283c16f82b5229d17de0c681910bed23fe2e1956491f70d7c1b08a8c919b23342b3801b004602640c6818b2996205c4099786919f233c47d90c5080e42fa47dc3f507f64302467cfc71f8a0fbc7e448cda91a0d5c2d4801b005a047c0ae801b005255e410f80ca9197006c01494692cca032a462c09319d923067ae921e91772a241be8aee9173281c16f8a16913f20b41ab921e912b58c41c6488f8fb24202446d76705a51ace1bb82528b1b1b5444688670b06163492583250d652236190832b2496161c35947d584fe418236bc7d50dad222e2e383d92a8122262a596fe90fb54840b3487b9052168c483487986be58dcb21486b8a9a13242ee48698b3a130c36948638756215625f919a904f51fc921949a900f227c07b47f98c9e21923fbc5b50bf51fc627781370a791f9e3ea87cf00d91e9e2dc96428f4b0cf4a36838a8f0b16dc2cd887d28fd1d161ec97ec8e131f143c382210dad1bde2a384e90bae4f0c28446d983e202fc06f94ac8daf172443046d18b625234a6586511a351a6e26b939a8d2b17142d488650c9e219a110c7250e3e01b210ac21504420cd2343c6610ec201b2335c24504c60dd4396465ba62a4bd232cc62300ca076471c92d510d5195630382fd04da18242fe81988ca30d54ba88e8f24961b74036464f8cce492c35480788c371f1c95446198d5219a403641ef91b607ba247c48f25c244ca2fdc59b0bb115462df85508b1f0efc063848c8abb02cc35a95668aa30db48f991ef2966217406687012b190cc627485b50a350c9e198882d064e000414f879c8a2b16e492d85d68a070154af283cb0c822142004c0092f1d13f6004980489f70024af644f980125b0227ac0092f21126e0049650892b0024b47448b8012583a242c0092c71120e0048e4c88df0024b8a446d801221a2232c0092ea9034600480d0886f0024b93443580125c92119c009046510ce0049700885f002485244238012568a20ec0091ba90f5600491e887a70024b7743cf80124eca1e3c0092c590e1e004948e85ef0024b0f42d98012582a160c00908450afe004967c84ff0024ae6421980124d8a100c0092b1d06de00495168337002436c4199801256ca0c1c0092b3105ae00495aa82a30024a7c4101801253ea070c00929e5027600486d6812b0024a78409180124b1a03cc009212901b6004861a80630024018405f8ca201940ed803900be4ef404a86251112223445d899303360b8c343405f80ca076c01c92b680a317243e28860808b167c2db83d2808700040218f2f1e6a09fc7814043a55e09f41408f06806f012c0ae4035a5420e1a002cf771f0e3b341fd8f788007000479b803500863e1401b8fa7000a225478c80511eea18c40368f9d07e242a448d929700063d24039849b267e142c04880451f71000e01a80431f0a00dc7d3800500da3e7444a8f1900023cdc0288f750c620fc4854891b252e000c76b84fb268a017c9f38f2d0c32397a001c2dd00023cdc0e893611e923ee40018de280db) (ReplayFast.packedGroup 6 0x6340c785b706c20e2c48680e723de522412942af95a21334369859b17190ab60c6818f06fe5ac2021c043000a174c0bf819d913e0e540c6801b0046062c4f880970a91010e0bc805f06fa010c0c6801b00462a5c82c921f028b2a9c1578f48828716e45944043800a174c1c1817f067a00142cf805f031a006c011837d005a010c4348097154e3d2476b81d115720514557404382860cf42cf890f23f250dc02186c515aa051626697ce8087243c8fc890d23de0cf42cf8043179616dc1b097cf10ba12e438080e70b9e4de20a1d72114ad018e36291fc800b0014016cd9b00bd001652b88f302fa017c0a282d1033a0014434837d02ea05f402f86130c1a18140c5866b06ee090c0168b35167a563437a8b250d86450a016c18d0316442c00d8023005a025c0a188f91fba438c88e81d90612450440780632291067602f817502fa184c3068ab5152e0ab41b083930cd6090cac685a515450016479817d00be0514168818d0036008c0c8818b05b200148a78549124e4d5496e8a131171001602f81fd11e61834302818d0036008c0c8818b012e18fc7f586970d32205440c938900721fa400282fd07da280c8b1915b22ca09e4b51925f0c5e067487488bf0a224cca16cc05f028a05f43068605031a006c011818b039e07440e982d906fa1bac04b863f0d2e1a6440c88c30d351bae3068605004645fc7fc869726aa284c00242d982fa017c0a282d10036008c04b86130c1a18140c6818b0c7e1a5c16c800485a3017c0ba818d0036008c1968aa71e920ab4157c1d116950ab60c6818f156a2a5cb90817b167105160be826480bf1bac168805f02fa23ca02fca9505a20e0c309860d0dd60514396805f143624042cf889f055a2bcc55c81b116410ab639382af055a4bdc0bc88cb1501227e1ca88c08e4f2b641d38b1a84530dac2cf8726828b05d454a86eb00be08a444f8145142d240602f8a9502ea2cf45778b1f143606c455a489f94a205ec4c7833d072615cc2d18a7310f22b921c9c33d0716243c8fc87a52b7e1ad43b38b0302a6032450180051246529c4944229952a08a41a98980845305fc0a2c3931451017e3758a950c1a18140a2886905a20e540bc82290d2e286c460805f154d0b463758262828b05141c8902c828b1bac9ae817b031a008c0168191113e0dec16882d30fb2051244fc6eb02fa227c5198a4891f30b9450746eb952a096c3758a1690d30d4c90f46eb82ea2a544be8353130220bc90f837b144a185c30286130c1a36cc37589ff13e2063448d8b05141d1bae4178353243e0d6419e838b121a47cc1bd89810dd628ecadf87a50ece1ad458181531406240447c8ae110d2298a47cc7a714ba299c53281b12cd623e2480caeb14fa2404b1e8b12944b185c30286130c1a36cc0c68aef156a2a245828b1e92fb2a5412d817512fa2d0c5798bd714660a6c48791f90dd62dec2d295bf0f4a1d9c35a8b0302a6280c585947f172525f654a897d04b6285a4bec17514a25c8448691f3144a05ec4be4a25952a1bac5124a3b8b3e57c2375c0c90dd62c0a512ca252e4224544a385a5057628ea54acb4d07260e441ca8b51243e06347a48aa71eba073c54a4b5196a2185c30286130c1a36cc5a6839107262d541ca818d01aa230490f8f49154e073c52e4b559dfe487a5a8c179169b27b450b4b4b812e3b5a5a4c4c32f9d2d1638c9666968316e443c4afba3de47cc2df8afb02cd23061c8839311812ce6486968914b9017e00183ed0036008c7d3809700be3b5a594c4cd0be52c8e2cf944f28fd228e17888a2962753145cc4b0f8a8e4872584c34d0a4d2c1e2df818d031e0b94abb9659112a24345d280cd23e647bcb4485c707b2561ca4082450b1626fe09089be919706345338a5d1196298a582c0d50362421a581c18f03160d4c1124b018b3e1e9257ed1f323de561c57dd4712b212be61a580d095ef16b4428441b8cfa024c20d4af5833e126a165c2cb058a0cd2578c75d05a926c613994b8933326644d84aed8f8209d416a4ae78b0a0f64a0c9211138a14ea571c8c311fd2b7e3668d4a83f3207c0fc882495bb0d5c4254adb8cfe024c2ab901e95af0d0cbb7884095a711bcac24acd85da11f247cc33911f110de17e843695870d8ca2b432790620c9a198c5470661085600082148b1f16bc2c7488986ca2222012c5b700492af60f091048877101421d42f98c5e0be255dc0011c611a1e0c88686956f1d0491347f18b961fc21ddc36f0775246617e89188c6318c46ef4ab18dbe5722553c0011e6d2a96416966c88671834219419986ee066247cc2df11f12a7e1a78d86838f007c0e3443786ee10da421c4d5108510be2e3842e95375de4af744f9884613e254cc23f281511b61bd846c870f18341c34a93868656a2545c0bb29cd0afe17e82be950f038cbad43d386f60f4a542c5c90fce219253dc5c914db0d2c1ba87f894c313242668d608ff31fe484d4a5586ae486437980c905120a74ad64a43a896420cc044a3f8b3e304251bc375298d11f623e85d8945706347e04a29831e064441783750669281e416974e91971c1c0d89160913f28ac51b8adc82eb227c1c88a55140e0d54309860d031e062c51f837d02ea05cc4658a610e5a28a453682250d6a290a53ac5b728a9290e52a89ff14ae16dca2a8a4294db28fc1be8a612eba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x257c262861907320e7c1cd839d093a2f4c5ca86790b42155c20b89351282254423a85050d6a1d9c56e449d86ae20b42d5881507320e6ca65886929c652348c7919b093a109c33687590fc6184c29a461991f6057c3978463102a29641ab84650b8a5234a65863b105a16acab487870c3211b424186130b2e13cc010810507d60574ad2861692bf131445888fb102a2d745ac881506ae16ac92586b510d22c44a65863b07320e744af84750b422d1a4afc93f129247cc4418e3f071a2d3c173846d16a522c61cc839d116111961bf846491630cf42d288b092770d8451a8929873e0e6c2dd87a92baa5182491c8bf1495246e1c09669148924061368b6e91631b0c45894a6902b05ec40a48fb82f627aa40ac81513d523e61ab8464919b1ad456e48cb910621d243dc2f113e5205643d85a9102a1a6a45bc5a1145916060a6839f073a160445b816691774e1c7df489f867a540243dca53119628b41af8829029a0e7c1ce85a3119a21ec49c88af1392059cab58a4b113e22ec52c489f8c36227c5088129146923361af85bf0b7a296451a889f149655ac46a89d505ce220c508888f05362802465c17d143123162d286c328e9230606691f6917f0e641cf87710b464ab4ab548bb90520e7c1ce85811173220cb90489f902a1f1497a85850d3521ce4d2972090df04a428d8961116e38fa1b2c7ad06ca04a484c45758aea257cc044815829a15142b38561146a292c51685bd111228444378a530b462052437c5bd073e0e6c4378519247e27741ab886930122962437c7a10f524aa452c486986f6119240ac399073e0e744148771287a24ea407c34525751fe61a8878f2ced1fd60e981768fcf09b49bb82a6806b0d8441581ed067600d23ead17f204e07548ae473d8e7a46941fa91ba8e7b1034200918e8e6725ec301447f88fe4f048e2436386c606c411747278b4a0aea384c39d073e241a37ec4d3254915d62ba85730f52146237ac6db00d91bae39e89ab295d1b4e17382e318911b4662b82df18f9020604092288d67383c7068e9b0ef63ac2355c361067a1df42cf83890fea1feca1f97d48d2b17742ed85b70b72348c2aa8d0a8cd7167415d465586ea0d2c2d6860c8ca339cc73794ff1c691436288850d21d5193e8ad82b521f518fe48a8947121a47bc1b085b70b3e1ccc58040238d86008a317c5c309a64f1a039c07321b9186603686f90dea1e1ca3546178d5229fa309c63b0d5601b2002c00515f1183600287f88c0b001453645f1800a29ea2a4c005150913f60028ad289f300143ea44f5800a1862110c0050441125600287e6890b00143274483800a1942237c0050da111b6002870888cb001434a4437800a195221ac00509f910be00284f88847001427a441d800a5f0a1eac00509290f4e0028e4e879f001424243c7800a2a921d8c00509050e4e002846e85ef001423642d9800a1192068c00501a10b460028436857f001421a4233800a08ca157c005085d0ab6002842284ff001420e4219800a0f52100c00507a507fe00283ce83c700141e341d3800a0bda0cec005057d066e002827e8333001410c4191800a08020c7c005033506360028198830700140c1416b800a05aa0a8c00502a10406002810081c30014070409d800a027204ac0050129062e002898680f3001403c406d800a01b2018c005006101be037934883034d7c426417586725f3a0abc7c52bad05161b5920081df07b4b8b40b7a99e17c48e6840d2039017e2a4914f223a07447fc402d839e4572014d17f229e074c88e40238b4a1e9200dc63f19da442c0ec9140800b017c0028259005a1c740c580b714d22d0c00d845909aa008c06682432966512445a87a113c20514597943b14562c32011c18b14d21accad08b0d2cb22cba00dc05f000a096412b80b7157e008c0ba86130c0a006c01486fd01962c9436680bb20a502de016805f000a1c740c588fb00460cf412b8175071624348f980b701de2a340a28bab0b7a38fc0b48b21019a1aca0a2c00509aa116402f871d02ae090cad040b7867a1c740c588fb0716243c8fc890d031a006c0c78029019605140c0968906ee02dc466418195aa57045bd40b7829a47bc8f9871d031623ec19e88290e5e089c302818d00360604a5995872b2252bc15980d3019e0ad409186530f62240c353870b133a21ccae089e510de4d6c5b083cb016e0ec4822418b831a063c1be968c828b29bc4708a5e81df008cb90890d23de001402f871d2ca6135407781450486055c53b8e4b28761e845158a6682af16bc22c860d0c0a006c30b81911f7e000c1608157079250320a2c4592b1a1accad08a7d14ce29dc3db97d481df001426a845900465c8448691ef23e60d8402f871d04ae06340c785bf2d12059cac8855106ee090cad081452cb203bc5644145962e2c5428881e881df5c8448691ef2b220d842df91f302ce52cc0a68915128e244c469833d1052549cb2c82b3056a2e6455489030b3e176c58081ff013703bc0f140438b82158cac5402382ea2942002c05f044e05d43068605031a006c011818b000a010c5e2819d167a2ad41578bd7028a0ab41bb88bb163e2c1c5ab809b0d3223120a2c18d0036008c0a242ad90d20ab2157c04302ea017c0028bc5033a0ab4417837f10d10ab659e822715a20abc54488bb05a22f5c07382ac85a3) (ReplayFast.packedGroup 6 0x14625485428023001c51e8051149604ac00843138e261b5a008c00d00a2004452983370b620c4c2f88a588627286452c887b062616e40a595cf15064954a6587a10ece200219bc00d14690cc62d886048023001c0088b9b06622cc419b861a86632eb40038b9b066e1ee2008ca590fde0cdc198801113d50cc61988a4a87730e043ec95f686631fbc19883b905ba0b9c50887d906f6105c8838a08882f04fc4f543b98b3e20d40a583b9121e244448a91f910fe251ca1b85dd0d6a12e420b92550e321e843a9867510050ee619e85c90ab60e241ac88650fb259a458e43318b3e0bb4bb7896880a30034003805114b20cc440a83b9173628dc59943b99052167c1dc8b310bf2186a1dcca370772531459b43b9946e167c414839f073a18641dc8a6a8c331f14aeb8701070228dc2e4882f099a29c435a86c30d8a2c9c30c8ac0902b2e9c51b8b3e86630cc452947ef800e28f230cc0c905120d4c2d784592d3259cc2cb84932e7208942778059027a0242198c331066e18643dcca790f7255b45cf47b9866e29e4314897512fe47e4441805b05362b2cb0a8ae88c331f14ab88383000e05fa198c00701b62bfc1988b848bf30e7c1ce83b9829a16e4280406789de04dc08d941080a301440038399073e5234a65876700ce2ee45be8b950b361b9c2828bcd12a225d400386291771019ea65876700a2001c1cc839f2b9e019c2fc8b9b17022d9c53c859b0a0a557c4ab88cb1595019e02880070c321ee4033859b0bea2e6c1dc8b3280cf532ca46863b08da532c3b3839f07321864282895112ea573c0038b9b099a019a3dcc0510bf22e7c4cd8b668bf3532c2fc948c8c332d8c5c08b2b0773172432a4067951e29e2028c05108c60d5c2d88007291a532c35a876700ce17d41dc95cf0bf229e45cd85b912650ee623185f5000e0e641cf839d17722e545e6850509820ee44aa45f98c7611b2028c463000e0e641cf839d291a532c08086b50a0617d43b386190a0a25544a284750bf22e6c0288bb88c332e040288b948bf312e425d85f92ad22eb22fcc05116ba1594a7240518e26014219bc5b9066d17d6003851b170a16845b6451b8b3616745b1447d8b3e20a41cf839d0a020c6490e4337829a0e741cf88290b3e241c4ba898c8663168c19b400d800e28f4006812b8b3628b2008c179143100360038a3d07360e7c00687a1002100360038a3d07360e7c0068011a5ae48fc4bb90fe801b0034529812b00222962095c007147a16d4285882b000e205451e4011800e28f42da839f0736573c4f5962506f621bc508400d801a28440038a3d0b6a0e7c1cd86190a3604a415889eb02f224ec50c400d866220a40038a3d0b6a0e7c1ce82ab08fa253c4148007147a17e4008800d073e17d41ce815f025605e445585d90a0228644dd8975062224ec3dc91f90fde20fa30cc00711f628f223ec007124628f2198c829000e28f42da8399073e0e6c30c87b714962844516833714120d3c17e847d02420cc44ad89510a0e1414086876728f111f61368007147a0b541bc89eb073e0e7423e494f93d611f60a6850086270e7c1ce85d908fa25cc1898311127124ee2cf833d08f924d62cf89b512d124ce1cc839f073a3dcc7b8850088fb0e7c1ce847d06320c6c2804929a92a2b1a491c39b073e16d492248fba47e25dc2ec48c58b9a1952302c5cd0c09140e1ab85b10a06249402c9549079618f456e48a7902e213244fc04f28ed20560038399073e0e6c1ce85011ee23e6c7c1841f0ad1001e0be80068c33186418c89288c3705e453c461990560e7c1cd839d0b761ea44ae44e187ca0262003c00714310b4e1ca82d2800f205450f88a7113e179430d8007114e227c2a287e9102a138430c461b948a116400387e9102a19e400194a50c35186630c8a2c90ab116426985a71b362d14b30978324da44fc1e4461b87320e6c31791bb231e197c4b6441b8b7a21ba003c007144e05ec44f88550836266c529861b149522fe38c8b452ad225bc317461b90520e7c1ce8a2d13d628d42d1814d06be16f449c8581121a04a4b908a110c362962270c45909c2169c373960d2db2212402a931a916f1444ac848a7800e289a20dc41b113f001cabc8a26883705ec5228a4b13d60e642a28815143e132c2b18a35113e24cc20d89f2913f16f41af8007144e47cc8f78e3f02d22844066861b2b1a5b4c52c48558ac6292a320d08f2656608219bc399073e51fc3bd92ac800f0cdc00385ab11fe2912003c00714b22154320889f102a15b452994cb020220243898426913f17142d2882910aa20542b68d0702f627ac1af8a35142216f4094858090ab001c2a285630c8229645258a2d117e294ca65948d0c761b5424a92548c830cdc52246199246294a1e2c3c507860054bec449d8c82212220bcbc1170e22fc5e3400791f616fc0a68361105615141cc839f073a127449c87090b0224344a789c913b6564451685050a0e1d9c0868545002200340038619082e292c285973d0f56044c45381308c33158ca658a3514a65964a3f889f1422282416e834f28f112762318815073216842d28b47171e5234bbc85e910a90cde45b8336882f24ec52543378732105c415839d073e23ec2df814d127224fc26284750d6a243424e8a530b520d7c1c58337249512761cf839d1189105e26288b114a6)) (q (ReplayFast.packedGroup 6 0x32d40bd887317d906266cd86c9192a169c19e8c3b06ba05ec5f688790ae606243af8c23303632ba364c17b17da0d7cae08c2312e230ec011899c8d7316fc1af80230b4a0cf43d295bf07161b2435c890d23de5204a5786530eae26624b8c17b17da5704611835f0b4a0cf443c883d0f4a16cc65a86b50d8616ac657871909b649543a99647073217ac3d0867506f632c42a28c6505ce25c24cec257195d2666385899f1279263e418908890db0d4c0648289066a21b4112498786c20d7c68a47fb8ff60f224c1c0f11dad062614d890f23f2134c19e96990d6a50dc2b985a310f23412003c007031121c600388708027001c009493d800e24f24a6c00712992606003935a90ef001c43b497d870a2b0c486497b83e60e4a4bbc33d01aa50ba4b7c35f06ba33aa4b6cc7702fa1c324b0d56728ee49b24afc0030951257638386c3098a276439d830f061a47fa4adc1ed1525255e3c48791055925562d384dd0ace1cda4a7c831057d251690b94b29267159c571475f88b2170c4179255168a165c3af908b09e5226e3b3883a913317a48d0486f8ace1a6a3f6c0d501ea226444d91f312825104b21470d995a24cc4378cb318ee1c3465787ed1876594c12b89448fdb1c34657833d0b3e0d7414d95bf1602243435a91ef2ada32d42db97cf03d2217442d84b909921c043f68c8719621a4c3a9470d8d0232d43868c3b2c2a38a44a2cc232b823252386c59f06ba0a6c580981b122a1ad43618c23128e325406486290b5e570c643855319410cce1bc870d128a0e4c2ca83332dc525161c995eb12771184b714149ac7e483c0a4493382f221ba494cd7f29de3522491c4cd09863a2248dc341136521be437817e8f074dd44cc8782917322e44bf48fb800e0d0c1b6859f0bb642144b9897523de47e4ac897fb10821d5c32986270d76260a458c33d168121ee8f795910f4247ccac3812105ae06f468b827308d921be656886f10f6366c65a487b90f632cc5f68c3b085232ba43dc86f1fce32d2437ccad10de22c412a887a91971334657487b90f6167c45d8c3b2daa32ba45dcceb074e343a458c25b10df32b443785b71966308c5948cae90f7344c6e796d51d5921be12c8391072a32cc5f68c23187630241a189a901aa07b442888b318ca23b41b1485186da053441589a901aa07b4a2487a11b510b860ca82e0902b03a4bf883ba8733136c38442878ece1ad41438399292d09fe2e6827e90073a3c13f47fb803213ca13fc8650f7a09fa2b7c4d10add1f661a3852705f6066c0d096208bbf0d842ef947a820f041c3ec463f8c7e0a6a3f7d4432486264a3f5c35d21cd1f6604181488f731a4c9144727aad2120a384d2550e321ef4ab4818f085e1a3c3a94389921a25cc4e48389131a1fecbb942b386da20ac0a691f323de0acc481428b8ba625920f2c19503ca1fac1458d8505091b5e4b995948d0318fcb90461b8656345a30cc5450ab517e638f85488beb1f243df806c8bab1c3c2c645818dde214228dc7ed107d12061ec845909a234621cfd1ef07350e66059810d124905162e584d108b2222c2cb858f09de078a006c5cb02a205da003c007001a28f2008ca0b2801003600680110902294c0a2839f06ae16c42db882b145a166c2a98a1f0b0227ac0bc8a1906c20e6452284cd1072176c188851a8b0328b42a98a1f0b3605142db882b0a8a05341b685810e12048445794b30b8e0f64066853b0b16121429f455ba9be56821cdc3d910ba216c38087a111750e661cc839b1336040428183df231d120652c800d00221204529451b8e1225d219bc3570baa538c19b89248903032c1cf446d8182031c01843b18c6a18cc56e40cb8b9a16c441683b129965234ab484830f0e1e34309846d0b2e13cc0138019020a032c492447d8b5e1164268888b0b1e3efc03e8031044202a489f439f945a1554525439d8d8a2b5a008c011001a11f4240859f10520e7c1ce8a5913d605e450c833d0a3616d42ed897312fe24e44418319053620e4500957d1489146e2a28a35145a154c2aa8a1f14960f643e294c50a7e29140b688b11116289a240ca5913d6133448d447d8b7220a42cf814d073a0e7c49c897302be001c2ed817f099a29647f38a44802300440068145946a151c516412baeae11141de82ac802304ac25c85b70022130c26684c9144e291450f976d08b2594c7df888b13f2280438080cd03da0512095c5b70b3e20a41cf839d0bb625cc4bf8939110605344f581792e422862008c5b70b3e20a41cf839d13d6053449c890712e6276c45787270bb652bca598a2709721c04066903c801b00443f7800d0b3e0e7c1ce882b0b6e140418885f913d605e423e8a18801b00340958a34882f60540bf412b80221fbc20b817913d620ac09585f8882f294c00887ef0b6e12040868a190a36105caaf855a8bab0164890947715b9146e2db8399073a146c513859d0baa25d44a0861108e9146e2618a26890328643f780110a360a241b089250b6220b42db882b07320e7c1ce85f50bb214044ba897f12a2220c2408add0ece1414494448187320e6c24484811ec644ac7af451b80220d843f785b710560e7c1ce851b0a020c4490e45f58b3617d4144855b958e0cec1b085b70716243448a91ef128e21742ee870109721324aae8b46882f0e641cf859b0d0217ea19bd5e515b9) (q (ReplayFast.packedGroup 6 0x88c10f825f0d6a02ccb4195e5046602340c484b9062a11ec0608005018e0e1c34683db0f021122119c233076e308c6288ca1032a4cb4894423391e617744ba897911be227407c8c23040e32bc2ee897911021cfc0ef8c0883cb15ac05a93bb22fa051c3f090fb23be0ac463241cf944230ea0b2c08d06620622065c0cb03ca02340be88f3031216c4a5b816506e2054c05c834b072a073c04681890b6252dca9894cb0c760d2c41697690f361d7425141cfaa62532c2b597f7105a0a4405a8335047a45f489c904f22b64d940e790a119aa3604bed80ed0bae0db44948afb12e50796065808d02ca054c0be80b9031216c4b4194cb04aa5da43c394b70c760d2c14e8371105a0e540f286db000a08ccaa684a3847a017c604423382d606340df810305ae0e8408f41e58c7623ccbfb829d0d6a043418a81e5022e25cc4ba89790c260b048f9894112a22204081933d09e6047c2cb83a100962fb447989f1062a1d9c11985451012204c16b823f27b2128c28785e120a203ac813450f9ad634ac6ba80bb0afd128ea598cb4846708cc65783b70e7e017c33a82c7104508ce8e3904f2042128c07590a0819702340b28371031216c406540d18b6203420b2c08d072205920f2c9f10bb505960a9808d02fa02e40c4850f046605940f2447b899a132473441e58b62032c0be855702a615ac05a94b70d6a413c2b9855708f602d40f285dc8ae713340768d0f1d5e3a5c1b6859b29b905962d8834b105a5a0ca5b80052c82532c36d8027023e471400b83a1281a07ec26883350ad24cf417f8164804f009c08192c88467023405c817d031216c406582328a1f02e40c4808d0b62032caaf817d0467155c18a82332fee079428742339a02167411945579d563aa46e596d51a19143e4ec85db0b3a3a3223dd7f71a1e33aca2a8d14862b22fc4918ea884d716c41a5882d296e532c31d86dd042245540c082910f3507964b991f30f4e30ea0b2c16b2d7e0b5a065c34b0b9a183205cc179011902d6b678cac811b0624046899b18ee02e4287808d031251a4a65948d0dc21b542e184db0b5217ac0b280cb02f602d44c394cb0ece523437086b50f3649ec2288c95196a308c6508bed18a202ec41595890b4205342df890f062a241c4a0847a82cb140c04c856c819751a44fb40b983120234281850f0b52136c4378c951942218c64340998f16025415690a72d6e0f6c9868075095a249423083ce811b31dc04681890a1e557c04c817b0172261c06589f3134a2fb2065c50f011a062404c8cb50173116426985c30b52532c3b4948d24f61bb436d806d0ada0f6cc0640998b8606242d4882d08b2165c26994cb10de55e43c38813066e13cc00c8021013202dc64340b599620bb4628408d995e06242878c77011a02d464a835708ca05ec4c382270b8616a42628cb5105602e426b8cb117da28c40a685bf0196314419c82ed2e7a47dc43e9203121a243c48980d3019e1c1438191ef11be23c446988812b2219dc3d187ab129a260449e88ab118e04c40dd8c0904d607944488902819732c441680cb121a47cc8f794b3295e564406687010f565adc25984b118ca118422f83dd0e35032e65889f3071a483c1738c64817332c464384c519420eac2ab85031132466a05ac35708ca16a42af817b291a261c35a886f192a314464384c506720e2c48988810e7e19f4604408d995e325428787bd0312143c63b80cb196a32c42d484c506ae492c35a884d0ece573c43487c312de30ec5188c6501aa0b9c44a838d0ae6243448987ed23e6227444080b501720594091808c8f87170c67a82e7071a244c44084bd0e7633fc380869b10c215143d088008197032c65a47bd8f7a5b5461d47bd82f62fb238dc35704da0f3c04a84232c0224922c6c02107d5143e2878cac829f5a044d44035829e09ac01a45838e361634a6185832aa61f0c3de89eb01c258d24fcce8f033126ee2ce85530756175c55084768a1f0624287899b137527ae0cc9810937727ac63b89bb13b20d844bf888313e7525461149f18b36167473e49eb8312252c28749e5898632524ecc66b192926ee0c486bf196922ee0628030846722ec68a40d193760dfc1ab882d2d060344a65948d0f0e1e3408b823305824bc4aa6894984ee5f1449240d186ae532cb2080d10f0e25224ddce8f09065d444a4c2330f866042287ccad1196143c63b8949196a308cbe8859b194125264dd817e91cf0cec266859d01761b1c4f295950af611e44a4888311ce27624f2c33b12ea25fc46f888313b3191c18b94949377573c0c4464781761b1c104450f995a06241318a55137605fc63b837d0a1e07c44168c95196a1674be797c106721c04073958513b2314227ec35506fa07c44c7882d0db2039cac284fd059603141298503124a0afc02b83b10f1a1bbc32349d984a6020c0a449bb82fe26d6b0a826293571bbc36e806c8d7f573c0bf46778cee1afc39f450faabe248a07bc4c30a1d023607b873f28be023433c88708ed71e9c8f989730b7216743b541f98c024fea0cbc81f03f2065c412499f89861b0c53a499d91b6253243bc877129925c62cf85db24862382402c67b05de20120f0c1e1295125b66e68da71a2227a474548858b7222143d348bf899a3a1a0c4c18919651d7e4aa88be8d93027c7ea41898e1a25b43648c950312) (ReplayFast.packedGroup 6 0x11ec3a4921091230d4c062815d275e22543a88890912b4fc43a388918606208a3fac5d302fe1bbc0b68557018a04fc05c908f27c6015c3ee82570fea108464847f5a4a60c0c02f8c128fbb174c27287db95661aba377c16d0aae03140b78137027e172c1a983d9006e5d5c13b964f0cde19c40ae847b0b0a162401d92868ce34714025844a8cdf1a34348806c806f172c1ec84d915ce00dc7ef42bb8ba605fc05c894b05761594a4684e515661ad4337894b112119be2a2816d0a5612c43808a7119850aee2d882bb09060f8c3e4853e8577174c0bf8503129616c42e58137027a05b4251867709060aec1f187c909ca1a343ee46659bb23724ab58dda8ca30df43fa42bba91a1b7437794cb0b6226543f484830bea140c3f882bb0a7e0fa41ef86710cc6128c5598677203a45648cd91cd016e196215dc6dd105a04fc0b7933d22a902e62e9817f0b9602e42d780c90512557c22c976d112a56141e9865109de0aec2cb800309020f64b7c872c8ca3151422c85d3023e47140258057281a124c25c84d10d6a1bc436f85dd000615c44ba89790b2e44ac2fa91f9110213b43ce806d0ca219d440c866500be28fc3378d531aae51fc6a0466fa86e1cfc6c54651903a0b740ad922b0ca1056e39e815a8ca3174c3288a75029636ea1e9c4590b960f4c27785970e8a000a1e9c5cb113211640f191c50096015ca06849309a2127c37886df000614fc21085f507a619843ed866f060a379400d977b22f9226622c888b0006165c27684ef238a124c37886df00da0f8c7e186670a7d225622c85cb026e05b408f91c51116012ca068493000612e494186f10a46165c7e1842109da1c0415f922b210a167c2cd8e6490fb005c08f46afa03a58bc84f42bb8d5e2ac214ec13d02da05440aac09108b902e6be685d302fe02e444a8155027e05bc0b682bb0539155e09e81370122226223dc5cb06a612dc851846102ba0b260628150857704dc09f85b70b960d4c0f882571132031418182bb0f42584c16487010aae420c42b42bb857614ac1ec83e3103e208c31a8698859307c4b0982c90e023bfc77780ed2f810aee15d833504ee4cf430086092eae20742b286988577164c6f9800282ab22542e9817f2b0a0554abd829d88f60a720aac5d302fe561444a829d017222540aa85d302fe05ccac285cb08f6098c3e680c506a621f42a2853d2716161427683e320be05740c782db00ae56c20aac5d302fe56142e581e302aa0a7615d836b18e6312414e8c7e82ab13bc430847b07b2129c13980030b2e05540854899826e0d4c0a8811f017e05742c380b0912b02e42e9817f1296225409f8137027a05bc25180c5124a098c2d881f1140e5d449f448959296174c0bf8891ab0a098a42dc5b71122155c4b991ef10ba1d2c42d489190c2162c56293148fbb4e1c225973e8cef0314306c04b1249128e08f8031017e2492151c9ab15b9032e0fa82248173174c0bf85cb0946155cb2f897312ea47bc8fc865b019604fcabd80cd0616561415d836b0766601ca3180b90f421c0416b905f0a8653dc2c882a2817302e472989691ca1032eb2f83050196183433b465b8ba605fc3ee8868894716dc2e9817f06c2196c23d813f0e660e34486891523de251cbea885d2afe176c3d087010a8a12e4af194df1f7d11ee23d84a290fb0d842db921d0672128a32dc5d302fe196c434455ba63a156a434c5b1132a098a430d7ed0a8615143d0891e8cb716dc399838d121a24548f789472faa55fc2ed87a10a8a396c25c80e70cb51f760f8837d29961f74503933d026e5612413c58b2fd9143e4f0850e9003095c52a47ed817e22ea3eec35303e20ddc4c794cb291a1bbc3cd47c3998e155465544eb8b3613aa3dec5c72fda536429c474b8f421c049e6471bad861b3c3e487150e691b3e0c7842f0d1e5eca15dce831b8236bc6df82bb1b79178e64f8cab18de316c66384c30aaa0b7c19c85e281970c146f686fb019519de72a8e8329de386a306c279106a1e1437d80cb1c8515fe6228cab18de368c66444a3989a128c62c4573867a5f3a23dce8308f615cc649447b8ae6327423d8c608ae70ce45a445578cd631ca287c565052513ae2ce8e8489470cf45a442bba8fe490c15d447b85be1dec4de43b7a8ce52fc3a543158ee61dec653429d98ea130c4cf8c7b0b6e51fc59189c90a8a60048f7829389b20e6a119c15103cb024449d40f789da1e72065c0f71c3a032c6f840f78b6e03dc70a8e171bba386c261882681ef16dc06594351bce03dc6f440cb9c8a380a05ccde71bd637bc4ae8dae816b16dc65a4027804e062404680b502fa60544f28cac804f023405a82590172023401380b302fa032c6564027811a02d412c8189004e24920e7c021002a047a0b2c1990e260a4a013c08d031202d4c0a94cb2a9216c4a5b86d512ce05f405c83950e9e4bec0b280270ad632b44b691790eb21f74336844509d6471a013c189105a02341a580b50b6252dc36a89670722009cc0a92fb0e9e0e54a6595490dc205f405c9683023e5da400b83a103f60cd4aa6816b10460b5c2b4905f089105967f3808c8197073c5f640b58312032c492808d02fa02e42d88395072223cca5b821f02ca08cc46589250446532c31d882d0ad602d48e384870c1e1b3c3c581e4846702340be88f3031216c4a5b80cb124a)))) (q (q (ReplayFast.packedGroup 6 0x222c7e18597079259540db809f150d04de025802b29c2174c0bf806703c503b63c7921880bb0a24064835303420a3410a964f0bea14fc2a185652cad00ee2469561092100ae2e9817f0096019c1a9802b0076054c05f80c50062078c10c957b0652017409b80ed0446523209bd57b07ca172c18494032c7613b42a1405d87ca017429f821b054e202c14f405d8b960172076c309053d01760bb8329043627ea01dc02b0ba605fc02580670b960d4c01d8151124a05747418585026e0aec066817303c6067c11985450ae24c7407685432ec6199c065871105920cbc153818b00ba022c16c84c3193e150c3d08861300e36f216cc8070bb90b261a995f50dca10ba119c19f06a605742c28745031e08ca15dc5cb00ce04dc1a9815d2af605dc194832b295a0aec2b8931d05b2484215dc35302ba1614492853b0a7a0f9434f83d5033e0a9a09bc35302ba162449282570ca2483c0cf81372b59054601d802b0ba605fc02580670b96047432881510ae2078c98e82192af60cac1ac82bb1d06216c64f84c305920b6626c82628593427c82680eb203a110caef830922f643e48ac91cd03ae354215dc06706a6532c92782250dd2098a0acc7710a1105462e9817f0096019c08e81e30ba605fc2e5802b009600ecabd8177065652b41e783e50a7e14ec2c584ed13ad00ee01585d302fe012c033803b02b215940a8818f03c6067c119c09f00b9063e1a994e3153505be04f80b682a315942e5817706fa00dc1e1815082b30d4c01d815d0b0a174c0bf804b0056019c2e5853d02de56140f1819f02b20cbc11282d904c505be2e5835302ba161429e853b0b0e05dc194832b016205641f283d482b30d4c0cf96bd10160a9a0a8c71b013e1f7201dc5d302fe012c033811d03c600ea038c0012d9100ee2e9817f0b9600ac0258067023a19440bb803707961c6c131403786561b94131402b8ba605fc025806706a605b4038802b0a5600ec2b8803702ba161c0a8819f242203b621f843100b900ee015852b0ba605fc038816d0b960d4c2b2803b02ba161c23d84af0e92139205cd4d308762aac8c4402b8ba605fc038816d02de04f409f804b00ce0d4c05c802b007605742c38151033e03b40f88257044a04de992977e81db012c2e9817f00ce05b40388353007605742c38151033e00cc09e816f017200ac13c81fd026e1f0c82790a12272028c07680eb238e408402791a10c6222f444980bd08e647643a784a8826f174c0bf80710076012c033813d02de05b405c802b1d0604fc09b965f02b2413c850823301d60f647ec41378096174c0bf806702da01c41a9803b02ba161c0a8819f027a05bc05c8e8306c208cc1ec83e3026e0cbc15394e32126017209bc3532bea063a01dc5d3009605fc01bc16d026d00ae2e9804b02fe019c09e816f02da01c405c8e83027e172c0af83532d8604dc0ae858702a2067c015803703e2095c4e382250e020afc35a8791034618cc16e881b0a6e12bc25c923d071a243c48991f9110250dc39d8eb4806f019c0b6807106a605742c38151033e1614b61816f027a04fc2e582bb08f600ec06589570d9e00dc54d40cb8e5a0104065402b8ba60d4c025817f00e2019c09e816f02da02e409b815d0b0e05440cf96c31d0604fc2e585b7059207c44e382250e020afc3c8863310361e8429b8857095e00ac4f042c98ba605fc025806702da01c41a9815d0b0e0544741816f027a04fc15d823306c2056215dc19f06a605742c485872d860f641f1818f065e0a9c3c884fa831f067c1a982251122063c020942084670d4c038815d0b0e172c23d84af0e0212e4842415986d636d20a8c13d02a202440584137823a08ca05cc925023a532c0488291140d01c605f82c88097174c0bf85cb02be02e403885af01920a24aaf923d026e012cac281590ae213440a2940d1f1e3bbc21c898282b311642a285650006165c27684ef0a424714a6a940d0de21b7c25c806d0f3a17744bf88830afe155c6bd938c826f01c414480c90b5e174c0bf83d3009701c414480c90172174c0bf815f027e04dc0b6829d247a012c097830327b104be63782df18b501c605c85d302fe057c0ac82bb2b0a01c4097923d198e332462d8cab188a0bb41ae88d4825f4c740bf85cb105a16c428194cb025e165c2a195bb0fa655ec1bc879b09320ec4c0186772d4104bea6594ed112901c60ac80b90ba605fc3e182bb2b0a057c32d923d0bc60aac03887f50bba25d44bf91f91106199414d8cc880e343ec0af850b07da0f648dc807107a224b4454812e8cb7056432d489589da26aca4642bb827e057c2f1923c846704f409b823282b302e415d81590a8a15943fa85dd12ea47e46648c5b28fe32aa448c74f09c9155e16e838c82b3174c0bf815f01720aec91e83530aae56140ac80c5112a22ec3fa8891211e012c2bf938b093e471c80e919b08163242448c15d0b0a224244ac5d302fe155cac2815f01720aec465923c8953010408a41598ba605fc2ab958502be02e415d923d112a056445f80030952232eabd857e8953078c27784a92fd922feac288bb87b24e2c2bf48958ba605fc2ab958502be02e415d923d06a61bbc448d4fd0afd1fd626484c31cb915fe2bf8c5a8ddf16142778b3a8aaf174c0bf86ef013e0d4c2e9817f02da155c06287f502ba1bbc09f87dd1122) (q (ReplayFast.packedGroup 6 0x1fccc208d3e894734c46b08ccf2daa359a24dcd3b110a336a1f4c14107d110be5ef9591188910961ec921087d31fb40a98139136100b6222802d0899075e3ae828f0f3900b602797f2805300a401681d703ba442a15ec7d502a23fe40ec914e805b00b48a042a794c228fc152c0bf110a5eec1ac4103947e162202ec05d0056523436e85b10906532c3c3955f2d06252c416839122aa087c49281cf0206128c15285650cde0f7c33842a580560174b41948d043e2494aaf894b2ed205e412a84e10fb907165fb888518890176015825b00b9065e92994b528ce0714a5f969a831f30e42a98c3481ef222c15340cba47a2f7c1cb8bf0817f337c665839719b101862fa882280bb0184144810d00560e442d780c902f203dc1808255068e171c22c80bf0a8a159404f800307a2165c89585230972139c290805d01d2032c02f97a928ce3f0a065c5dd12f222044ba8951147e0b24283850907521d9ca6a881d0d6a19d439f82ba817f538414485af01925b0c05f84d10006065ca7182912502535205fc5af01925a6489f940d0dbe084421785f50cde208a030c02b01ee0c042e981790196159400184e51566063c04f839122f640748cd82bd213e1abc03080c5017e083c10d8153091644cc15290c907ca204c39e8424857b0c0412a83472f0603f43e680e920da3fdc16540fda2f65a444e2915921f207545ff40cb8196086c05f80c5016600ac07b830102f23a0c12a8a37068e054cb24829f054a0f2c136849b2d2a0f9407e91270492022c04f82bd0889092602f844b2ffa0ec207ed6950b8e4e1c29f95e127f2199425740cb805603dc18082550722032c3e680e920da208c0a08248819700ac1c880f7060205e4b618255146e1fa41a385d32d2a196408e853d0f920fa432f8197104a19bc07e81f508be0f2c03880cb0d16419468c468bad8620940cb866f03ea01c4b4a8e83088e199602f84b90b11197e3c882912c9e17d21f4c5370a5e0fa229ec5c72d86207c4118791052214f4b27859100da19bc1f1865f2ded196601580f704aa5a5418081791d0628dc3f483472c9205742c2853d07d2578429b9211214612e438086cf110a1ef4622458997f622145ed43e98ba61d142728ab30762063c04f83e90d1640748e6919b0cb2456229ec5c7104614e497a83e30d310af625c80f9113a25e42ed85b70b722fda15dcd39110a336207bc02b04aa03dc14485af019200ac0bc85c709c2222c00182bb08fe535437884590b8e222c001859709da0d1c1ca8391057a148c89a8521279a08440db938d0dc90af60e785c71132497c3e682bc89c3422cbc1811e81ef00ac12a865b005628dc2e980f70f9a0bfc1b786771d060af42b2809f09ca2acc80e80930da6221461a42bd903e208c31a879d0c120af4b138aec81ef00ac51b86770e36174c07b8565013e1394559917b203a5a440ea915881ef00ac1c88a370cb619dc38d83472d2a03dc29e8589018a083c10d86e500be249c27045898cb600ac1a3858902b914f6bb494a300be000486d40f780560d1c332881f1046083c31a80f70a7919de74186510ced16260158a37068e174c2c285870b1214f43e487bf0e92045484589c504ee5fb419a83e524e51d2606592d9173a1cb229ec5c700560d1c2e9866525ea14f4b5784e51566027c357471b872a00aa33bc67717f5199637285c725ea199400183348e3306f40a0938c8dd316dc5fb46cf8d9e2fda369cbf70b6e1b4a372c5932e8a0cd2369cbf117ea2fa448d8be08da316547df80028d9f16dc84287ff061a31a467989b319f902c601887ed016113863a284e12fd91a7e26684c31b850b2e09c8091059519de606839718251996ba285390a7a0f94930465b82f200aa328c4cd098635b2204c41508123ff2319c4c1072d18c6222804f0899178e2e494c28b1756f40ff45818b0a56da2bfc5c724aa1c64294845c8aaf0ab41f1845c8a771e44347882489f70d6c61844ad899a29d2254c5551925126638c848088f71dc4adf44738aaa1a1222ec45909aa12b2095c56509aa171c1ec86930256120222dd1f323de52ccb3194ae8763174c1d84439a3a245ec8ac91d32192262480e443188b212b489f822081870d543c685808097012c0618030885f44dca3b822487d3174c2a9982b17d632a42148c3887c30ce43f543d386be5bf21e8c2bb05110f0e0ea8fee828b16bc0a242f9a51a0be21d8c4e51566471a1acc5b92ab10b2669a8cd31af210a46bb42bb8b5e0324153c4590075085626684c3193105560aa821480570a9c01585d32b950a9e2e9817f136a00aa005c4cd001505560aa8c6b05da311a14ec4c319350a361278136846703ac436421582aa31720f0c2fd1201062e380946282ab1b4c368413784da0b6a075c6f10dbe01b2025c155006100de82790a101d64082015c5d302fe172c02580670056032414494e1053a04dc0bb832b08ba0f3c1f2803682a307843ea403780560a2402580c9026e174c0bf85cb00ce538414e8177065611741e7957b006e19440a88571013e5a540444151805604dc44540378ba605fc2e5802b0192012c03394e1053a194414485af2d8604dc0bb832b006e11741e7815107c20fa41e492c30dbe116c249415180560a2402580c9026e174c0bf85cb00ce538414e8177065611741e78651006e0cb4b6185af08b2) (ReplayFast.packedGroup 6 0x96c02e850b088e15141ca805900521334380825b2abe16bc0649699227e087407d80411faa363451f862b19b100a62a2850b1f1e00a42d7852280b3093c066837302da00a42668c0d057a017c9e58cf0805346d416c915922f643e41e1401b813e00ac12d805d0d3a002caaf83470ba605e41c88395003600a4066978300060a9c15e94b500fe0b2c28440298056002c04f8391072a006c06482890b5e05e422c85c704b6017434e80f7000600a42cb95bd29c213b402583e529924b641e494d502b608740db805f094500a625c85c72abe174c00185070ae2073c15e8899032e4ba416785f68037032414485af08b2171c1a3882f23662194433872500820edc3e781c507a214d411986f10a66595425294e303e6022423f83c10011002e015801b00b2027c03a800b00ba025c798978307b252841ca816d00ee00a42218185042500a612d8029049101de1ec9071017e10fc29f40598036032cbc180590056002c02e8391072a096c34e9371019a52841a3807700be000410e820d0c72467cb08948d066a1a5c0eb880f00e21a1c24d83df042a10f421c40778ca201da065c02b00ba016400d800b01ba038c1b9825b26e252841a3839502da032c02f824881971a741ec85c70002087410686392c220cd434b868715ea0f7c2a1852105ae5d1205fc5c720e2417cafd405980560e541c8801b00b2127c25c81792f06033400594a10b8e096c1a38077057a2aeca5a807f011e596c16592cf101e1bbc2a14077afb60a9202cc02b00ba006c0bc85c70a7a002ca50825b072a0af432882bd22f64734bed80be803700ac00594a10b8e096c02e83470ba604542c8858700361a741ec84b10972110421e97ed0a7207348938661109a1a5c30086390fbe55ec161805f0575006e00d802b04b6002c2e981150b0e16441a3809f07b212c421f97ed00ee4d44b4e401b8cb600ac12d800b0ba604542ca805d068e016425c84970196162410d820f0036065c16683e92799032e2c394a104b60d1c1c1815d07220e5407e826b1d060aec34a82bd12e6065c8f781030195058e2f090268207165404182ca81fb0e541c8825b002a015c08e826b0df63a0c15d8fd5099e1eec23940598056096c00585d3022a161c258905f07b22acc02c821b043e52dc1ca805f0205016612d87da809b06044d5400b801600ac127825b094a017438d8059282e1a7431b86390c6a0fb40268443042a06cc899404d8056017402c825b0e3633c400591b3094a085402640598e36002c015824f04b612ac25280cd00b2022c04f8075012e3cc402784450a8a0aa432882d880b31c6c005802b049e096c25584a500b24b6407e844925de0f2c7ea97830ca205b487c816281fb174c00584a5095600ac127805904b64cc438d805d156603f41558163a03a47348ac91b5057a38f207ec4ab13ae2714a7b40598e36002c015824f04b612ac25291b30082016422486451faa19440264059a36600ac12d8ab3009b03f480e404186ea17e2005c02b072200ac2e3817900ba096c0bb92d9282e4cc402c83470016086c10f948d0082065cb78905f1fea058c166845f101e12bc3cb8e8309721eec1cb40418056096c1ca802905a5002e12d92d9282e0d1c020948d044a000419a83950016065c82f82c7058a190a005c001066a52b499892d90b8e0134136807115ea0a3c4eb815d07ca3a0c3dd85852422002c16485430a7239c415e404d8356013415e86768083096c020826b124905de38f85c700560dd443284950e4a46cc1db882f00b2096c02e834702f20f1c19a829f043609dc1ca81532e6605da13bc21b00ba00ac12d91b30b8e0dd443287cf076e0c1c13b878100be0b4e3288588853f00ac1a3882f06ea016419a85c70e3e1c9443283c702f212543e791b3076e096c02e829f2796068418382770f020af4337429f80b200ac1a383750b8e1c7c3928865078e05e48d983b704b6017411280fb072a05da02cc1f50056096c32f82d300b24b64998802b041a0844197805d068e52343ca83950541092633286510be901662e3805903ea0cac2a496eb041a0cbc015825b00ba0e546e88177805219ba02cc1f506561524432820d03e60cbc015825b068e00340bb83950a5a14dc14f8dd100b24d44124465f832e46ccb7842d3842207d4015825b00ba0d1c32f872d07c6199c338865b06560cbc01582d30b8e0834107802b04b601741a383070d160aa432885068d1714fc29c92ff0ddd19c6a76884a8cbf0834108802b04b601748d983070cb6523432f866f0553017c15480288cbf0174015825b041e083432d834723660c1c108948d0d1619c404f87450b0a197a345d1b3060e5a94338c05f0cdf194415d41b3a2b2471c8e8917b0366466a24dc07d24c10aee74182bb0935190e0cb93cd220e4ba496c9368838b20bc32140cb838a032cac8874b295d0e5e6638c41072e32fa239cc41110a2fca164cd8f1b120e5c69d42bb857611cc1644589afb6162215dd7db05760b2433888851a6619bc69e467199a23374337c6c32ee91996b888c0e87bf0f7c330853e8cbf5da40ae4447889a111c31b92a28cb34bbcb2245f58bba25cc8f783b3981a2fec1d98c128a7b417c127807f015d142682f8d3729ed141ebfc8a3f0936176c4ba91f90a0e52f469e888519b9141e6968885199902fe05f849b110a))) (q (ReplayFast.packedGroup 6 0x6162cf981a82731f341bb834f05fa09dc13696c3075a1c649a6806d02720b4467b81a300620a840fb8070827b110402385d3193204f451b8c9f0b6e002c60f84cd165232740bc94cb291a324c5f4878d0f0e045c309859b06da1be41ac86a92ec104f60238029027a366c64f413d808e326c22085d302f22fa421189730b6e011c0d64115932225d207dc59b2ae5011e26180291b36011c0af80fb022a04f466188e7247904f6023802902f20454baf80fb0176039c2ce85d32fa219ac63d8c5d12ea250436383070ffd045607d80470052561409e975f01ce002c1be859d0ba6309c60c8c2d06ce1ffc33595730e0225fc3d58115110630a4230800d02f2306c011888d071a30ac60b82dd0f1e5c1c04b40fb8052011cbaf800b0b3a506421280bb030a05e421997d1199231bc1ad80fa88673204638866b12f222745458c00884b5d7c0058c19185a19ac4bf888302f2306cabb8bf887d3139c49c40778b96039c1f184b6808f011c03b8be50b3a00a40058bdd09865f444738bf70bc62fc203bc047005201dc2f1800b17ba0fa414c8bf487d32fc405d84c1030901de014804717ee16dc0058bdd00ee011c0058bdd17e21b1c05d84c30b6e16742e985db12ea25e44a0889d1102109203bc4c30176167421c8bf50b62532ca4685db0d6a25d44a0847908ee11442e3871d24f62fac07083ab07c62f9c26c8d18808f174c0bf83e900ee0a6451b859d098616e42ed8979110222744ba91f91282237c0058029038600b44478433088625c4a2f8a4f18da02ec2f681270246081c23c847701f212f422a804710e1110e2dc85db12ea47e40058c2b253a1dc46104433998a17cc61443e98052178c03bc4430b7216742e9800b0986176c03b897512f2330c6168941113a2204219407786da110c00585b90b3a174c2ed908506b225cc4ba8701019a0fa48fc844500ee174c221859d0b72176c4b9842387d2108a222c5ff038600b48e74443aab6110612c80288873130c4b842c1822e1e343c382c127d2252221bca3702fd01de03b94ca886702ec363842588f203d439d8451019a1c0408a4423a3de56443d094af0e0247cca5980cd2b0e04842ad82c287d30b3c27243df86ee4aea1e5d31d05850f1ea48892487870d8469143b78b62523408b81c4876320b41ab837704da0cd40fb934d0b6206fc0de8423012a025c1e786e10fcd0ebe19d8dac875b0bf48574397898213da1b9d5bd00610d1e3c796c32ade0c04070874d0f92207202ec36b10562c62014c029186e00a4be5802900ba0dcc64c84cd110a0d1a1b9c02900ba3f9c64f8373068e0dac2db88851352132445a850f19050dce64d84a92dca0d1e0bc8be886571334342805a85b327841cd4029898600a2163c2ff0a8100a601482c705b202ec0c28c42860f1c0423c8451022906162ce818485b30b1c0058c1485a705e45fa42c7858e002c014859d110a2f74a5d8bf4859f0f6416142cd9fce3112165cbf511c22f720e1cc2711c23302026c73f005b1b0c3638c2a805300b402e804d02f2523408087150d12171c1f18029032e070c3a780ae85930e5402f42bb8f0e01b2016c02d041a130c016948d0ba615c444891c6809b00b415d859d009a073415e8633031d0af66488553195507362e9982a809b013401685d3001613941d885c7105a16c4a4694cb022e1e1c309821b225647b2026c02d041a00b4026405199220eac655402d80a2073426c802c839b01442b283d90b8e5d5c02e834b105a0b1c00596830b625234a6581170436184c30b85972f061f94377405189860f6415d859d058e014434a87c32e3e0b0c4b94051857a0b1c26c805d0696174c8e385b1291a532c0e686d529da01e43a18050858f05e402e42c3a3de47cc2e394db2b0e0b0cac842c58bb625cc8f985c729b66104ac382c38b2226fa15ec00b04bd08362ac820d19190aee02e82998b6217c2058cc390aaa3102048c0910161054616e8150849316d4124407da66201f2038c29900e103462c180d082cb181c0b242a98b9a200a153c5470fed01ce32e8072854b0e0c399429f86de203a147c00b004d09de1bb843684d7171c2fb42498b361bda119c1ff0865086e080846e84270d5c1e3402d8aca0f6434984450c620f2c31e802d1fbe21244d68424841f47c41cd420d8aaa32120ebc5d506a2071404a858510961b8407084952c35073e2dc89db115e25d4ac894af2b0e52cc2ec87a10e020484066861882cf0db40b341cda91a1b5437085b1132a532c2e385030131059e1ec85c723e647bc0b48167019a0484b2e93150e025ad42a141c586a2025442641b78d8650da0d9c3af075a21da0d6c993192506164b888e10d9a15eca11418186ba52520bbc3510f26212a081c33b139503f662e87ab18f903ee2ce8c2d067602eca4a90e7121e15ec4a0861108f103deae08cc88197167c2b940bf98e630cca5d8c7e811302249814097879e2492029c1ad00ae014c49240898092183203fc5c7288901f696c84f480ef1e1c3c682ae80bb002c12e40598dca0712028c5710b8e4c7426c80af0da23efcb2e976300fa1644028404d8ba615c41d840418b3a18ca015c70709fd00a63e48672801700ac12a800a803720b4a4685b10099002e00d800b111600ac01481792dc100a600d800b0902222c12780cd07b2134422c83ed0056) (q (ReplayFast.packedGroup 6 0x30cba88c55194a0bac19c8385121a47cc0bd850317e252cc066886f057e322c04f8093075603f47f64097981a31ec1aa846519860d8464c81f1105a32fc0e482f1121a03e48f991ef02f651845f88caf2b0e564409087a1149a3294281869d19160eac33f916a805f001c1aa84650b52065c2af924b012e1ad46398c9f180a31341b0802f1226220443796fb1905065e0f8800706aa1194416809718e6327c6028c9b06c20724178867b121a47bc47a9461192a06bc5f482c307b2022434e8c8301f2065a0d7c1f106fa5d7cac28a0718c20484133944c832f024c7f9415ba3264704205901481f30c2c1ef8308812f03e400385a9012e21bc1318355012e140c0bd85a90906157c925884d105a07c410f809f0e52056c0d787290bd210843368663093e03f4411415b813e31c46488be71896300c2df833905d647dc06693d901fb4ffc181409784c60d542d4924b0dba21344168097043e2494aa484d701fa0254148920d048a090cb5b409782f60d542d4924b0dba213410f821d124a1a7404f95490b861b6404b80fd0bd2065a04bc925012a025c14b81c107ce056c02f8c02832f07c41aa924b0dba213431d94ed0f36084c00d927b06ee125c9c3830502aa009c0a38196835f02dc40991090841065e8be850d230d058666382f11825049e6198c4102470bc45fd40fd861603f430182a50f320bbc63e40fda2de411c238917a81f3001c1aa846504c5001e479817d000d022e2de88c0809b31fc6368cc505ce310c608819706125daa011c17b17b9001eae98007197a320464f8cc31992008c1af817b17ed001e22280fd193a31fc65d8007023a13141b0808b185600b405d9495121e244c46f889d1102081c07c804d03be3042045d6d518860ddc1b0835303e2263c6088123121a244c8f991ef2d12234c44095872b2252bc0d781bf047e090409087a1024e1ad4398967100da022c66287a905e2009c0f38a4d0126323a045c1af033a316417581e70116024c64785670d22135c2268f87039645da093c7a1024207c439f945f0cfa3314647819d0ace135c5268c592fde062417593ff0a2245d2091c1c9005e33140ce8c58800f31fc003811d82f62fd2003cc9d098a31b41b085bf2cb2009c08e8c2b005a02ec43a9225128a243448787050e06034c06791f323de237c4a095872b22081c23b81230f62001a08ecc9d18da0d4c08e91f323de0b0cac3959107b20ad464781611951047648680ffaaee304207ec44501fe31e40f7896b18ba31cc26282f701fa306c05d834311c22b7c8fd89c913a20b0c44e83d901f2103463840fd98e6317417b96d5186616fc1b384c50d8616941a986d9056624fc4e4973b1076312407e89e1116a561ca5981210246049c06680cf0d86489438087050e06047463e877118e904762d58a150ac6209c63a83e50eda06cc1e7960308ed03f62e085bf18ba0d9c2d59591295e03f4380856318ea0eb40018c71075611dc23a80b308a26084ade811d079e07fca6443ad89ae0e6a159c35318ba31cc8f991ef0586561cac883d9056a31c463a81618c820eac0b041ef98e625ac13296d51866300415991ef03de5642159c4c50d86269c4e4945f2e760aca0f7c5bf0d860db426296d51866489438081f106a60ddc2d291f32d12561c11f81bd18ea07bc8fd945d06821dc4159cc49033a31f20f7cc7502421e8460083770b5619ec33e8c7d18e20eb42b384d7149a3124bf796d703121dec9ff83350a22470c9358fda81ff11142218c972e4224348f780ff18c250ec01381312e4224348f7833d0b860d84415814d0b7e47dc41e82b3295e51bc06786a71936158c64995970b46139cc0d81ef127103fe07f813182f62fa207fc2ab2e4224348f791f3067a288c0a685bf23ee561cac894af01a6033c32987031926168cbcf87772e422434415979f0eae253445588db1272144c07f8130888b326465b844502f62fc2222ccc118f6290441e86b888871b0c2d283610f491106664965918d90bdeb2c8c77195e169419e8917036d07ceab881f30fc507d62ea81c50bfa07d20bbc7d1033603840bb41f58e2613e20cfc2fd04da067c58481f52c9a1e2417b4433a5e21dfcb14891883e749bc387957d2ae20e0441787590ec2265c19a81fb2bba07ca212c3cf02b90f561a8878f2ade0bf4a5543c7869a0de417e826d28f22ab4150964f2c9a01c40b583c6851b1f1c48c877f2c52575a0cfcb0905fa067cb1041f3803e5002062c0b307a9005e00b8015018a025a0d0c029004d0596a4685b11a9a18ec0b28100833f20bc1a688eb03e60dec136964f0342067c0cd83932bae0a34a00442386f620bc1a6826d066a07ccb2782fb2d7a1f6400480e9010641b213bc26d06f2281c0f9834d2c9e09da1e3c97b11490c76059846b078d0a0e19c81950e420c74141414983e2094c4e380830b2a05220f2c2fd04da0de488396bd027604d41c981e303c90e2618b8646860f03a41dd83a101064b6cb95427785fa1e3cb268aad02d60e4c883413da876339cb658cfa808f1ea4c034029808e366c0144047808e04f46398c9f0b6e0d840058c1f067609dc64c97cb107109de02397cb008e04f4639800b183e0cec64f8361071624348f785b7243a5f442a284c90526320a0d6c33d06c216dc3be86ab0712243c8f791f90a365f520d1c4c70bb9) (ReplayFast.packedGroup 6 0x30444998c8f097e014e04989ae80a30144026817b00a5014626d804d02be0d4c384805080a70e645fb404d809a51a40298217013251a402985a506c201e204cd469023a014e029809793fa1ae46214053907a331460880d505e241fa026d469009a014c0bd8bde80a751a402680530b4a0d7410b807988f605ec5f5404d86be01346218c41024e235461c404d809a0cf404b85ab09b601e204bc0d506be331c607966924aa0dec3d08c6b05ca25f203cc33d0b4a0d7c23d88790b6616f42f5808d0ac2301c642809f097e60ca026c35f02be33246628c1101aa171417880792c86136c02688c30bd501e645991f311da24341c2830f06c608d46368701074901362de808d236601342b084bf191d014e664956d17e900be60882e518d9008e01a800704ba008c60f8c05005e31cc4e78c9f06c216ac0298c9d2e42243448a91f323de04c4415814d0b7e5644ac394b3295e033438085c309b623fc2598c930ac611442d1808d0a262422029c33b0abe523462686b505d604cc1c280b3121e249446f88f1021a0a0a017c02318e6326c60289cf193e0724488887f121a0bc41b0802f193a2354649402f8b56273c64f817b29962fa43b384db11fe00bc2a297131905008e011807918fe014c60d8c010d9a16ac05d886f18ea31c408c9607151501e60298023183630042af8c490b5202eca4686b518ea182c472886f1216046463840538046306c05d89cf1902014c63f83430d9a238426d89c913a22274471820923de31f418b9461011a30045458c71005e50645f24053804631f4a4686d509b630040298c71013e12fc33f809325f64052029c5a911fe151426d85c3139e32040bd8be506da523436a86e129960d5c63e8561011a31d428187a911120264b7a8c5d061653b43cd812106ee01e4578402380a6025c61589cf004630b204bc053012e02ecae0817b1822136c4998ca9191e027c1d584bf01263eec9958ffc80a3304c26d89330c823244028809f0205014e04b80530abe305c0bd94cb17f20bac26d893315c6307404f8817097e024c7f84053812e02dc2af817b291a532c08086b50dc21d9c029868901760d8419d80f7070a0b74061813305ca311c49981bf0d91030e60380c312662b8c2d08943180615142b1895307564f3c04640f78176243c4898941113a030c54581331266312a061cc071266046460140b7812e02ec2af89cf18b605eca468bf70d6a0d7c0998c12812f273c04b80b7185a30ac011c22713ea1ae401140b7812e273c07b80b72b82331205bc361293e51840468361292a2434487891323f222744708c111516323c271817b17ea16fc0b34097812e02dca4686d50b8216a4517874f0bd61584281816f183902de07e8097291a1b5435a817b0b8216a4517874f0bd61584281809f017602dc0618be6820712fc0498ffc818717042d485eb0ac20d8443a80b7121a300c161813307c6030c62540fd812e02ec4e7833b0b5205eca468bf706be1ad42e089cf0e9e05842f583850ac232ac4878c911282046204bc9cf011a03f46168c2906c251844f18883012d03f604680fd06c205ec0818bf3293e5182081c08d291a1ad407e8743020504ce30582eb11be2612081c3612cb25254486890f23e647bc46f958729665184ac88121019a303c63587a10176182c91083b118ad03f605d882d139e05ec1ab948d17ee1ad41af8c1302c25624486890f23e6237c71f860b177631bc62d81eb07bd03ce2b0808c818716a40e2405da3f255ac6494035806a001c12d8007006a096402e8bef02f200d202ecc25187a00d464b800700ba335c1b4814d03da0cfc0618cbb105203f4633826901e6236207ec0c319765a7c65e89a92d02256a061c33f03da030c633826902ca0f5c65e405d987a309464b8cb900ba32ec66b8c250ee64b9a079c8e312b5017665c8035000e335c61e8369029a030c63382e304d23f9c65e87ab0b7e01744ed88af11ee217ca59822d056d030e19f81ed2d2632f46058195291a1ad40a78204806b001c0618257006a319c63c8c97184a335c0798cbb11c2482c44640f385be02ec126890f11be523435a860b181500d6061803518f2325c0038257184a335c605833b292632f41b082eb032a0e1448788df017653ac30586111975030e61e80c3197631e461e8cd72b263a42061c03518f2325c00380fd18ce03cc061833b05be09a4081890f291a532c46f88f1050d03f663c894b06ba0f546128c53067607b4a4686b501762eec46f890f070a0bac60540f392963092061d68318a500d601a8c791972001c06d8c5305da05fcabe8cbd06c223f4b9e8cad121a23d4baf8c6704d21eac15c403598f232e464b80db18a60bb419c8c3d06ba0e1448791f9006a5b9c65d403581b6314c63c8339187a0d7465c82ed070a24348f980c317de573c65e80350266319a01acc791972325c00380db18a60ce461e835d05da0e1448691f301862fbcae78cbd23de5b2c65685b1147255ec0668ca30eea00d44ca8c24814f1e84a2d403586720d741c28913113a243c47888df121a23a405d81ed292e00d407a80f3050a08bc25f846700ca00e40ca80a710e1030e4d486bf1979001e479817d000e099204bc1c917f1001e0038262805f16fc8f7816728c2009a003c00706aa16a4416846503e200bc64c8c7b198630341b080970abe))))) (q (q (q (ReplayFast.packedGroup 6 0x48744b9833b23de5184616811904c107866148c9b038b0cec2ce87fc833f0e0c0c2c99b04c101461c185d3071603cc48a870d128e5f8a011c03500a2008c1ae828f0b6a002c0c2813587063324ab6826280a3008c1ae81350ba61c342da8051030b167c19e8839243a04b42a7956d198d01462e9870d0b6a0e0cb678051030355b4130405180a21af4753402386ba27b4147800b030a3a0c0c08cc500460a520c2c5d310a616bc14494e1023615acb6781e303d20ccc3f097531989060687a81ad053904d61c180f38052019ca70802903c6098426a964b0e860712076c4c32fa1020e1b0859f03d2032c2a384c3067a16d41c595bf160224348f786271c9621743d7878280a30cf41d74035806a020c0288c2f01e60a3c07682770b6a30dc618959512e647bca1d95cf188903ce26683830ba6305435f833b188a5f3c048c59b18710146028808301e6020c02880350122316c1d380ff8b36313a048c28f0b6a1cbc07682770122327c637959512e625fc8f788832aee0eca048c3a7095a166435a924c80a3020c01a83830ba61afc048805118b502461c1878f012203fc2da808c81ff23341ae84ad185a0cec41c859b195502463c78351105a00a454e8af70d6a12b46168181122a251c0a282bd0c51020e01a84cd0106310c6178681188a024460a828f033e13ec87a409187061a04622859f30362ca41ce835b0b6a0b7461883b90119020e266835d010631642cf981b21ea0a3c60b408381060a3c1ae84cd21ea16d4bcc83a70bb633244bf819f110600bc1c6408386ba13342e9809100523a0c38685b521ea020c3f5409186ba13342e980910e1a16d487a8c2b06765e6441c409186ba024407f96c30f8a055c380813518560a6c48a8c21128e18a42a285530fe2004423e8c1c826b0d740c0890d121e245447491f9128e4b8c02d8629019a222c6478553195103fe6648185185902462db863f0bbe020e19d8c2a80a316dc1d385df0b360cec6cc403580a200d462a8c3f19820d741c181d7193200a4261859d011a16d4ae790e719860cec70c8c270f6e09dc6344035806a5a0c617835d0706266c0148c4d011a167426185b521ce0cec4a58c16806b174c62c8c4306ba55b4664882b0b6e00d41bc82fd04da07843868ca92f3a166c2749575243a1e84188833b20da0b542808c2b026a020c22896bd03c6024201acc6d01fe32740148e83098600d470c40ff83ea50ec4f1888301fd07d61c1808d051e04ac6158c8f0992291c65441f38e0212020f7c4d503c60714a6b86ff0dc613d20ebc5ad0d61014602888350ba6075c62a8c3f03c20a6c3868915128e077a0ebc8350ba657440eb8c2f188a078438688b903cf0a9c61c41d786ba574419e859f106a174c14d8915128e075c62d866b2f9e31342648c4b02561c341538c4e83af262c3b38383078e0972028c051187e0a6c48a894703ae077e1538ca483af0e0c147826080a355b4028833d0b3e20d42e98c6f2f9e07a426484c318be3184095870d0a8e318a028d56d0b3e20d42e98051188a16dc0eb866b2afe176c61b84c9186a30e409585470e19075e1ad833d0aed064e2db835b067a167ca7f8e47137a480c313890d0d4647bcbea87570f6a2662028c35b00a2064c1728c1303be262c0f487670a8a075c5fc41df851e1edc72541d785ba060448691ef2faa1e8440f419386b60cf42cf83831c8e26f4486890f0ece47bc46f819328760a3c12e4193a9fe1ad40c98c2d051e5db487a81cb8986327a0c9c5cf067a20d42e994bb03da327c26a845929c216bcaab80b30182080c0c984350042038c0e284af0e1a0f7487a84c9192107162d785cb08b2078caab84af07ca11b2028cc47038a3154028833d1c8e24348f78915128e075c14781ca83af50ec62d41cb8b3e20d42e98c5b182e50ec33597d10e1a313426481c98256312a0e2d56d18a9069e89981a7091d04760d7811c83830c8ca0f41af835e10240ad41af8806103c208900083374054bbe83fd201104769d690128027115c009411982320d44937811d0e2607ca0cbc5c708b505de17d826d2f4a1a5cb748661077505be2cb84ed057d059e35a872082cb23bc9714161893a44520acc6db0dda066a099c33504960b6a098d34d076d049e1ab9426823b0c4c0eb41198baa07d497987d702ed040e197861a81fb523430794ca81ef22b471f40f39d1e0d54ab482a90e4e0ca407990970576212a079c5850dba26ac42289f90ec9030e3db8c6a816f1c1c026409989d2056204bc3610d6e5182040c77109d2526203cc0810965017661887b7187500d663687b71965001e003817d0069013662087a91875008e66287a91965001e003802304ae0132029c5bf029a20ac1f4959680a30144172927480a32ffc1758c46809b00d40038023009a31cca348c9d186e136c0288c9b0e12327c41e813080a331cc14d805d121d013601a800700460134619805124ba057c26d87091266320463885bf00a501464b58c7d18660da406a8051190216fc4d49449116a1ea44f0808d09b601e46388053897e014c60040798ac20e6a028d66906f6317492a84db186603540af8c7d180252fc18481b105d241d48a695e1097e230c872956311fe04a4079404d806a001c011804d00a201e40bd835309b624cc5f5864110c62f9a03cd469012e16fc0af9469107a) (q (ReplayFast.packedGroup 6 0x56546494023804e008c055801d015e023a074c45909aa171c22e955507c6038e04e9556815f007400b802900163f9cc0a83690b72590c06a88b323e622d4476897313c202bcb7285dd0bf6167c2648da51cca07cc97140af8052171c0058545015e038c180812b0e0214ecb25845d2f06588c82f81a900be5ff2071c0d506d252bc9718c2c811f03a404780e30282167c2cd81032daa3a9a0a0c54506d216e4b21888501ba22d425c81cd05b2330a071c029011e0da407140e98052075c0478369015e038eb72859b01c616e4b2191f312e6177426484cd1cc1038e2dc888b09020334380816923e622d44b989e10bba52bc2668ea2815f00a41b485b90a8a08343e1964309a2083a047c0290b92195451b8395005216bc2e4882f015e167c22c859709da023c10696e4815f00a42d785c9105e11642cb84ed011e0834bcc96e4811f172441785af08b256f4445848107b21344392871f044210c40a9846d2e6601d420e402ba21e01b2011c0ab003a005c011802b0052023c09581c4811f00a42d7808f03ae038c1a284ff0e02171c26a812b08b2555401d815c811f28dc5fb402b8052075c51b80e30056002c5fb8bf1030a2f72015cd1f074e3492011c0ab003a005c011802a808b60545fa4023801600a4c0a801d002e3f9c071971f004633946918d21068613fc02287010d6a0602011c017005260547f3800b17ba2fd45f5802317ed00ae0058bdd00562fd45f8971f065500ae5f5859b2e3e20b401485af0ba6171c22c859703c60dac015957528c634743d087ab0e0233e4240829f01d20eec2b881410a62023c13580ae83c70a645fb41e1815200c20e2cbe70aa62faa0c0c45909aa171c2d7822a82470ea491b410b8b3600aa081c59f0b363a82071c59f0b36342206ec4cd110902c62a9812281330cf42cf978080bb167c2dc843906da0534414854709d20114aba94dd0a021b2c35d87af0f66033c4ce4035897626ea00ecc2f015600d400b801d17be3f9c622830100ba30ecb2c8c3106de09b468b897303cd01767f38c45068e310c01485b913fa1cbc0058c1511f604ac2648c34803b2f7c00e8029186e30ec2dc8c3f060256544b991f31c7e30c41b7826d1a2e31143fc8098803b075c5ef830101323114621859f0b7230fc06e84cd001661042ed805d003a25ca04cca371876310c2cf85b9187e13342ed843312e62a44618401d86de007201ac017015600d45ef80990342310461b84c314860b3204cc03518822f7c04c976d18290266c0a8c430b720d0c0e24035806a06845ef8c41187e30dc2da82152b2a1674521897312ea31148f991f91c7e30c41988c4301ba1b0c44d8422806b02c462080e300160a3c14480350b6a067c08685d912ea254462180991871038e5ef85b901bb30fc60a8b29188502c66208bdf0b7216b441680b1187217ec4b991ef0c0a10bc62287ab18620bec081829e8157556c00bc179002d008e1a180aa802f005c0118c32818b153c3d482f4802f005c0118179189101862b28060802f05e400b40479366307a00bc0470046042c0c0800b011a16d4ab681e318fa31cc10a944b12e625e44ac889d110207842d8801718ea0314090816d0a3a0ccc3d68c5c818b500406680dd01c6031407a41e198f6078463f41e38ba20e0441784590b5e0a24b128597023650b2085c0470046573cab685d1070220bc0c0800b051a0a3c2da810b1d0631fc63d821518e6176c4bc888103c3235c380926e82170d3ca7084590b5e03241448597023609c40f184f304320cd430089b90dfe4a14108849281e7033400640bf8a9e07d2055c5b70fdd011e0118179008e32042d8968318fa02ac4cd8c7b249a1ad425640ab8b6e00a4639808d0b3a130c2a785e72d95011e0bc8c7f1902167c1148c7b015631f405f8047031102fe00580f281570dac63f859f021606240558c73017e130c60d95730f421edc0f28c5c8157042cbd0836b0155042e01496c300ce53840d140aba8c61c042d794e1069e173c22c84d503c25c3c22e82710042046c3dc815d02e605b40858593066a02ac3a941e183c65c3a0d1c5cb03dd061636284ac826b50ec62e41238992175a028c54703c101362a38caa808f153c02340358a9e30ea012c5530345008e0118c2f004600d40128051051e31042a7800b009a55b461f81230295013609a8c45009a30dc2ce891e826b16b4379924c80a30e0c0c08c15188231141b09495122a251c3aa8c38804b008c0128051030a0a3c2da8135067a07163f78c38826b214c09a418580a20e0c0c0405180a20a3c622854f06c21ea43be95750b36371a028c18500a231120c2cd910b3e0612028c361067601440cfc59f188506166c881ad1b25009601a8c41004700d4011820518ae0614147955f189a1674bf1897323de0094ae78c5a830b008c102835d0706061404685b5033e305c0e28c4c833f067c1024185830a00a2102c02306ba00d4102828f040e084c4bf888305363162103ce11160243d435a84b909865a647004205806a008c62b83831b2a128448a8947040a084c046820704c1084e2da854f131a3162103c029093216bc421420598b2316c2cf81ac83eb1ea4aba41198ba615acb6791c680470464011838310d107862618c92823300d4011835d0706067c014808d0b6a0784be68029070602342a785b52fc6) (ReplayFast.packedGroup 6 0x4a45948c1881c3009c13c802306e216e405189732f3a0642051c30123e638fc636826d19c6345c664400180e216e4a7085af00d600dc13c8023044e5b0c51b8139014629046138cc11986040c47d8343097213240e78c8b23f212044458841107e0afc01786b50ece1a4400095b481475e2c070859f0b72028c26685f30bb630b44b9897523de47e4a57805b0e02308424085531839028e2cf85b90b5e0644a6e897312ea03348fc8e2f00b630b422c85c70586222c1f280a281c316bc0f38ca9199231b42cd836d210a61042f683590e021e8409080cd08b2171cb1594c91c5e028e001837280e300345f8806b001a09e40118bf517ba2ca46cd86e880d75a0c01bc00d006e00a40518e8301b216d4061897512fe47e444180e100d605a40f78875185606dc60f406b806e028c741800d01b2030c4ba91f912e647cc0708e3f01f209b413c802306ee16d417d8d1700d6072c083406b806e028c741800d01b2030c4ba91f912e647cc0708e3f01f20bec1a7826d12b200a413c80230ba6149c0fb817700e215acb1d87a10cb20f3ca4381212b360214909844b00d6321207ccc611832238463640e185962fa206cc02917da32546578c2312c632ca061c5b5005207ca051c0a3017b0034aad40a3806e09e401180a304da0dc41a88130814709e401181a11b36028a032c06503a2481c0da407184da0d14183403784f2008c6cd803680cf00bc4454037801a174c0bf800d04f2008c2e980710ad65b3c05e826d05f63e7414f806704720e844938a9f006d02f603880a3004d01c613c80230ba600fc2b8820d0d3a00fc04f800308b2171c285822723aa40841ca85af29c245f4ade81ff1c5e00c41f294c92372090420080bc807f222c1238480805f171c22c858a803f09b41ef80010541003600687e904f2008c1be80710052039cac2802f0e5e55f412c82570e3a02341a796831d06036400f826d05fa5cdc9a68a9f05a25cc45568008803f0d3c014801f038e00fc25c84b127e20214212403f8052023407080f8805f173c13c80232b0a039c0388029001a0df406181f1069a067412a9615029257d404682150e520afc2da879105463a0c2ed897312fe47bc4418033071a00bc19e80cb007e0e2a083cc2d193e25c466440f9afc22fe460997d1180103862da85db12fe220c4b991ef006655dcbe88c6e81b330ac60d8083185901c613c80232ca601c2062c3fb236d01c613c802306fa0d3c0bc94e1018607c406482892bea01c408d95ad046603aa061c17904c902f6810915b2372075459640ab857e094a035d7df2f6100fe1ad8c6e806704d4640400f8a8e1534642400d8ba609e4011803f069e55f4006850b044e15acb678f9d01460aac13683df047a07dc11c823b22b642848ed806b0cae06ec46388c91142225cac2815f04f204ec1c983cf0066432c089800f01b1028e28587e10112174c2b596cf23bd022696580c3198d00fe13c802301ce00fa040d4e1091500fe01f800d0a1609e401185d30ad65b3cac28179069e08548e384e507da3e741be822727de0cbc136826f020e03e49ed89b922b645f481091b903aa4c5a01fc279004600340bc850b069e118c1be85d304ca07f40f8955f01920a242b596cf00e23e74850904f227208949f780f9014600fc378930922fa02f417c91dc80cf09b41a2823d0c5900360bc827900460234014837d00ce53840e98e2f0019008e0558023003a005c0408089018a5a0c18085b50a16078c1b7825b02d603844b982a7195632a4610834310a105ae12d85d32d062fd45ee843917d211640b541e3827a0a9c4b991f323de1e9c5f1943b17ed031600b801d004602ac062808083bb151c64941b18b6a327c02683971859046671f8c68818b0224b4181f517e22fd41148bf681133f9c2da850b2d0602243d391f312e60a9c0c8979d08523292044c3750a16338c0a3830117e22f8c26696a717b643e40d890e9229e0ac48b2850b0ba62fac2a3915b101a15a421f8150810302ac011801d002e022404081e50a1604640f18bf317ea03145fb41198e5e0bec13685d3105a60542b596cf22fa096c54f829f2996140ca468925209e1ab48d0874d0e9e54c404a91d5023244e432481dd125507960f281f581c225cc1538ca52daa32aa0f9c5d92fc604b4aca8c9a83df070c64c41918bb217742cf81e681c347ccb1e4089802e007401180ab010207bc0708973011104f60578bea8113142c3f08089032103868f991ef0f4e04f45fb40898a16051c1a285d3302a16c4281856b2d9e2134a5b90fb23be46843c5851701c246e41ed86630112494c8ea90210c9e5eaa0f7c1e50f4e47cc4b982a7015d079e2668cc083cb2fc45f98bf7099a153cc0796a8810302ac7f38017004602ac198801d010206444b991f30f4e2fc45f98bf517d62fa42668468810302ac011801d002e231404081e38f4e47cc4b98191854e16d428596cf0bb2167c65440818b6a2fc45f98bf5099a153c2cf8b290bba2f744ba828912a202045f5416b82d653842d7834504da0c0454f972b102a0644248849309be1d442b494e3104905ae13683012c9a0dbc1a282892c9e05ac40a41d7905e173425a41a98b362faa0c2c59d017d060604c8ca482d3174c63d8c1b18fe167c02d89d3128e0e8c2ec414198c2596464f40af98c65964655408f994a))) (q (ReplayFast.packedGroup 6 0x52c1758c1080a3014490e4105820a019454e80a6823f2ca460d4057870220bc1a98289019207c4938811f00ae089435a86f10dbe1cec0cc95d8820b0164053808d2b9e16d413c956d0292059c0828181027a2ca46ce418180b2573c63f41058b5e075c1c0882f06a60a24064810509e647143b192812ca9059e639891b18fd04c6014808d054e176c2618e3a817b166c26683390b6a151c15384e91072052c4ba831706320c6c0c088df12a204c448387210406141422880bc82ab557c13040f38166031c06080f301e9019605395cf00c9050e3b388cd08ed01ae3b3880480cb01ac03281f3051d019603580651886331402c8c7f05da0a3c2a7814b04ae3302032c06b00b231fc6628339051e5e6c032406b80d60164053814318fa30a4ae08c9b02aa38a4620415580b231f42cf835d062a56fa0a1c06b297a2754441814305da0e320a1c06b297a24d401380291392029c1a0882904f2016441785d3183638a40a291b30286597c2b8830502aa3d3a053c0592ab501ae0dc805918fe3314176838d121e24548fc8947014e310c714802903765f8c03540a780b231fc66282ed071a243c8fc81b906720d7405380290376059c03540a780b231fc66282ed071a244443f8381105e075401381452c4a32a410680a683ab016463f8cc505da0e3448a89472f365f8a0dccbf5198a016463f83d30b7224544a389931951050e61981f718b9048e0008c59182e31540a18be080b3366c02c41158b3e17cc2ed8115185103de0ca81a122661a7421e913880b30cc402c405b8002305c62689e917c101660bc80591fce002c0c485b500b6007461f8bdf1886167c26685db03aa25cc8f98e3f19c630c202dc059001606240118fe700b603dc21480d781ae2f8202dcfe71982016c5fa40f783c6315202cc17900b1016ebcd80dc80b301641ba827f0c3a338c51b87e900023f9c0fd805b182e31645f08c5518a203dc623405b828e5284380805b17ea2fb406bc13d17d5016e7f381f500b610a4613405b868220a41b485b9029a3f9c1ba81ed02461b1402d892f293a27244e888e92d7250c4440823101ae06e439c41fb987e2f7c6218c311876305407bc0f700b5048e657812318d107d61b48c2b196631b40f6833f02523cac0914059a9421c047f3837506920164000820503e9016638f85cd000220bc8d9802908b216bcade80590bde07ec43e815c840b009c0ea8205126a32fc2148bf283eb007460b81f517c1081661581f517e900f600281950d6a02cc24384890c1644cc46e84c923e6322ca5980610d1a0f6c066803d089100d638b85d318e631d405d803518e21364bb296b6816b16d405a41a5a5da06940ae41f783da50c20fac7a701aa0da40b24123829a048a0f9c13d126a329a0f7c1e31981079e62a868118b107963408c6883c704f4652404d809a48720edcc75027a31fa061c00101860a94be3404198e630cc0208c7a83ab30ec62189351881036664980d9193902261828155011258ca0b1c79f02c65c82032c35d02cd00362a3800c807300e403240b18b3602c200dc3530035074e10a800683a300a464a41af8a8a06ba03bc72900ed073ea62875e8397083473f41c7af9a001a0ddce83000d008e13c8022836f0ddc43d41b58b9a10c20d8c5a308f5069eaaf84fc834319ec0ca9140833b47ccac383cd0a2e0b0c0c4416f899a154c0b741918176182a0c0c27d04f60922030c34b000a590442786db0d1a01820bbc19505de4472009c703002505be049867d083105260a48e4082d716e4594888511f5059e2da816682d316d42ce95952fc634720b3c54f1599058e08c890c829304f472941418d4a1c2c46d89a2827b2084153413ba85a495209cc5af03ae13b42e6882f08b256f43e2847d2c5504d63bd979e82631d9c13e816715b9044e4ed88af12ea044c2ec412384d20c7c71f411b876a01f498a405d86da017208cd1f323de044e45b9586820f06540d3410391be59d4a4640f9a8760e3c44640e18c7601fa06cc547164502f635a80b30245018e1a180628147028ca4d40a58b8e05bca6440a3b02e1cfa047c1b308ed01c603881631ff101c60388e33223901c60ed85e1228100362cd82a709d24f12000c00d0ba605fc000827904aa008a035cc9519662384611405da8c655d4a6e968b041501360268cb4808f04ac6474001800209e40118259017900de0a685d912e647cc4ba836d28c655d4a599587030e1a8c32987af0a2624f428080a508ad007e2e9841680131c742404001801a01ac000801f01b200dc0048bf1030231ea004c00d00d6000400f803701b216d47418029001205a41af833d3036011a01bc0d90b6a3a0c6608bf5185631fc64e833b06be1304873401f80d60004006801f19322fc46138cc10b7208544b8401f84f2008c6cd803700d6000400680d90b6a002400f827900460dc418081b12cb201741368d1712e60a9c047405d8b6a05044988c18803f16d413c802306e2327405186d680132fa45fa893117b90006006955b00e201ac01b8001004e03840048c27194a0d0c52082a700ba25cc66191f319c60462004c03700d601c400080e1004e53840068279004603e413c802306e20c042dc834f001a09b4671934d05a2248400f881503ee1e84004948702424bdc5948c2c81f3167c07c8d9b027a5e2c50e40f98b72) (q (ReplayFast.packedGroup 6 0x76c62440258672305a011c255002d00762e3964b01ca009200bc023187200740bc859b004600740058c45008a005c619805b004e00a44cd81351885016e00e8017004630cc19c800b188a0d842cd85b7161d01662db836114b501160228023003a30fc0bc8023003a133400b8c33012205d2022c02300b1010626a85cf27920f94012c45d09aa16bc22c86d12b7a0f8c2cb846d09da038a011c01d02f200941b585b7003a005c02080230b3e0d041d38045004e016c25083e1121a07a4bcf84b9099247bc2a2877b0736321202dc5b718ea31eca3f878509aa27242a2839f3001011600e8017004604f4012859f074e0104652976d04b9008e020801d004a0dac2db80170046009c02283390bbe1284486891523de251c42e8701090201344cd8ca90162323a026cca50162322a022cc7f18ea266c2cd83a718f5008e2858041003a00942db801700460ce42ef84a1122a251c1538ca5133632a2011c5d318fe0e8c4cd802280830074012836b0b6e005c014808d008204f4014808d008a31d2020c01d002e0094020804c80a331cc0c28c7c809b00a4046836b0b6e071c0228c7f18e604c40478c1a808b071c19c805107c1010600e8041004a005c0e385b7129631fc64e84c307c1010601285b7003a005c02081d30672177c1f0859d1931009600e8017004a0d040058cab28fe27540bc888309423202012c045003a005c0058025199232ac1ae8339105a266c2cd84a1198624542668a5b128e177405a8047828a0af2022c00b0052009c2da84eb003a005c012833906ba002c026402582be002c91e402398f6042c63a401d803a2f7c00e8025008e0dac034804501ba16bc01180270b3e029c00e80250256016c0e2818a81d32f845f5812b038a1e12053c59f003a0094b8f80a68047011400e802301ad03765f494bb17b9030e2a78bf2814f1354a31870101b9016e26a80dc808b009400e804700b60114aad405b80d22fa402d8bf517ba19ac047c1ed01760cfc081897480d301a4bb68be90cd625fc441829b04b62f92034c94b17e9011e00e80a6803f16e4089401d803e009404780c3008e30e400e84630e5e014c0138c4328fe065c4e44047804a007c061836d011e16bc2dc87a7116a278442e87010046011c03480271952167c44284b901bb11642e386d12eb203a2034c0d528921e843d388b513c2142ca1d8ca90b3e22c4b728c750a8a5b3c00782c718c5011e3d388b513c247cc4b988af23f20db42dc82a70bf602c40138069008e51fc0e440c380163114047800b0f4e47cc4b98cab0b72002c15385fb004e1f0c09582bc811f00a40c4808f020a0072047c02901ba0622034c5450526083200fc069003e0092034c0290b7205340128027038e030c415836d017e037461b8c3913fa3104261866b0a8e13a4080948d210a55cc1ac851512ea140432486b50d4a1ebc03480cf024a25044a8831d011d03760e3876b03ba5b92061c00b193e1dac6224025804a2fc401280a717be06a41d340a780162fda012c001014e009461f405386da20ac2dc814d0b36151c274957529ba518c28087b3019e0502012c0c3014e009406e813f031216e400e836d033e296c61983490b5e13342ed897323e6561c4bc8881210a1c0c3808359019e033423184590b8e0b3c16194c90006063c89595bd0b2e014c236890502ba221c8e293912caa1ad41ca873f234245f455e9020827f009406e80c3014e0244266836d0b72176cab98359210a25cc3d0870123e6561c09080cd0ba6009c0bf80e18b5a20b422c85c709021cd4a6485972b7a0cdc0c1800508da0384b2a40dd814e007401280dd020b30e409e8c4281bb557c12f40c380b2029e05396d50186166c65240c3814e221425c96e50a8a1e9c45a89e12daa47cc4b983690b7207340ef839b195d029e053800b1985029e06e859b001632aa01bc3410b3e058a012c5b9029a00a4012801d0d3e029c41488350b3e0d040c485db12e625d48fc883f10821de43b780c306da55cc8428119030e194c35180371302246c4e640c3803a002c6e2891b1bad029e02c8c370052009c335897323e6561c34f836d0b3a0d6406780d3210a55cc329882b0b7205343d78119024a144c2808453188627f41ab85b1109a30e43b381b3001901660058c44804b1dac01296d5193100963b58c9f0017029c012800b2afa005a012c001001631540618105004a002c02c80d11c52048a02cc02500b2174cb0b40c3804a030c005813f1c522f82068cc1711ce3132061c02501a20164014808d020a002c626859d018504fe0af80a6820b01640058c4880cb05a4a258d0280c7167462640258016005c053400b814e55b4053800b020a00942cf806500b2052404681570e02059c0318ca50ef6270cadf8c6906ba04fcac28c3e80c7167c266806282cf167c610877b138656fc60c835d027e561460a41498b6a04f46108b29194904e6014808d0b6a04f40b34025814e573c66080a700ca573c082800b1856239c64e833900b232a40a4808d004a38a46214025894224544a38139004a323a0a4c0a72b9e32a408285470291015e13a827309e5002e053956d014e0a3c2da800b027a059c03281050b3e0ce413c8ca5099a176c3f5897900ae30e20b3cc9312363292005c0a72ada029cae7800b02ce041202bc88100ad059ebce8cc10293) (ReplayFast.packedGroup 6 0x5d460b403589861324bdc8c82803f005c64d859d09865f4412b8c2880370d8400088fd00c602fa006c029004e0014023800103a6003400d859d189a03e4630401b86c216dc00095730f6e31a452d8c46801b074c02380050002003400d81c702e9003600980710002005c00680648037034462a400d86ee0032009c0050706556a006d4cb01fa53b40f8801a800b00144cd8005002e096400280470b6e005c0068257291a040460d86b5006900360238c730cd625d446f8029004e00046248005002e014418b830d04ae306c05d8c01032a080a002c001002e003404881270026315463d8c27000a31a40348c0c800b005c0488c270002315409385b1008e007c0bc94b7000a0bfc5f88c0d0f9606fc01e82d705924d44492401f80d632fc15580170122309c0008c550b6220b46068195003e12e42648c8b08b2163c03384c90002315465f82ef008e0db400b8227004e04b4c0487a9017e15d44ee944900e6234404d401f808e290c013836d000201746524013802e00342d8882d008e16dc266801f00260df40bc8c5d06ce016c0138c750b36176cab9908512f21e84380889d01e611640739585028a01dc492803b28b2418c135405b98ba0d9c3db95730b3631d2009c01f099a00342d880470b6e000402d955b296e001435a8013188e2f8462796590b36017c0134013a9961d9c00080170122049c23180470026009c0308be317ba01a45ed4061899a005c1b880470b6e0db4912870100c101a61ca82e080c3005c00083570b6220b422c85c707c6165ca2c82390dc9017e1f182c4802713340098be317d60d9c3db80fa802713342db882b001605341b69659015e28342cd84e90492151c1ac90850a02044408780d3019e004a02dc4cd008e000402d8c4717c2315c3d580ff3081016e02d955a80bb166c2aa808e803f0034000801f189201740bc8be080bb000400b8091182e133423180470b6e2ff422c805d18ae0bfc0028c4f037e166c57e926880bb0004023836d029a281426685b1105a16dc4158a430cf6009c37585c7189e1c1438185970b36155405184e706b261043608501019e1e8c4ce401f801a007c0bc8001002e024409385b1008e016ca5b82ff000a590436d86090f9606fc0c6823704e601a4030809f00be301c5ed97fd0b360172034c2d706ee4e9c055405b80b6009c0238017012202242668001002e0244093806917e62f6cb8f80f680d3133400080170122049c02385d3014e0654899806909a2072a034c5d30bba01a41e58972814f011c1b684cd00025f6c332808f86b26104842820b019a1e84380812101c1022626685d317ba30a45fc867b0dd61c046108481183a15c404f869d15b5016e2668001002e0244093804700b6133404481952266023c5f980c30342437c034408f899a06548998a43011e25cc268886b1919023e26681952266142c2e981190ade01a2044cc0f14862f6a034c1952271016e5ee8a431851007e00b800d01220992006c0470002005c01481d3004e007c6248c55189a1674335897312f247bc440943b188e05e45f08a4304aa6104a578c57024e305c3d9870305fe1b1cb76800c803f00a401381d30b62011c00b801f193231ec33594b712ea3294a6586b5181a237c3b38249021a249412a80b30c16309a00fc01f0052009c0238069011205e4005803300b631ca044c029004e0d5c2d8882d008e000400b808906e252dca658023058102265f2965918b901a600f804700d201c40bc8c73183619ac05d86c712ea237c3058c0080e3069c00b4069803e074c2d880470b6e000403481272ab60bfca5b81c70d6a045c2ed821b12ea25e435088df11021cfc39d86750c9600345f48bdd03222f6a006c0470b6e071c2ed897512a225044b991f30052009c1ab85b11056005c0a6836d15fa0d64c2081192b0e06f406980cf0f5e049428996d70a0201c460389ef001a3012034c069002d007e014802703a6011c00f8cbf18f6290c035c17917e10196014802703a6011c000800b011205e40329659148631aa032cbe917e6030cbca8be2803f00a401381d3003e05e463e80651382512a032cc0118fa5b7c03594ca803f00a401381d3008e023c00f806517d22fcc5ee89750b3a02fc19f88df0711007e5218c9b1852167436380bb181e007c46f860a811f005c0148027008e023c12a8be4811f005c1b6825500a1011e00b800b011e2fdc05a80472ca6330a023c0a70016011c664859f011e2fdc000801701620a3c0c48c2d073a5d7c09740b1814e133400580471992167c0008c5b0b6a176c4bf88830161011e05a899b001602d40538001105a023c5fb8cc3017a009c06e812f008e052a06ec0bd004e002c00b808f2ebe2fda05ec00b1986005c05a8091185a029c0008c5b017a32aa05ac00b011e2fdc91d800b193e167401480b50986176c4bf88830002316c058c38d05d6304a053c00b247a023e2e9815f02fe16e4047800b1992005c0118c2d1652029a047c15f0ba605fc0058017011e02446168001024e002cc0a8cc3099a000462d8c13032a44cc2688c91013e024c7ee409184aa2002047c00b193e16742dc84c30bb625fc441897511be005c0478c2d10ea320404880a784b2330a048c00b0002316c05d86c70c16304a047c15f00d3174c48e405ba10619aa006c1b3063a050c00640458002)))) (q (q (ReplayFast.packedGroup 6 0x28c057c17b0065028e2a88be681332694a4a407d80fa02648608413218502662068407218d00ae01588350e5e0262015c00701461b9c0158752800b0704002402b8d121a3c05189a12cca1e1c192802a8147028c4d080068133136c04c40a38f0e1e341564099807600dc4cd80068123594c12e408f811e026404880a320150106023802d05de00d2009c5a708b2004a00bc007003a13542d78459002e5a5c2e58003008256f42cb87110e2a13b404e806d015e068a05ac4d5000d005e0038001801e02d40a2882d0002005a05ac459001e15c40e5801d09aa02d437383372db102d6000948281631b8c2ab809c815f0f042c040ab8dda1bd2053c45902365b6204dc6f10135028e04c83f9203d026e1de92ea8133023c048840f07ee4032048c41308220312047c19b2efa10541ff91ae80e701cc05c843b05e502261f283dd0ad9020e294841f2a4901f67e28fc9080a3f2a03bc5a3114501ce05c8073080e0fbc8064073a0020fec8c640718a9659e2014c029000d01ae1af96372b8901a61a1961c80cf014c12c801c80cb116426985c30dfa01f425940638bfa5c8a030c5a72229017e1b480d502ca58f202ec00f008d000600086b280b700045f7405980023092029c001187901460008ca2809b000463c40478002314a022c001195900fe0008c66807b000465e403b800232da01bc001197500d60008cb880670004644402d8002302a014c5632af10096418883300d9001e00080068047129c895401f823a06bc00f815b080e467200fc4132f6d007600088f28037168cc0d40178df63eda009c5c30b2d003e00080da801b0d74a90963c801716f443c40098e3a0072002c8a705ad000600b8001008e0014005800918b2167c0068c49001e095c60b97d109721324625965308b21c747df8c4f17c20264013400f808e0014000800918b2167c0068c49035a002c3978029189a009cae08082801b002c12c80168013002c0028047002e003c009801b0b3e06b40ba84c3099200340c481d10012007cb29800101d1007e1c1828a801b011c00780130036167c0ba84c300161cbc00b801f0046594c002800c8047011c0078013006e006a00fc59f06c216dc00b82271446307ca4a979f1602392c48687790ede1aec3d991ef1302273442e401b808e0d84005872f000a16dc00b822718565254486891523de251c42e866b0e02327400d84b90992323cb2984591f7e2fd401380531951006e00280470b6e5e6c2ed40138016005c12c8012801300246464013800a006c0c480290016005c00984c9001231c2009c0130b3e011c2db85db12ea47e4a3f8c748037002c00b8259003d004e0058005002e096463f400f802e095c005c005008e005c113800f001600f400982df00463304520819280270794636400b800a011c2db802d004a006c02385b7000a00b4012800f0016330463480130992322c0bc8bf12cb2062416788371949004e0028cc1005a309c52080470b6e00d4012400b805a011c2db84cd0016167c59485db12ea47e401d400b808e001400784cd002e16dc016802506e220ac6158c6d067e0d9c134800b031205e45fa814d2f36176c4b98903058607ac9c796888017011c00780050b6e00b4012800b002500b6007802d051e003c0238c7b18d25964035402d851e011c2db801700161334016859f0bb625cc12a91ef006500b61478005001631fc009c44105a5003e00280470002003c1b0803d005a004c48791f900463304a3f8ca4807b00040f3402d851e001401684cd03dd00b60078005008e008c0658cc08047011c1b080050b6e5e6c52d400f800a011c2db8023004a006c0028023001e005c01684cd0992322c01e803f031100f60a48cc0805b011c2db8005004600940168cc11482309c01ac59f02d601aa016c0470b6e00140118025005a0bfc007979b0bb625d48fc8179006a2ca401dd47f184100d602385b7000a5e6c2ed8979126e25cc8f78001002e30ac6548bf5036e5644608810709a206740b78c8e805b011c2db8005004600941a4800f0b5e000408a8cc518560694608839502ed009663f811f18f5008e00b8255051e007e0028044801f00140dd80470b6e074c2ed897523f200a40138001001e011400f80590272330200fcc5918aa2e8c626400f800a011c2db8029004e008c007801b82f2048a007c1bb03a6176c4ba91f911be03640a481c3185600b405d860b1821003600080d717e90016006899b008e16dc00283610002005c0068091002624348f7885d0e0224544a3800f0bb6133402681df0902009a007c001000a011c1b08017001a0244009890d001e0e0c1ab85b1105a20ac2e985790b36313c631833901f209a4013890308b2171c0f5859727ca1b92007c00d1336003a009d495004a0e2a007c005002e0034048804706c216dc000800f097213342648c55184e32946458339292a166c486921d23de15142a3839b004d003e0028017001a02440238001001e006c60b400f800a005c006804706c216dc19c81750716166c4868915194a47bc4a3885d0c521c04009975f0b9e039c013937909a2003a00dc0ff2fa1003600280470002005c0148027001a006c12b81c7003e03e43db8c4d0986386200fcc6101da306200dc047000a00a4013801b001a000400b801f04ae040438b86890f9606fc0e380352fa2) (q (ReplayFast.packedGroup 6 0x2fd45f28bdf06ba214c0068bf303622faa022c03b17ca016c429800d17e602341bf88f917ea42043d08bdb05e226dc5f5403f80b6001c4e789e7007e2d1201dc17d004700b400e40058076001c26985a72af20114002805306ae532c242802280a7213c88a884906a220243ac974c808b015c0228cc10076001c63d817b10e62fc2002d48d2996001c376803b08b2170c2d380050046014c37e927b09e9014e0118847000e1bb4aaf8c27105a00ec06680ad00261c0402b8c7b067601141b0882b0eb60cd415f8267187e07b497193b111da15f44ef885c8047001c416803b2af2134c22c85c30b4e4de4317927b004602ac1ed803b000e55e4015856c800b001c376955f184e20b401d95790a8a011442984d308b2170c2d3801324f6139c08480ab014e03340b98bf1296622cc47680530c5e0f3428f83db24fa32bc2b6841b000a31a2029c0cd00ae31ec02283610e0209449718c3e808b001c22c803b0b86015c2d3804300a601149cc842706421c9492580ef0c3d0116003803b0086015c0298059105e004c26987690a8a1e84290817b0089016626985a7255205640b0820080af05f401d405380ae014c5f84057998231ec1af8853001a32fc0d88ca480a705ec01d403f800e00fc2d380f6807f05f41314039800e00fc26e803908b255e414480c90b1e026c928931f0c5e1bf44a7805c807f00fc0034039800e557cabc84d307a2010c00385670ac2062401c80cd00a62fc4b688cbe80a7014c5f98bf517d6025c4b54053a88e02dca24403989a6170c2d386ff00ca107c88a4017850200e2006c043001a366c00b404598d22fc46578acf1949005e0038955002e00fe26983d0802f05f413081cf000d003602b8043002e016c022803f00b2366c02980b9006e0d0c035804d001e003402f9719014901ae7f3801c807f010c02b803f04ae007201fc0072abe00dc00b804500b6014c035837506f6013401f8e3f23e6243414d406bacd2007202bc0570085019e80891b5237617a406191b880af05ecab6801c8087010c5fb817b0079010e02b8cc90086028c616405780ce32040218c2d007a001c19e9785121e47e426996990d6a50dc2d18caa808701fc661806b188a019c6408c1300ae332419d835f007a001c0058cab196a01dc0218cc680ff01ac62280671902015c66486c512ed01ae03381fd04ca00f4003806719020cec2e1800902e2022c65a4057800e015c4cd8cc280af019c640800708b200f426985c301663114416833b06be00ac6639495121a244c8f98959113a220403f808d00d616f4adc8e3f019a048463784b30dfe0f341ab80131956139c2a585190f42015c05d407f807a00ac663800709a6170c2d380d50e521c8c22c8183012a49ec03f80ab2b4d035622c84d30b8612cc24080cd01d203e42ae80f48167019c640833b06be057c01e8007044e03542e184d308b25254005890d011a23a497187012aaa120419b926c815f10b42158fd481271584abc406782fa00f2015c0072abe00ac132817d017101760ff8013015e18ba020d021204e03648084033af060aba016c17d01f601741a08067000e096c0bc85af069201040ae8391016600b402c805b03da065406a820300662374b5c803c8083096c1a4805d04f2001c2d781a502f2019c12c802d00b2016c0ca80d50126137c1ca80f100821a4cbb484e11b7103c683396e101e1024e033817900b60354016805d04b601640ca834904f2001c2d781a504b2027c04984e11f7903c68998fd701e2054c81a4093812600b207dc007302a00da07cc0e9017a1cfa07bd08b0afe04ec0eb40f38cd25faa077d27b015500be205802e81db10340174093812600ba074c4cb005d039e203802e81c7101401740e1882200ba06ec401005d036e1ff802e81b30ff401740d787f600ba069c3f9005d03461fb802e819f0fd401740cb87e600ba063c3f1005d03161f7802e8187105401740c1882600ba05fc40f005d02f633c802e80e30d8403840b18b8e02c205dc377026500a6201802e802f00a400b8436817300ac00e40af89e20afa011c5e50045007e00f844f005d029e08d82bf076901f6017807d2452233a012c6e3013a0094bac40a5807e0b7c023408f889a023c0174073889201cc0174001800e00040299653003900060008227006b05540034001809a003c02380072b9e00ac01e803511fa00040134033829e5c72017c03302fa00bc638409988b2134c2e1872b210218bc25980e52b0100be003803302f600bc0528099191e2f9c4bb86b50d8a134cb4c8c1c805f028c04c802f0e5e0e0c1304099806602640038c8b02f62152052c02f1869028eaaf8006805f00bc6cd8c9081333244017c02f015e2f9a017c02f183a00cc1b09495121a1544003402f805e0264647402f8066001c064802f29c22582017c03302f60cf4051802f1bf233bc12b85bf10f236c2051c0af067200bc6458be704ae16fc43c8c348133001c017899b191500be00380a32abe00bc04c8c1c805f02bcaaf8ce106c2525448788df121a23a48f7833b0e5e00cc2d3800310a60e0c2e184d3002600bc67480ef019a0cdc053402f88b20d5c00183372f1a123435a86ed0166031c060820903d602e462f943b011a00bcade80a508d902e61bb8335131e09cc1c380aa81330d8404c80328147323cb90890d0066) (ReplayFast.packedGroup 6 0xc60459698802b002434e400d802a13b404b80ef001a440c04580d2801b025c006845901165e3403980b10d3900b66549721121a02ec0034009805a02d404a871d008a001c0b8845d08b2037c0728009004a163c20f83db006203fc011809c808b02540598006801f003c600402d805a5db4003402d805a097200cc019002a5dda020cc7f0d8a306a01fc05503c100ce02880c6804720c42788012802f014402681d6801f005c0034003813e008c01f802300060104007800d00d61a74003866300a2018422c8741006601e2020c023000e003434e80510e9a440c9ef4003800e008c006856d01a6000c07c402381f6034402280230082013c8e680e1204d013e06180bf2039010606880450046014c81040238046028c02f805120f9008e0568022804b00342b64017802e022c0288041004a016402786452a5e41049ef40598082016401d826280b30354064805900a21d0c3a39557205e3f52012c39504ba5db41314017815a003402c808b08b202540288089002e03fca06804f043e00941ed80af072a4e8481f8309061602741bb8171106208e40548080804b014422c808b00b202b40068089002e03fca06821f009e02542b691090d920f8c01293a0802f00349ab841f010615b400b913722561b24196839501b5016602c905f010e022c04a8a9925d208fc81e40598192093c06a4057801a0362027c0ff044600f2010d581004250b2024c8c300f900ae006802a808f0d7c1e1402b815a001a006c03f001a205c40888190122026c3f4802b0e5e013c02d927d013e011c031804900ea016402b80c101da45440ec806e80af015c80e40498c46188402480c1232d01be3268683256a01ba031c04f001a206403191a480eb024401f800d1032005a031c00d1032024404f8063001a2064033c03f2399016e0068819009e024401f805a80af038c02b406581ee0f12031c0e70109015e80380c1234900ae01f800d1032024404d802b0076001c1e880030026098402b80fd0081015e0fc806309e60064010947701de0fac9c180ce8057003440b94ca801b00fc006881329960034003804f01fe026c048802b007a087c55b402b88b2025403c80d4801b024400b804f00ca024402c800d0076026c046807324fa001c015807f0006019c6008c1117b604a441e8bff17f60b5c02b87c104e613cc00940678122026c027806500e649f40a8806680cb001c032807b00ea0322032c0912706013c00380512819016e032805a810b038c813404f800e00fc0428091018a034c027802e818b024404293412202015419b828901aa2adc0524085813602441e28085002a51dc00180f6810b026c04883c500a20fac9d586090bfa02dc3fd895e80fb028c04b805e802f005c9ee80d30a565fac07983c50bfa02dc1e48019274d019608080c501c646ea02dd19b0196473200bd09300e614ac0798017000e05b405b401780e64c04084852b2fd617f493e808501e601942b6814707424b6ca9a8817055606ac03e805b000e025422c940d0026555411380d71e7e3b248998f871f16189400b40d781ae3b340718ec481af03040738f6680cb01cc98081090a565fac2fe93af010a15b496d881d064e004c003405980b2019407680c121dd034e06e80f501a6035c81340dda39a46d406e901c81a7034c07a4101a336463c06991a48197032c8da40ff80a2022c88a40fd8116018422c8051225603da07dc08b000d03e628f801281ef02940098055079218042fe858d09e503d68dd80c12021036e18581370611034607a80db2022034480e40db81c2036c8da40f5a38e408406b91b8819f033c8dd918f01da4042067c0cf0196037480340cfa04e033c8d24093812a017a02ccfd11f9e038c7e94049a0460164801401d803a012400e802fa066032200ec02f003a00bc0498fff018a402a078c7a90085024e01780d701ce462a000c093000100a6014800080c30184000405d80ba000204cc0990001004e009800081df258400040d98e6e000206ac62f0001032637e8000818f1a6c00040bb8aa2000205cc769000102deac680008167562c00040adaaf20002052d5670001028e2e080008137158c00040978ac2000204ac5c3000102462b380008117134c000405f8bd6000202dc5e5000101462d38000809b13c41104047808e013480d80e32049013607680e72395011e8d1900501824662020c00109a6170c37f82470c5d00e601c8000807f17a4000403da4da000201bc001011e12e4020403388b2171c0124023a4520054a0d40018046000402d402380462592014d56703ae134c22c926d12c207e430a809925a600cc3fd401d81c203440148ffa801f017c01f4001803a05e40078047009a05fc01e8001006d00f6028808b007a1dec2d1979e81173f9cae5407f800e01fc0bd80072eda007203fc1790122099203bc4d1000d00fe01f919a805f00bc8c88ffd01b64622017c077005e033c8d64077a012031c809406b8a4a4daa033c06b00ce039c0718ff280d745a47f880ed22ed019e7f680c122d5019687b80e721e1017e02f80c501ae401a02fd01101ce463a02cc0e301da406202bc37724fa52c496e4053a3aa03048e34045808a46848e380e720410116022919b01c2401a022c029005e4072020c04100ce036c06e91d4807f407406791b4806b00ec01f8045006a))) (q (ReplayFast.packedGroup 4 0x13435a86f109ce08041b28c3118ba25dc63640118076057c03b8049004e57f4015800b000e00ec0af804300225b4405d80cd1392032400e83cd009e00b2007c02b0029003600580e9017a019c8ea400b80fe00ac003800b001e0e0c0068011905a004c22c808b00a2532ca46863b003e1e6c01080ab29c2000c02d83db09e60164845400d905a004c22c808b00a2532c00080b9291a18ec00f80250db6005c279400b8032002c004802b198a003c0158047000e001419e9785121a02ec6d5801b1d49002e00c800f070600ac0038001011a33142de80070056003c19e967b0016033405b872b188100064178001001a0042004c0090071008600480a6803f025493d40058012001200ecc7f0082306c0348c74801f00ec007401980562fca00bc023002e01b41ed80d48023022c0178011113e00f4050801c80230024028808b00ae004434e808e8023002404580b900a2015c34e801f26de51dc02680190a62008427683e3002203ac014402f801220bc07f80a5220601540178037009a019404c84ef07ca00fc0258260805f029405080a501fe0154017400d804a022c22c8051009a44aca6684ed0132014cb11800d259d016e000800280b301740644053811606d200cc3bf0031013e2dd8070804314bc010404d80a2075a022c0771f7d) (q (ReplayFast.packedGroup 2 0x2f94001800b00121c0400380430116116406a8005079a01145f6804f17d50026004800300860034a4a9721000e2f74aaf8bf480130024006c3610085002648691ef10b2010a002c005000e01440494005801e00142a2800c80070014001800b000e00ec03b815f009200cc01385450022557c00480311b36) (ReplayFast.packedGroup 1 0x3f80030076001400380010069001607d803b000a0024024808c8013002c07880030076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39877 : (runProg 6 (evenMask 217) (s39877,get4 s39877 0) p39877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h78 h80 h84 h88 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3075 u64 64),Z6842,(R u1 Z3 1)⟩,⟨Z1114,(R (R Z4067 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1828,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z5622,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3335,Z7103,(R u65 Z127 65)⟩,⟨Z1327,Z4238,Z1327,Z1327⟩,⟨Z1960,(R (R Z5011 u12 12) u76 76),Z1960,Z1960⟩,⟨Z2649,(R Z5798 u106 106),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z434 65),Z3587,Z7491,(R u65 Z434 65)⟩,⟨Z1452,Z4454,Z1452,Z1452⟩,⟨Z2154,Z5279,Z2154,Z2154⟩,⟨Z2787,Z6172,Z2787,Z2787⟩⟩,⟨⟨Z830,Z3765,(R (R Z7726 u64 64) u128 128),Z830⟩,⟨(R u93 Z1595 93),(R Z4651 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2312 45),(R Z5407 u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2969,Z6596,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3102,(R (R Z6868 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1139,(R (R Z4084 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1847,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z5667,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3413,(R (R Z7157 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1355,(R Z4277 u84 84),Z1355,Z1355⟩,⟨(R u103 Z2011 103),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2681,(R Z5848 u106 106),Z2681,Z2681⟩⟩,⟨⟨Z512,Z3637,Z7524,Z512⟩,⟨(R u93 Z1484 93),Z4510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2218,Z5310,Z2218,Z2218⟩,⟨Z2828,Z6268,Z2828,Z2828⟩⟩,⟨⟨Z927,Z3823,(R (R Z7753 u64 64) u128 128),Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4680,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2334 45),(R Z5466 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2999,Z6660,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3182 u64 64),Z6956,(R u1 Z42 1)⟩,⟨(R u88 Z1181 88),(R (R Z4105 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1863,(R (R Z4976 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z5734 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3495,Z7249,(R u78 Z282 78)⟩,⟨Z1395,Z4327,Z1395,Z1395⟩,⟨Z2044,(R (R Z5052 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2747,Z5980,Z2747,Z2747⟩⟩,⟨⟨Z558,Z3672,(R (R Z7556 u64 64) u128 128),Z558⟩,⟨(R u29 Z1507 29),Z4548,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2240,(R Z5341 u84 84),Z2240,Z2240⟩,⟨Z2867,Z6424,Z2867,Z2867⟩⟩,⟨⟨Z981,Z3863,Z7797,Z981⟩,⟨Z1757,Z4711,Z1757,Z1757⟩,⟨(R u109 Z2409 109),Z5540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3029,Z6742,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3258 u128 128),Z7060,(R u1 Z89 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4196,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4993 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2603 113),(R Z5770 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z3530,Z7318,Z343⟩,⟨Z1415,Z4386,Z1415,Z1415⟩,⟨Z2070,Z5212,Z2070,Z2070⟩,⟨Z2771,Z6060,Z2771,Z2771⟩⟩,⟨⟨Z741,Z3724,(R (R Z7629 u64 64) u128 128),Z741⟩,⟨(R u29 Z1557 29),(R Z4594 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2273,(R Z5378 u84 84),Z2273,Z2273⟩,⟨(R u113 Z2934 113),Z6536,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1009,Z3885,(R (R Z7841 u64 64) u128 128),Z1009⟩,⟨Z1800,(R (R Z4924 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u80 Z2468 80),Z5595,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3048,Z6808,Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3081,Z6848,(R u1 Z9 1)⟩,⟨(R Z1119 u24 24),(R (R Z4071 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1832,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2512 113),(R Z5636 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z139,Z3352,Z7120,Z139⟩,⟨Z1332,Z4246,Z1332,Z1332⟩,⟨Z1969,(R (R Z5016 u12 12) u76 76),Z1969,Z1969⟩,⟨Z2659,Z5803,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z447 65),Z3595,Z7496,(R u65 Z447 65)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4464,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2159,(R Z5296 u106 106),Z2159,Z2159⟩,⟨Z2809,Z6196,Z2809,Z2809⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3774,Z7733,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4660 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2316 109),(R Z5412 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2976,Z6616,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 (R u29 Z3115 29) 45),(R (R Z6877 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1160,(R (R Z4088 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1851,(R (R Z4963 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u49 Z2528 49),Z5675,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3427,Z7174,(R u65 Z221 65)⟩,⟨Z1359,(R Z4290 u84 84),Z1359,Z1359⟩,⟨(R u103 Z2021 103),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2708 113),Z5853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,Z3644,(R (R Z7530 u64 64) u128 128),Z531⟩,⟨(R u93 Z1489 93),Z4520,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2223,(R Z5318 u84 84),Z2223,Z2223⟩,⟨(R u103 Z2832 103),Z6288,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z932 u84 84),Z3827,(R (R Z7765 u64 64) u128 128),(R Z932 u84 84)⟩,⟨Z1712,Z4688,Z1712,Z1712⟩,⟨(R u109 Z2358 109),Z5499,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3005,Z6676,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3205 u128 128),(R (R Z7000 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1186,(R (R Z4110 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1867,(R (R Z4980 u12 12) u76 76),Z1867,Z1867⟩,⟨Z2575,Z5739,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z293 78),Z3501,(R (R Z7271 u64 64) u128 128),(R u78 Z293 78)⟩,⟨Z1402,Z4346,Z1402,Z1402⟩,⟨(R u8 Z2048 8),(R (R Z5056 u12 12) u76 76),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2751,Z6000,Z2751,Z2751⟩⟩,⟨⟨(R Z562 u76 76),Z3679,(R (R Z7566 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z4564 u106 106),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2244,(R Z5357 u84 84),Z2244,Z2244⟩,⟨(R u88 Z2876 88),(R (R Z6448 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z985 u84 84),Z3873,Z7803,(R Z985 u84 84)⟩,⟨(R Z1762 u106 106),Z4716,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 Z2420 109),(R Z5571 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3033,Z6756,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3263,Z7085,(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z4210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1930,(R (R Z4998 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2613 113),Z5775,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3536,(R (R Z7331 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1422,Z4399,Z1422,Z1422⟩,⟨(R u45 Z2084 45),Z5225,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,Z6080,Z2775,Z2775⟩⟩,⟨⟨(R Z748 u16 16),Z3735,Z7689,(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z4600,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5383 u84 84) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2947,Z6552,Z2947,Z2947⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4054 u12 12) u76 76),(R (R Z7851 u64 64) u128 128),(R Z1015 u24 24)⟩,⟨Z1811,(R (R Z4928 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u80 Z2479 80),(R Z5601 u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3052,Z6815,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3088,(R (R Z6855 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u88 Z1125 88),(R (R Z4075 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1836,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1836,Z1836⟩,⟨(R u113 Z2516 113),Z5650,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z153 8),Z3366,(R (R Z7136 u64 64) u128 128),(R u8 Z153 8)⟩,⟨Z1343,(R Z4253 u84 84),Z1343,Z1343⟩,⟨Z1974,(R (R Z5020 u12 12) u76 76),Z1974,Z1974⟩,⟨Z2668,Z5808,Z2668,Z2668⟩⟩,⟨⟨Z479,Z3616,Z7515,Z479⟩,⟨(R u29 Z1471 29),Z4475,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2199,Z5300,Z2199,Z2199⟩,⟨(R u103 Z2816 103),Z6216,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3797,Z7741,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4668 u106 106),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2322 109),Z5429,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2987,Z6632,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u93 Z3150 93) 109),Z6918,(R u65 Z34 65)⟩,⟨(R Z1170 u24 24),(R (R Z4097 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1855,(R (R Z4967 u12 12) u76 76),Z1855,Z1855⟩,⟨(R u49 Z2532 49),Z5701,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3463,Z7206,(R Z244 u77 77)⟩,⟨Z1370,(R Z4300 u84 84),Z1370,Z1370⟩,⟨(R u103 Z2026 103),(R (R Z5044 u12 12) u76 76),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2720 113),Z5866,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3651,(R (R Z7538 u64 64) u128 128),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),Z4531,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2230,(R Z5330 u84 84),Z2230,Z2230⟩,⟨Z2841,Z6373,Z2841,Z2841⟩⟩,⟨⟨Z941,Z3845,Z7771,Z941⟩,⟨Z1732,Z4698,Z1732,Z1732⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5511,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3012,Z6696,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3209,(R (R Z7026 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1194,(R (R Z4114 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1871,(R (R Z4985 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2579 49),Z5747,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3510,Z7307,(R u8 Z303 8)⟩,⟨Z1407,Z4362,Z1407,Z1407⟩,⟨(R u103 Z2057 103),(R Z5199 u84 84),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2757,Z6016,Z2757,Z2757⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3708,Z7589,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1533 93),Z4576,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2250,(R Z5362 u84 84),Z2250,Z2250⟩,⟨(R u88 Z2885 88),Z6508,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z992,Z3877,(R (R Z7816 u64 64) u128 128),Z992⟩,⟨(R Z1787 u39 39),Z4724,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2424 109),Z5577,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3038,Z6771,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3320,Z7089,(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z4220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1937,(R (R Z5002 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2617 113),Z5783,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3564,Z7356,(R u8 Z366 8)⟩,⟨Z1431,Z4416,Z1431,Z1431⟩,⟨(R u109 Z2128 109),Z5242,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2779,Z6120,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z757 80),Z3756,Z7702,(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),Z4606,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5388 u84 84),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2958,(R (R Z6565 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R (R Z4933 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2492 49),Z5607,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3060,Z6831,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3098,Z6860,(R u65 Z21 65)⟩,⟨(R u88 Z1132 88),(R (R Z4079 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1843,(R (R Z4954 u12 12) u76 76),Z1843,Z1843⟩,⟨(R u113 Z2520 113),Z5659,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3392,Z7146,(R (R Z189 u72 72) u76 76)⟩,⟨Z1350,(R Z4273 u84 84),Z1350,Z1350⟩,⟨(R u103 Z2007 103),(R (R Z5025 u12 12) u76 76),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2677 u84 84),(R Z5840 u106 106),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3620,Z7519,(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1475 29),Z4496,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2210,Z5304,Z2210,Z2210⟩,⟨(R u103 Z2821 103),(R (R Z6232 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z906,Z3813,Z7746,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2329,(R Z5436 u106 106),Z2329,Z2329⟩,⟨(R Z2995 u106 106),Z6648,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3176,Z6950,(R u1 Z38 1)⟩,⟨(R u88 Z1177 88),(R (R Z4101 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1859,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z5715,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3488,(R (R Z7214 u64 64) u128 128),(R u8 Z260 8)⟩,⟨Z1383,(R Z4310 u84 84),Z1383,Z1383⟩,⟨Z2030,(R (R Z5048 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2742,Z5956,Z2742,Z2742⟩⟩,⟨⟨Z554,Z3661,(R (R Z7551 u64 64) u128 128),Z554⟩,⟨(R u29 Z1501 29),Z4540,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2236,(R Z5336 u84 84),Z2236,Z2236⟩,⟨(R (R Z2862 u24 24) u64 64),Z6408,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z960,Z3855,(R (R Z7781 u64 64) u128 128),Z960⟩,⟨Z1736,Z4707,Z1736,Z1736⟩,⟨(R u45 Z2386 45),Z5527,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3021,(R (R Z6712 u64 64) u128 128),Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3233 u64 64),Z7045,(R u65 Z70 65)⟩,⟨(R u88 Z1236 88),(R (R Z4119 u12 12) u76 76),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4989 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),Z5757,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3521,Z7314,(R Z326 u39 39)⟩,⟨Z1411,Z4374,Z1411,Z1411⟩,⟨(R u103 Z2062 103),(R Z5204 u84 84),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2764,Z6032,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3716,(R (R Z7611 u64 64) u128 128),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1553,Z4583,Z1553,Z1553⟩,⟨Z2259,(R Z5373 u84 84),Z2259,Z2259⟩,⟨(R u113 Z2921 113),Z6524,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z999,Z3881,(R (R Z7826 u64 64) u128 128),Z999⟩,⟨(R u103 Z1796 103),Z4732,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5585,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3044,Z6796,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,Z7099,(R u65 Z117 65)⟩,⟨Z1307,Z4231,Z1307,Z1307⟩,⟨Z1948,(R (R Z5007 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2645,Z5787,Z2645,Z2645⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3575,(R (R Z7376 u64 64) u128 128),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R Z1439 u12 12),(R Z4442 u106 106),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2150,Z5254,Z2150,Z2150⟩,⟨Z2783,Z6152,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3761,Z7710,(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1591 93),Z4616,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2301 45),(R (R Z5401 u84 84) u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2964,Z6580,Z2964,Z2964⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4063 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1824,Z1824⟩,⟨(R u49 Z2502 49),Z5613,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3067,(R (R Z6838 u64 64) u128 128),Z3067,Z3067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3077 u64 64),Z6845,(R u1 Z5 1)⟩,⟨(R Z1116 u24 24),(R (R Z4068 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1829,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1829,Z1829⟩,⟨(R u113 Z2509 113),(R Z5633 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3339,Z7104,(R u65 Z128 65)⟩,⟨Z1328,Z4239,Z1328,Z1328⟩,⟨Z1962,(R (R Z5012 u12 12) u76 76),Z1962,Z1962⟩,⟨Z2650,(R Z5800 u106 106),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z440 65),Z3589,Z7492,(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4456,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2156,Z5282,Z2156,Z2156⟩,⟨Z2789,Z6180,Z2789,Z2789⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3767,(R (R Z7729 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z4652 u106 106),Z1606,Z1606⟩,⟨(R u109 Z2313 109),(R Z5408 u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2970,(R (R Z6597 u64 64) u128 128),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3103 u128 128),Z6871,(R u65 Z26 65)⟩,⟨Z1140,(R (R Z4085 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1848,(R (R Z4960 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u49 Z2525 49),Z5669,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3417,(R (R Z7162 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1356,(R Z4278 u84 84),Z1356,Z1356⟩,⟨(R u103 Z2012 103),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2682 49),(R Z5849 u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z524,Z3639,Z7525,Z524⟩,⟨(R u93 Z1485 93),Z4516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2219,Z5311,Z2219,Z2219⟩,⟨(R u103 Z2829 103),Z6272,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z929,Z3824,Z7757,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4684,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2335 45),Z5476,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3000,Z6664,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3183,(R (R Z6958 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u88 Z1182 88),(R (R Z4106 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1864,(R (R Z4977 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R Z5735 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z283,Z3496,Z7251,Z283⟩,⟨Z1396,Z4332,Z1396,Z1396⟩,⟨(R u8 Z2045 8),(R (R Z5053 u12 12) u76 76),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2748,Z5988,Z2748,Z2748⟩⟩,⟨⟨(R Z559 u76 76),Z3674,(R (R Z7560 u64 64) u128 128),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z4550,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2241,(R Z5342 u84 84),Z2241,Z2241⟩,⟨(R u88 Z2870 88),Z6428,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z982,Z3864,Z7800,Z982⟩,⟨(R Z1759 u106 106),Z4712,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5555,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3030,(R (R Z6747 u64 64) u128 128),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3259 u128 128),(R (R Z7067 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4198,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1924,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R Z5771 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3531,(R (R Z7319 u64 64) u128 128),(R u103 Z344 103)⟩,⟨Z1417,Z4388,Z1417,Z1417⟩,⟨Z2073,Z5217,Z2073,Z2073⟩,⟨Z2772,Z6068,Z2772,Z2772⟩⟩,⟨⟨Z742,Z3726,(R (R Z7631 u64 64) u128 128),Z742⟩,⟨(R u29 Z1564 29),(R Z4595 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2274,(R Z5379 u84 84),Z2274,Z2274⟩,⟨(R u113 Z2939 113),Z6541,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z1010 u24 24),Z3886,(R (R Z7842 u64 64) u128 128),(R Z1010 u24 24)⟩,⟨(R u103 Z1808 103),(R (R Z4925 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u80 Z2470 80),Z5596,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3049,Z6809,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3082,Z6849,(R u1 Z10 1)⟩,⟨(R Z1121 u24 24),(R (R Z4072 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1833,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z5641,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z141,Z3355,Z7122,Z141⟩,⟨Z1333,Z4248,Z1333,Z1333⟩,⟨Z1971,(R (R Z5017 u12 12) u76 76),Z1971,Z1971⟩,⟨Z2660,Z5804,Z2660,Z2660⟩⟩,⟨⟨(R Z455 u77 77),Z3613,(R (R Z7500 u64 64) u128 128),(R Z455 u77 77)⟩,⟨(R (R Z1465 u76 76) u84 84),Z4466,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2189,(R Z5297 u106 106),Z2189,Z2189⟩,⟨(R Z2810 u39 39),Z6200,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3793,Z7734,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4664 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2318 109),(R Z5413 u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2979,Z6620,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3121 29) 45),(R (R Z6882 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1161,(R (R (R Z4094 u12 12) u76 76) u106 106),Z1161,Z1161⟩,⟨Z1852,(R (R Z4964 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2529 49),(R Z5691 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3428,Z7202,(R u65 Z226 65)⟩,⟨Z1360,(R Z4292 u84 84),Z1360,Z1360⟩,⟨(R u103 Z2022 103),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2713 113),Z5856,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3645,Z7533,(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),(R Z4527 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2224,(R Z5321 u84 84),Z2224,Z2224⟩,⟨(R u103 Z2833 103),(R (R Z6291 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z933 u84 84),Z3829,(R (R Z7767 u64 64) u128 128),(R Z933 u84 84)⟩,⟨Z1723,Z4690,Z1723,Z1723⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5507,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3006,Z6680,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3206 u128 128),Z7011,(R u65 Z63 65)⟩,⟨Z1187,(R (R Z4111 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1868,(R (R Z4981 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2576 49),Z5743,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3503,(R (R Z7277 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1403,Z4347,Z1403,Z1403⟩,⟨(R u8 Z2049 8),(R Z5194 u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2752,Z6004,Z2752,Z2752⟩⟩,⟨⟨(R Z563 u76 76),Z3691,Z7578,(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),Z4565,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2245,(R Z5358 u84 84),Z2245,Z2245⟩,⟨Z2878,Z6496,Z2878,Z2878⟩⟩,⟨⟨(R Z986 u84 84),Z3874,Z7806,(R Z986 u84 84)⟩,⟨(R Z1763 u106 106),Z4718,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u109 Z2421 109),Z5572,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3034,Z6758,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,Z7086,(R u1 Z100 1)⟩,⟨(R u29 Z1260 29),Z4211,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1931,(R (R Z4999 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2614 113),Z5776,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3538,Z7344,(R u8 Z354 8)⟩,⟨Z1424,Z4402,Z1424,Z1424⟩,⟨Z2107,Z5229,Z2107,Z2107⟩,⟨Z2776,Z6084,Z2776,Z2776⟩⟩,⟨⟨Z750,Z3737,Z7691,Z750⟩,⟨(R u29 Z1568 29),Z4602,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5384 u84 84),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2949,Z6556,Z2949,Z2949⟩⟩,⟨⟨Z1042,(R (R Z4055 u12 12) u76 76),(R (R Z7852 u64 64) u128 128),Z1042⟩,⟨Z1815,(R (R (R Z4930 u12 12) u76 76) u106 106),Z1815,Z1815⟩,⟨(R Z2482 u128 128),Z5604,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3054,(R (R Z6817 u64 64) u128 128),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3092,Z6856,(R u1 Z18 1)⟩,⟨Z1127,(R (R Z4076 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1837,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z5653,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3375,Z7137,(R u8 Z160 8)⟩,⟨Z1347,(R Z4256 u84 84),Z1347,Z1347⟩,⟨Z1975,(R (R (R Z5022 u12 12) u76 76) u106 106),Z1975,Z1975⟩,⟨Z2671,Z5809,Z2671,Z2671⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3617,Z7516,(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1472 29),Z4478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2205,Z5301,Z2205,Z2205⟩,⟨Z2818,Z6220,Z2818,Z2818⟩⟩,⟨⟨Z883,Z3799,Z7742,Z883⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4670 u106 106),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2323 109),Z5430,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2990,Z6636,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,(R u109 (R u93 Z3151 93) 109),Z6946,Z35⟩,⟨(R Z1171 u24 24),(R (R Z4098 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,(R (R Z4968 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z5712,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3464,Z7208,Z247⟩,⟨Z1376,(R Z4303 u84 84),Z1376,Z1376⟩,⟨(R u103 Z2027 103),(R (R Z5045 u12 12) u76 76),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2731,Z5869,Z2731,Z2731⟩⟩,⟨⟨(R Z537 u12 12),Z3652,(R (R Z7545 u64 64) u128 128),(R Z537 u12 12)⟩,⟨(R u93 Z1497 93),Z4535,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2231,(R Z5331 u84 84),Z2231,Z2231⟩,⟨Z2843,Z6375,Z2843,Z2843⟩⟩,⟨⟨Z945,Z3847,Z7772,Z945⟩,⟨Z1733,Z4700,Z1733,Z1733⟩,⟨Z2382,Z5516,Z2382,Z2382⟩,⟨Z3016,(R (R Z6700 u64 64) u128 128),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3211,(R (R Z7030 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1200,(R (R Z4115 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u45 Z1879 45),(R (R Z4986 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2586 49),Z5748,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3512,Z7310,(R u8 Z305 8)⟩,⟨Z1408,Z4364,Z1408,Z1408⟩,⟨(R u103 Z2058 103),(R (R Z5201 u84 84) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2759,Z6020,Z2759,Z2759⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3710,(R (R Z7596 u64 64) u128 128),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z4579,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2253,(R (R Z5366 u84 84) u106 106),Z2253,Z2253⟩,⟨(R Z2887 u128 128),Z6512,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z993,Z3878,(R (R Z7817 u64 64) u128 128),Z993⟩,⟨(R Z1788 u39 39),Z4727,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2435,Z5578,Z2435,Z2435⟩,⟨Z3041,Z6773,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3321,(R (R Z7094 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R Z4226 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1943,(R (R Z5003 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2626,Z5784,Z2626,Z2626⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3566,(R (R Z7361 u64 64) u128 128),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1436 u12 12),Z4418,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R Z2133 u106 106),Z5249,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2780,Z6140,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z758 80),Z3758,(R (R Z7704 u64 64) u128 128),(R u80 Z758 80)⟩,⟨(R u93 Z1582 93),Z4608,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2297 45),(R Z5389 u84 84),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2959,(R (R Z6567 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4059 u12 12) u76 76) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R (R Z4934 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2496 49),Z5608,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3061,Z6833,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3099 u128 128),Z6861,(R u65 Z22 65)⟩,⟨(R u88 Z1133 88),(R (R Z4080 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1844,(R (R Z4955 u12 12) u76 76),Z1844,Z1844⟩,⟨(R u113 Z2521 113),Z5661,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3393,Z7148,(R (R Z190 u72 72) u84 84)⟩,⟨Z1351,(R Z4274 u84 84),Z1351,Z1351⟩,⟨(R u103 Z2008 103),(R (R Z5026 u12 12) u76 76),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2678 u84 84),(R Z5844 u106 106),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u78 Z491 78),Z3632,Z7520,(R u78 Z491 78)⟩,⟨(R u29 Z1476 29),Z4498,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2211,Z5306,Z2211,Z2211⟩,⟨Z2822,Z6244,Z2822,Z2822⟩⟩,⟨⟨Z907,Z3818,(R (R Z7747 u64 64) u128 128),Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2330 45),Z5441,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z2996 u106 106),(R (R Z6649 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3179 u64 64),Z6952,(R u1 Z39 1)⟩,⟨(R u88 Z1178 88),(R (R Z4102 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1860,(R (R Z4973 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2553 113),(R Z5718 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3489,Z7239,(R u8 Z263 8)⟩,⟨Z1388,(R Z4312 u84 84),Z1388,Z1388⟩,⟨Z2041,(R (R Z5049 u12 12) u76 76),Z2041,Z2041⟩,⟨Z2743,Z5960,Z2743,Z2743⟩⟩,⟨⟨Z555,Z3665,Z7552,Z555⟩,⟨(R u29 Z1502 29),Z4544,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2237,(R Z5337 u84 84),Z2237,Z2237⟩,⟨(R (R Z2864 u24 24) u64 64),Z6412,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z962,Z3856,(R (R Z7786 u64 64) u128 128),Z962⟩,⟨Z1737,Z4708,Z1737,Z1737⟩,⟨(R u45 Z2394 45),Z5532,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3023,Z6723,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3234 u64 64),(R (R Z7052 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u88 Z1242 88),(R (R Z4120 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z1905 109),(R (R Z4990 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z5758,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3524,Z7315,Z340⟩,⟨Z1412,Z4375,Z1412,Z1412⟩,⟨(R u103 Z2064 103),(R Z5205 u84 84),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2768,Z6036,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3718,(R (R Z7617 u64 64) u128 128),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1554 29),Z4584,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2266 u12 12),(R (R Z5375 u84 84) u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u113 Z2927 113),Z6528,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z1003,Z3882,(R (R Z7829 u64 64) u128 128),Z1003⟩,⟨(R u103 Z1797 103),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5586,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3045,Z6797,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z7100,(R u65 Z118 65)⟩,⟨Z1321,Z4232,Z1321,Z1321⟩,⟨Z1949,(R (R Z5008 u12 12) u76 76),Z1949,Z1949⟩,⟨Z2646,Z5788,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z408 1),Z3581,(R (R Z7382 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1440,(R Z4444 u106 106),Z1440,Z1440⟩,⟨Z2151,Z5255,Z2151,Z2151⟩,⟨Z2784,Z6160,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3762,(R (R Z7711 u64 64) u128 128),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1592 93),Z4618,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2303 45),(R Z5403 u84 84),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,Z6584,Z2965,Z2965⟩⟩,⟨⟨Z1091,(R (R Z4064 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1825,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z5614,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3068,Z6839,Z3068,Z3068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3078 u64 64),Z6846,(R u1 Z6 1)⟩,⟨(R Z1117 u24 24),(R (R Z4069 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1830,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1830,Z1830⟩,⟨(R u113 Z2510 113),(R Z5634 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3341,Z7105,(R u65 Z129 65)⟩,⟨Z1329,Z4240,Z1329,Z1329⟩,⟨Z1963,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1963,Z1963⟩,⟨Z2651,(R Z5801 u106 106),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z3591,Z7494,(R u65 Z441 65)⟩,⟨(R Z1462 u76 76),Z4458,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2157,(R Z5292 u106 106),Z2157,Z2157⟩,⟨Z2792,Z6184,Z2792,Z2792⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3769,(R (R Z7731 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4655 u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2314 109),(R Z5409 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2972,(R (R Z6600 u64 64) u128 128),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3104 u128 128),Z6872,(R u65 Z27 65)⟩,⟨Z1146,(R (R Z4086 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1849,(R (R Z4961 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z5670,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3422,(R (R Z7166 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1357,(R Z4280 u84 84),Z1357,Z1357⟩,⟨(R u103 Z2013 103),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2693 49),(R Z5851 u106 106),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z525,Z3641,Z7526,Z525⟩,⟨(R u93 Z1486 93),Z4518,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2220,Z5312,Z2220,Z2220⟩,⟨(R u103 Z2830 103),Z6276,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z930 u84 84),Z3825,(R (R Z7758 u64 64) u128 128),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4686,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2337 45),(R Z5492 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3002,Z6668,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3201,Z6961,(R u1 Z44 1)⟩,⟨(R u88 Z1183 88),(R (R Z4107 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1865,(R (R Z4978 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2558 113),(R Z5736 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3498,Z7257,(R u78 Z290 78)⟩,⟨Z1400,Z4336,Z1400,Z1400⟩,⟨(R u8 Z2046 8),(R (R Z5054 u12 12) u76 76),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2749,Z5992,Z2749,Z2749⟩⟩,⟨⟨(R Z560 u76 76),Z3675,(R (R Z7563 u64 64) u128 128),(R Z560 u76 76)⟩,⟨(R u93 Z1527 93),Z4556,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2242,(R (R Z5345 u84 84) u106 106),Z2242,Z2242⟩,⟨Z2872,Z6432,Z2872,Z2872⟩⟩,⟨⟨(R Z983 u84 84),Z3866,Z7801,(R Z983 u84 84)⟩,⟨(R Z1760 u106 106),Z4714,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 Z2411 109),Z5558,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3031,Z6754,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3260 u128 128),Z7082,(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z4202,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1925,(R (R Z4996 u12 12) u76 76),Z1925,Z1925⟩,⟨(R u113 Z2605 113),(R Z5772 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3533,Z7321,(R u103 Z345 103)⟩,⟨Z1418,(R Z4394 u106 106),Z1418,Z1418⟩,⟨(R Z2082 u72 72),Z5219,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2773,Z6072,Z2773,Z2773⟩⟩,⟨⟨(R Z745 u16 16),Z3729,(R (R Z7632 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R Z4596 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2276,(R Z5380 u84 84),Z2276,Z2276⟩,⟨Z2942,Z6544,Z2942,Z2942⟩⟩,⟨⟨(R Z1011 u24 24),Z3939,(R (R Z7847 u64 64) u128 128),(R Z1011 u24 24)⟩,⟨(R u103 Z1809 103),(R (R Z4926 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u80 Z2474 80),Z5598,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3050,Z6810,Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3086,Z6850,(R u1 Z11 1)⟩,⟨(R u88 Z1122 88),(R (R Z4073 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1834,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2514 113),Z5644,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z147 8),Z3357,(R (R Z7127 u64 64) u128 128),(R u8 Z147 8)⟩,⟨Z1341,Z4250,Z1341,Z1341⟩,⟨Z1972,(R (R Z5018 u12 12) u76 76),Z1972,Z1972⟩,⟨Z2662,Z5806,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3614,Z7512,Z459⟩,⟨(R u29 Z1468 29),Z4470,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2197,Z5298,Z2197,Z2197⟩,⟨(R Z2812 u39 39),Z6208,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3794,Z7735,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4666 u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2319 109),(R Z5414 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2983,Z6624,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3141 93) 109),Z6887,(R u65 Z31 65)⟩,⟨Z1167,(R (R (R Z4095 u12 12) u76 76) u106 106),Z1167,Z1167⟩,⟨Z1853,(R (R Z4965 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z5695,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,Z7204,(R u65 Z232 65)⟩,⟨Z1368,(R Z4296 u84 84),Z1368,Z1368⟩,⟨(R u103 Z2024 103),(R (R Z5042 u12 12) u76 76),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2714 113),Z5858,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3647,Z7534,(R Z534 u12 12)⟩,⟨(R u93 Z1492 93),(R Z4528 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2225,(R Z5327 u84 84),Z2225,Z2225⟩,⟨Z2835,(R (R Z6292 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z934,Z3830,Z7769,Z934⟩,⟨Z1729,Z4691,Z1729,Z1729⟩,⟨(R u109 Z2363 109),Z5508,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3009,(R (R Z6688 u64 64) u128 128),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3207 u128 128),(R (R Z7015 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1190,(R (R Z4112 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1869,(R (R Z4982 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u49 Z2577 49),Z5744,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3505,(R (R Z7286 u64 64) u128 128),Z300⟩,⟨Z1404,Z4354,Z1404,Z1404⟩,⟨(R u8 Z2050 8),(R Z5195 u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2754,Z6008,Z2754,Z2754⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3697,Z7580,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z4566,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2247,(R Z5359 u84 84),Z2247,Z2247⟩,⟨(R u88 Z2879 88),Z6500,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z988,Z3875,(R (R Z7807 u64 64) u128 128),Z988⟩,⟨Z1765,Z4719,Z1765,Z1765⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5574,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3035,Z6768,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,Z7087,(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),Z4216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1935,(R (R Z5000 u12 12) u76 76),Z1935,Z1935⟩,⟨(R u113 Z2615 113),Z5778,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3540,(R (R Z7352 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1426,Z4412,Z1426,Z1426⟩,⟨(R u109 Z2121 109),Z5230,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,Z6092,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z755 80),Z3739,Z7694,(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z4603,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5386 u84 84),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2952,Z6560,Z2952,Z2952⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4056 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R (R Z4931 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z5605,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3055,Z6829,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3093,Z6857,(R u65 Z19 65)⟩,⟨Z1128,(R (R Z4077 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1838,(R (R Z4952 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2518 113),Z5654,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3382,(R (R Z7144 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1348,(R Z4258 u84 84),Z1348,Z1348⟩,⟨Z1976,(R (R Z5023 u12 12) u76 76),Z1976,Z1976⟩,⟨Z2675,Z5811,Z2675,Z2675⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3618,Z7517,(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1473 29),Z4490,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2207,Z5302,Z2207,Z2207⟩,⟨(R u103 Z2819 103),Z6224,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z894,Z3800,Z7743,Z894⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z4671 u106 106),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2325 109),Z5432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2993 u106 106),Z6640,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3158,Z6948,(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),(R (R Z4099 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,(R (R Z4969 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u113 Z2550 113),Z5713,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3465,Z7209,(R u8 Z251 8)⟩,⟨Z1380,(R Z4306 u84 84),Z1380,Z1380⟩,⟨(R u103 Z2028 103),(R (R Z5046 u12 12) u76 76),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2734,Z5871,Z2734,Z2734⟩⟩,⟨⟨Z550,Z3653,Z7546,Z550⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4538,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2232,(R (R Z5333 u84 84) u106 106),Z2232,Z2232⟩,⟨Z2846,Z6392,Z2846,Z2846⟩⟩,⟨⟨Z957,Z3849,(R (R Z7775 u64 64) u128 128),Z957⟩,⟨Z1734,Z4702,Z1734,Z1734⟩,⟨(R u45 Z2383 45),Z5521,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3017,Z6704,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3228,(R (R Z7036 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u88 Z1229 88),(R (R Z4116 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z1880 45),(R (R Z4987 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2587 49),Z5750,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3517,Z7311,(R u8 Z308 8)⟩,⟨Z1409,Z4366,Z1409,Z1409⟩,⟨(R u103 Z2059 103),(R Z5202 u84 84),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2762,Z6024,Z2762,Z2762⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3712,Z7597,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1535 93),Z4580,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2254,(R Z5369 u84 84),Z2254,Z2254⟩,⟨Z2893,Z6516,Z2893,Z2893⟩⟩,⟨⟨Z997,Z3879,(R (R Z7822 u64 64) u128 128),Z997⟩,⟨Z1789,Z4728,Z1789,Z1789⟩,⟨(R Z2456 u64 64),Z5580,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3042,Z6793,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,Z7096,(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z4228 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1945,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1945,Z1945⟩,⟨Z2628,Z5785,Z2628,Z2628⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3572,(R (R Z7369 u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R Z1437 u12 12),Z4430,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2144,Z5252,Z2144,Z2144⟩,⟨Z2781,Z6144,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z760 80),Z3759,Z7705,(R u80 Z760 80)⟩,⟨(R u93 Z1583 93),Z4610,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2298 45),(R (R Z5397 u84 84) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2962,(R (R Z6568 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4061 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R (R Z4935 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2497 49),(R Z5610 u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3062,Z6836,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3100 u128 128),(R (R Z6862 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u88 Z1134 88),(R (R Z4082 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1845,(R (R Z4956 u12 12) u76 76),Z1845,Z1845⟩,⟨Z2522,Z5662,Z2522,Z2522⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3395,Z7150,(R (R Z191 u76 76) u84 84)⟩,⟨Z1353,(R Z4275 u84 84),Z1353,Z1353⟩,⟨(R u103 Z2009 103),(R (R Z5027 u12 12) u76 76),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2679 u84 84),(R Z5845 u106 106),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u78 Z502 78),Z3633,(R (R Z7521 u64 64) u128 128),(R u78 Z502 78)⟩,⟨(R u29 Z1477 29),Z4499,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2212,Z5307,Z2212,Z2212⟩,⟨(R u103 Z2823 103),Z6252,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z908,Z3820,Z7748,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4676,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2331 45),(R Z5457 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z2997 u106 106),(R (R Z6652 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3180 u64 64),Z6953,(R u1 Z40 1)⟩,⟨(R u88 Z1179 88),(R (R Z4103 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1861,(R (R Z4974 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z5720,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3491,(R (R Z7247 u64 64) u128 128),(R Z272 u14 14)⟩,⟨Z1391,Z4322,Z1391,Z1391⟩,⟨Z2042,(R (R Z5050 u12 12) u76 76),Z2042,Z2042⟩,⟨Z2745,Z5964,Z2745,Z2745⟩⟩,⟨⟨Z556,Z3668,Z7554,Z556⟩,⟨(R u29 Z1504 29),Z4546,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2238,(R Z5338 u84 84),Z2238,Z2238⟩,⟨(R (R Z2865 u24 24) u64 64),Z6416,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z979,Z3860,(R (R Z7790 u64 64) u128 128),Z979⟩,⟨Z1750,Z4709,Z1750,Z1750⟩,⟨(R u45 Z2395 45),Z5533,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3026,Z6734,Z3026,Z3026⟩⟩⟩,⟨⟨⟨Z87,(R Z3235 u64 64),Z7054,Z87⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z4190 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u109 Z1906 109),(R (R Z4991 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z5760,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3527,Z7316,(R u103 Z341 103)⟩,⟨Z1413,Z4378,Z1413,Z1413⟩,⟨Z2067,(R Z5206 u84 84),Z2067,Z2067⟩,⟨Z2769,Z6048,Z2769,Z2769⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3719,(R (R Z7622 u64 64) u128 128),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1555 29),Z4587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2267 u12 12),(R Z5376 u84 84),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u113 Z2928 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1004,Z3883,(R (R Z7831 u64 64) u128 128),Z1004⟩,⟨(R u103 Z1798 103),(R (R Z4922 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5587,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3046,(R (R Z6805 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3331,Z7101,(R u65 Z125 65)⟩,⟨Z1322,Z4234,Z1322,Z1322⟩,⟨Z1950,(R (R Z5009 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2647,(R Z5796 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z420 1),Z3582,(R (R Z7396 u64 64) u128 128),(R u1 Z420 1)⟩,⟨Z1443,Z4450,Z1443,Z1443⟩,⟨Z2152,Z5256,Z2152,Z2152⟩,⟨Z2785,Z6164,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3763,(R (R Z7717 u64 64) u128 128),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1593 93),Z4619,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2305 45),(R Z5404 u84 84),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2967,Z6588,Z2967,Z2967⟩⟩,⟨⟨Z1095,(R (R Z4065 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1826,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z5615,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3072,Z6840,Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3080,(R (R Z6847 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z1118 u24 24),(R (R Z4070 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1831,(R (R (R (R Z4945 u12 12) u76 76) u84 84) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2511 113),(R Z5635 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3351,(R (R Z7106 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1330,Z4244,Z1330,Z1330⟩,⟨Z1966,(R (R Z5015 u12 12) u76 76),Z1966,Z1966⟩,⟨Z2652,Z5802,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z446 65),Z3594,Z7495,(R u65 Z446 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4460,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2158,(R Z5293 u106 106),Z2158,Z2158⟩,⟨Z2796,Z6192,Z2796,Z2796⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3773,(R (R Z7732 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z4659 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2315 109),(R Z5411 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2973,Z6608,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3105,(R (R Z6873 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z4087 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1850,(R (R Z4962 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z5671,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3424,(R (R Z7169 u64 64) u128 128),Z218⟩,⟨Z1358,(R (R Z4288 u84 84) u106 106),Z1358,Z1358⟩,⟨(R u103 Z2016 103),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2694 49),(R Z5852 u106 106),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z529,Z3642,Z7527,Z529⟩,⟨(R u93 Z1488 93),Z4519,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2222,(R Z5317 u84 84),Z2222,Z2222⟩,⟨Z2831,Z6284,Z2831,Z2831⟩⟩,⟨⟨(R Z931 u84 84),Z3826,(R (R Z7762 u64 64) u128 128),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4687,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2357 109),Z5496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3003,(R (R Z6672 u64 64) u128 128),Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3202,(R (R Z6991 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u88 Z1184 88),(R (R Z4108 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1866,(R (R Z4979 u12 12) u76 76),Z1866,Z1866⟩,⟨Z2574,Z5738,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z291 78),Z3500,Z7266,(R u78 Z291 78)⟩,⟨Z1401,(R Z4343 u106 106),Z1401,Z1401⟩,⟨Z2047,(R (R Z5055 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2750,Z5996,Z2750,Z2750⟩⟩,⟨⟨(R Z561 u76 76),Z3677,(R (R Z7565 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u93 Z1528 93),(R Z4563 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2243,(R Z5353 u84 84),Z2243,Z2243⟩,⟨(R u88 Z2873 88),Z6440,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z984 u84 84),Z3868,(R (R Z7802 u64 64) u128 128),(R Z984 u84 84)⟩,⟨Z1761,Z4715,Z1761,Z1761⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5570 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3032,Z6755,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3261 u128 128),Z7084,(R u1 Z92 1)⟩,⟨Z1254,Z4206,Z1254,Z1254⟩,⟨Z1927,(R (R Z4997 u12 12) u76 76),Z1927,Z1927⟩,⟨(R u113 Z2612 113),(R Z5773 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3534,Z7324,(R u103 Z346 103)⟩,⟨Z1420,(R Z4396 u106 106),Z1420,Z1420⟩,⟨Z2083,Z5223,Z2083,Z2083⟩,⟨Z2774,Z6076,Z2774,Z2774⟩⟩,⟨⟨(R Z747 u16 16),Z3733,Z7688,(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z4599,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2285,(R Z5381 u84 84),Z2285,Z2285⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨(R Z1014 u24 24),Z3958,(R (R Z7848 u64 64) u128 128),(R Z1014 u24 24)⟩,⟨(R u103 Z1810 103),(R (R Z4927 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u80 Z2476 80),Z5599,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3051,Z6812,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3087,Z6853,(R u1 Z12 1)⟩,⟨(R u88 Z1124 88),(R (R Z4074 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1835,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z5645,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3359,Z7129,(R u8 Z148 8)⟩,⟨Z1342,Z4252,Z1342,Z1342⟩,⟨Z1973,(R (R Z5019 u12 12) u76 76),Z1973,Z1973⟩,⟨Z2665,Z5807,Z2665,Z2665⟩⟩,⟨⟨Z469,Z3615,Z7513,Z469⟩,⟨(R u29 Z1470 29),Z4474,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2198,Z5299,Z2198,Z2198⟩,⟨Z2815,Z6212,Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3795,(R (R Z7740 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4667 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2320 109),(R Z5416 u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2985,(R (R Z6628 u64 64) u128 128),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3147 93) 109),Z6903,(R u65 Z32 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z4096 u12 12) u76 76) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,(R (R Z4966 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2531 49),Z5698,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3462,Z7205,(R u65 Z233 65)⟩,⟨Z1369,(R Z4298 u84 84),Z1369,Z1369⟩,⟨(R u103 Z2025 103),(R (R Z5043 u12 12) u76 76),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2719 113),Z5859,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3649,Z7536,(R Z535 u12 12)⟩,⟨(R u93 Z1493 93),Z4530,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2229,(R Z5328 u84 84),Z2229,Z2229⟩,⟨Z2840,Z6360,Z2840,Z2840⟩⟩,⟨⟨Z936,Z3843,Z7770,Z936⟩,⟨Z1730,Z4692,Z1730,Z1730⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5510,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3011,Z6692,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3208 u128 128),(R (R Z7021 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1193,(R (R Z4113 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1870,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1870,Z1870⟩,⟨(R u49 Z2578 49),Z5746,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3506,(R (R Z7291 u64 64) u128 128),(R u8 Z302 8)⟩,⟨Z1406,Z4356,Z1406,Z1406⟩,⟨(R Z2051 u39 39),(R Z5198 u84 84),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2755,Z6012,Z2755,Z2755⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3707,(R (R Z7587 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4567,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2248,(R Z5360 u84 84),Z2248,Z2248⟩,⟨(R u88 Z2882 88),Z6505,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z991,Z3876,(R (R Z7811 u64 64) u128 128),Z991⟩,⟨(R Z1786 u39 39),Z4720,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5575,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3037,Z6769,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3319,Z7088,(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z4218,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1936,(R (R Z5001 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z5779,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3542,Z7354,(R u8 Z360 8)⟩,⟨Z1428,Z4414,Z1428,Z1428⟩,⟨(R u109 Z2122 109),Z5237,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,(R (R Z6100 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z756 80),Z3741,(R (R Z7696 u64 64) u128 128),(R u80 Z756 80)⟩,⟨(R u93 Z1580 93),Z4604,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2293 u76 76),(R Z5387 u84 84),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2953,Z6564,Z2953,Z2953⟩⟩,⟨⟨Z1065,(R (R (R Z4057 u12 12) u76 76) u84 84),Z1065,Z1065⟩,⟨Z1819,(R (R Z4932 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2491 49),Z5606,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3056,Z6830,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3094,Z6858,(R u65 Z20 65)⟩,⟨Z1131,(R (R Z4078 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1839,(R (R Z4953 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u113 Z2519 113),(R Z5656 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3385,Z7145,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1349,(R Z4270 u84 84),Z1349,Z1349⟩,⟨(R u103 Z2004 103),(R (R Z5024 u12 12) u76 76),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2676 u84 84),(R Z5839 u106 106),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z483 u12 12),Z3619,Z7518,(R Z483 u12 12)⟩,⟨(R u29 Z1474 29),Z4494,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2209,Z5303,Z2209,Z2209⟩,⟨Z2820,Z6228,Z2820,Z2820⟩⟩,⟨⟨Z897,Z3811,Z7745,Z897⟩,⟨Z1659,(R Z4672 u106 106),Z1659,Z1659⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5433,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2994,Z6644,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3175,Z6949,(R u1 Z37 1)⟩,⟨(R u88 Z1175 88),(R (R Z4100 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1858,(R (R Z4970 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z5714,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3467,Z7210,(R u8 Z259 8)⟩,⟨Z1382,(R Z4308 u84 84),Z1382,Z1382⟩,⟨(R u103 Z2029 103),(R (R Z5047 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2736,(R (R Z5950 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z551,Z3656,Z7547,Z551⟩,⟨Z1500,Z4539,Z1500,Z1500⟩,⟨Z2235,(R Z5335 u84 84),Z2235,Z2235⟩,⟨Z2852,(R (R Z6400 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z959,Z3854,Z7776,Z959⟩,⟨Z1735,Z4704,Z1735,Z1735⟩,⟨(R u45 Z2385 45),Z5526,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3018,(R (R Z6708 u64 64) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3232 u64 64),Z7039,(R u65 Z69 65)⟩,⟨(R u88 Z1231 88),(R (R Z4118 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1894 u39 39),(R (R Z4988 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2588 49),(R Z5754 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3519,Z7313,Z317⟩,⟨Z1410,Z4368,Z1410,Z1410⟩,⟨(R u103 Z2061 103),(R Z5203 u84 84),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2763,(R (R Z6028 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3715,(R (R Z7604 u64 64) u128 128),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z4582,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2256,(R Z5371 u84 84),Z2256,Z2256⟩,⟨(R u49 Z2895 49),Z6520,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z998,Z3880,Z7824,Z998⟩,⟨(R Z1791 u39 39),Z4730,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2457 u16 16),Z5583,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3043,Z6795,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,Z7097,(R u65 Z116 65)⟩,⟨Z1304,Z4230,Z1304,Z1304⟩,⟨Z1947,(R (R Z5006 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2639,Z5786,Z2639,Z2639⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3574,Z7371,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R Z1438 u12 12),Z4434,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2145,Z5253,Z2145,Z2145⟩,⟨Z2782,Z6148,Z2782,Z2782⟩⟩,⟨⟨(R Z776 u77 77),Z3760,Z7706,(R Z776 u77 77)⟩,⟨(R u93 Z1590 93),Z4612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2299 45),(R (R Z5399 u84 84) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2963,Z6572,Z2963,Z2963⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4062 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,(R (R Z4936 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2499 49),Z5611,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3066,Z6837,Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3101 u128 128),Z6863,(R u65 Z24 65)⟩,⟨(R u88 Z1137 88),(R (R Z4083 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1846,(R (R Z4957 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u49 Z2523 49),Z5666,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3399,(R (R Z7151 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1354,(R Z4276 u84 84),Z1354,Z1354⟩,⟨(R u103 Z2010 103),(R (R Z5028 u12 12) u76 76),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2680 u84 84),(R Z5847 u106 106),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3635,Z7522,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),Z4506,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2217,Z5308,Z2217,Z2217⟩,⟨(R u103 Z2827 103),Z6256,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z926,Z3821,Z7752,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4679,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2332 45),Z5464,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2998 u106 106),Z6656,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3181 u64 64),Z6955,(R u1 Z41 1)⟩,⟨(R u88 Z1180 88),(R (R Z4104 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1862,(R (R Z4975 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z5733 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3493,Z7248,(R u78 Z281 78)⟩,⟨Z1394,Z4326,Z1394,Z1394⟩,⟨(R u8 Z2043 8),(R (R Z5051 u12 12) u76 76),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2746,Z5968,Z2746,Z2746⟩⟩,⟨⟨Z557,Z3671,Z7555,Z557⟩,⟨(R u29 Z1505 29),Z4547,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2239,(R Z5339 u84 84),Z2239,Z2239⟩,⟨(R (R Z2866 u24 24) u64 64),Z6420,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z980,Z3861,(R (R Z7795 u64 64) u128 128),Z980⟩,⟨Z1751,Z4710,Z1751,Z1751⟩,⟨(R u45 Z2398 45),(R Z5535 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3028,Z6737,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z88,Z3237,Z7055,Z88⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4194,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4992 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2602 113),(R Z5768 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3528,Z7317,(R u103 Z342 103)⟩,⟨Z1414,Z4384,Z1414,Z1414⟩,⟨Z2068,(R Z5207 u84 84),Z2068,Z2068⟩,⟨Z2770,Z6052,Z2770,Z2770⟩⟩,⟨⟨Z724,Z3722,(R (R Z7626 u64 64) u128 128),Z724⟩,⟨(R u29 Z1556 29),Z4588,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2268 u12 12),(R Z5377 u84 84),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u113 Z2933 113),Z6533,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z1005,Z3884,(R (R Z7832 u64 64) u128 128),Z1005⟩,⟨Z1799,(R (R Z4923 u12 12) u76 76),Z1799,Z1799⟩,⟨(R (R Z2461 u16 16) u64 64),Z5588,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3047,Z6807,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,Z7102,(R u65 Z126 65)⟩,⟨Z1323,Z4236,Z1323,Z1323⟩,⟨Z1951,(R (R Z5010 u12 12) u76 76),Z1951,Z1951⟩,⟨Z2648,(R Z5797 u106 106),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z421 1),Z3585,Z7490,(R u1 Z421 1)⟩,⟨Z1446,Z4451,Z1446,Z1446⟩,⟨Z2153,Z5271,Z2153,Z2153⟩,⟨Z2786,(R (R Z6168 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3764,(R (R Z7722 u64 64) u128 128),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),Z4620,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2306 45),(R Z5405 u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2968,Z6592,Z2968,Z2968⟩⟩,⟨⟨Z1102,(R (R Z4066 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1827,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2507 113),Z5616,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3073 u64 64),Z6841,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39877 ok39877)
