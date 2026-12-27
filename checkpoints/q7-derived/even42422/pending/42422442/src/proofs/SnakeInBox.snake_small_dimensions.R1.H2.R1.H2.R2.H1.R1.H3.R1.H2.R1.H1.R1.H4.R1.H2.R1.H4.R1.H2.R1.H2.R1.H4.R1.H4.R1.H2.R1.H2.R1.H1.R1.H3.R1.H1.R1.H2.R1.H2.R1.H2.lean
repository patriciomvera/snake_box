import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23003 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1277968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606665) (lf 963882482657837110) (lf 3825606665) (lf 3825606665)) (node (lf 117111747289221) (lf 7305649325995941199894) (lf 117111747289221) (lf 117111747289221)) (lf 1080994218401956012)) (node (node (lf 109961364447366) (lf 7084261376612771282968) (lf 109961364447366) (lf 109961364447366)) (node (lf 1450033) (lf 78074452492296) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 114362497499206) (lf 15772262603) (lf 15772262603)) (lf 1103514964915290292)) (node (node (lf 99516339626117) (lf 131955623690352) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 9076590792574226530312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 7969822193439333613606) (lf 135804116066455) (lf 135804116066455)) (lf 3490079)) (node (node (lf 972878684850667656) (lf 9371846803936382615596) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 104466222563498) (lf 91268994875406) (lf 104466222563498) (lf 104466222563498)) (node (lf 7852630117) (lf 7674737355146901635140) (lf 7852630117) (lf 7852630117)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 123156845395984) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 116561924325440) (lf 24741897609229) (lf 24741897609229)) (node (lf 963880284776317062) (lf 101165136543766) (lf 963880284776317062) (lf 963880284776317062)) (lf 140203773452463)) (node (node (lf 112711552835717) (lf 98966247473176) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672337) (lf 6789077433839769534472) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027648652) (lf 135255768875116) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9372058511608756486326)) (node (node (lf 47832447049751) (lf 1008905283181117470) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 107761266884616) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 129753513033766) (lf 123709622509769) (lf 123709622509769)) (lf 3375413)) (node (node (lf 122058542669974) (lf 105564793733166) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592287) (lf 7969732108252646506510) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 134153572876356) (lf 7449944167) (lf 7449944167)) (lf 3506559))) (node (node (node (lf 1105927) (lf 123157516566544) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 15034024008) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874309) (lf 118758262374436) (lf 57729796874309) (lf 57729796874309)) (lf 13577312604388730732592)) (node (node (lf 9346855575561) (lf 123158993764376) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 118756383326216) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 96768029491236) (lf 14430134419) (lf 14430134419)) (lf 958573)) (node (node (lf 7895918115861830975622) (lf 9371846796239801221150) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 9076770936559321677832) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 7969885249331675054128) (lf 1827027) (lf 1827027)) (lf 3440961)) (node (node (lf 1026919682631049378) (lf 1144037462332391470) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325167) (lf 118756785979406) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 9076843033735778336848) (lf 15503777959) (lf 15503777959)) (lf 123156242350110))) (node (node (node (lf 13355901063) (lf 1736720) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 16107864176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502125705) (lf 118759067680816) (lf 119310502125705) (lf 119310502125705)) (lf 7986913395)) (node (node (lf 14161191059) (lf 123157383184436) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 6789149491433807593480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 8781695104366632828964) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 1080987066475347998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 6789140486433576091660) (lf 106115288703129) (lf 106115288703129)) (node (lf 106994141370981130044981282) (lf 8560172056890246201400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 3288653861) (lf 1144026467618766900) (lf 3288653861) (lf 3288653861)) (node (lf 106115490054320) (lf 8560181044298291658772) (lf 106115490054320) (lf 106115490054320)) (lf 16040943819) (lf 15034056899)))) (node (node (node (node (lf 1335429) (lf 864777994168942608) (lf 1335429) (lf 1335429)) (node (lf 10920724719606016802824) (lf 117659958689846) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 8412670170696942895236) (lf 90170020102166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826572574827)) (node (node (lf 9597722763) (lf 6420241640352802766872) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 6789041405042750504968) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323595) (lf 135253218738246) (lf 130306155323595) (lf 130306155323595)) (lf 69826975031351)) (node (node (lf 6641530511650192507012) (lf 7379472335485979164702) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 7674674271766769500168) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 107763280150566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407)) (node (node (lf 10537304204) (lf 15033794604) (lf 10537304204) (lf 10537304204)) (node (lf 4094074925) (lf 108861181181966) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 108864805060676) (lf 15906709733) (lf 15906709733)) (lf 3277175))) (node (node (node (lf 4630683653) (lf 819750793317302288) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 15033958464) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 107762206408726) (lf 1646665) (lf 1646665)) (lf 1144046262788341934)) (node (node (lf 918828891447050372) (lf 7379517368183718068248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446929) (lf 7969669054559328321544) (lf 62126769446929) (lf 62126769446929)) (node (lf 184725470322704) (lf 2015350) (lf 184725470322704) (lf 184725470322704)) (lf 16577798329)) (node (node (lf 87421443301511) (lf 100066161770526) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418983) (lf 8781541966586139164680) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441666201) (lf 7305739412282139934768) (lf 119311441666201) (lf 119311441666201)) (lf 3424567)) (node (node (lf 319523) (lf 109962840309806) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 6789149494732342476814) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 114362497499206) (lf 7449927719) (lf 7449927719)) (lf 10201096216))) (node (node (node (lf 4764852231) (lf 12885426192) (lf 4764852231) (lf 4764852231)) (node (lf 6936768500368374268044) (lf 1144030867007455304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 96768163708966) (lf 57729259970569) (lf 57729259970569)) (lf 132507191877809)) (node (node (lf 44531361898505) (lf 139648178307096) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 1114120) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530389) (lf 8707691955289546227748) (lf 119311307530389) (lf 119311307530389)) (lf 210015244697662)) (node (node (lf 7896026205551422750854) (lf 123158993813534) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 9076842994153359736840) (lf 3825655833) (lf 3825655833)) (node (lf 15101321431) (lf 7969930285327948841008) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 82473304375316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282160193960349040712) (lf 134154378182736) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 12080144436))) (node (node (node (lf 4899020805) (lf 17046683664) (lf 4899020805) (lf 4899020805)) (node (lf 105015240155303) (lf 139652339056726) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 108863999754296) (lf 114912455598217) (lf 114912455598217)) (lf 16577880275)) (node (node (lf 1220629) (lf 12886179904) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 7969741112153366380552) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 129753378816036) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 84122774184073) (lf 1008901985585709100) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 6789194529629104635916) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876163) (lf 108863999754296) (lf 1876163) (lf 1876163)) (lf 3277145)) (node (node (lf 3825606695) (lf 131953475846196) (lf 3825606695) (lf 3825606695)) (node (lf 1630403) (lf 96767089967126) (lf 1630403) (lf 1630403)) (lf 7584194667) (lf 1835075)))) (node (node (node (node (lf 1335431) (lf 1080950779503951888) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 123159530881078) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 7305703369191469744150) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 69826438291503)) (node (node (lf 13624270987) (lf 94568200896536) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622097) (lf 81372987424776) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323589) (lf 1704016) (lf 130306155323589) (lf 130306155323589)) (lf 16577880247)) (node (node (lf 7822230220957683957892) (lf 9371720695450234617886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 101164197019656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106505241) (lf 114360350015526) (lf 48934106505241) (lf 48934106505241)) (lf 3375405)) (node (node (lf 1302559) (lf 1144037462198173740) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 129751902421006) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 114362363281476) (lf 16443613413) (lf 16443613413)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 11677319184) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 1080980471687282752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 8707908120375079010326) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946257)) (node (node (lf 25840603766799) (lf 105563317338136) (lf 25840603766799) (lf 25840603766799)) (node (lf 132504104607917) (lf 82472499068936) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 7969741127546529169444) (lf 132506252353737) (lf 132506252353737)) (lf 16443449529)) (node (node (lf 118207768879239) (lf 918839887703572510) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 8560226073697495678984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 8781478938181588418608) (lf 123709622493337) (lf 123709622493337)) (lf 3359035)) (node (node (lf 1466531) (lf 14228504622) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 8560081961807954444302) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 9076843028238220197958) (lf 16577798375) (lf 16577798375)) (lf 1278019))) (node (node (node (lf 9597689991) (lf 112163608395792) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 1835212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 127554489745446) (lf 57730333745161) (lf 57730333745161)) (lf 132506789224625)) (node (node (lf 44533509398541) (lf 1080987066072694808) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579237) (lf 7305649318299359805448) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 8560181053094384680996) (lf 134704470204565) (lf 134704470204565)) (lf 140204243271870)) (node (node (lf 48929945346069) (lf 15033679902) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543129) (lf 134149546344456) (lf 4362543129) (lf 4362543129)) (node (lf 14967038111) (lf 8707836077074692112432) (lf 14967038111) (lf 14967038111)) (lf 3293509)) (node (node (lf 88859811120685952352403462) (lf 1008911881727377460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047669808) (lf 101165002326036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16175145189) (lf 8781713147352444665944) (lf 16175145189) (lf 16175145189)) (lf 13422362691))) (node (node (node (lf 4899151881) (lf 131956428636176) (lf 4899151881) (lf 4899151881)) (node (lf 131403519221903) (lf 131956429455472) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013001) (lf 130854232637496) (lf 119311039013001) (lf 119311039013001)) (lf 7852679221)) (node (node (lf 99516339626131) (lf 123158725361736) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 9076545756577952743432) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 7305703377987562766374) (lf 122610110881943) (lf 122610110881943)) (lf 3457297)) (node (node (lf 101715094446217) (lf 98967589650476) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 7969930265536739541004) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 8560262128882793775160) (lf 1892515) (lf 1892515)) (lf 3260771)) (node (node (lf 7046897703) (lf 105565330604086) (lf 7046897703) (lf 7046897703)) (node (lf 1459221259681833026) (lf 114359276273686) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 132507057873069) (lf 123159664943190)))) (node (node (node (node (lf 1597587) (lf 900814488306286608) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 918844288031850560) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 7674674279463350894614) (lf 118210990497927) (lf 118210990497927)) (lf 140203907735783)) (node (node (lf 112710479093899) (lf 7379481339386699038744) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288702993) (lf 81372987424776) (lf 3288702993) (lf 3288702993)) (node (lf 1062963875027697860) (lf 135254426697816) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577781975)) (node (node (lf 47830836387863) (lf 1008901984646184990) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730988573316399126) (lf 8560172030501967134728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509781) (lf 8707908129171172032550) (lf 123709622509781) (lf 123709622509781)) (lf 3359023)) (node (node (lf 1288063580368977934) (lf 7084369475098456277038) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12684992669) (lf 6125057700878335901710) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 9076843027138708570180) (lf 16443547813) (lf 16443547813)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 819754091852234768) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 116561924390984) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745223) (lf 96768029491236) (lf 57730333745223) (lf 57730333745223)) (lf 62129856716849)) (node (node (lf 86871016292486) (lf 109961363914776) (lf 86871016292486) (lf 86871016292486)) (node (lf 131954281685166) (lf 101164197019656) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430150867) (lf 91270471270436) (lf 14430150867) (lf 14430150867)) (lf 135256306548920)) (node (node (lf 100615985488007) (lf 918844285750149150) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 114358336749576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622395033) (lf 7969876242132420296752) (lf 123709622395033) (lf 123709622395033)) (lf 3522875)) (node (node (lf 88255274414894044026257412) (lf 139649654702126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 107761669537806) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 8560262142076933308496) (lf 16040911047) (lf 16040911047)) (lf 900806791725080606))) (node (node (node (lf 10134610055) (lf 1671184) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 123159665279062) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 101166881374256) (lf 110514274869385) (lf 110514274869385)) (lf 1085498367919390896)) (node (node (lf 10035389090457605750792) (lf 11544002604) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 9002749773083725561864) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 8707836070477622345764) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162371)) (node (node (lf 31337759285257) (lf 1080980469405581342) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 101164465455116) (lf 12416639157) (lf 12416639157)) (node (lf 123709958062288) (lf 8707908134668730171440) (lf 123709958062288) (lf 123709958062288)) (lf 3457353)) (node (node (lf 1035927981531652258) (lf 1008916279773954100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 6789194534027151147028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1080992019110461640) (lf 8781713156148537688168) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 1144024264971190339))) (node (node (node (lf 83572078723204) (lf 819740904289386520) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781442908838841073806) (lf 7674476113383164837896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 118760409858116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662517)) (node (node (lf 117108525703317) (lf 1835164) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 7305703361494888349704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 9076590809066900946982) (lf 118211661586583) (lf 118211661586583)) (lf 3359007)) (node (node (lf 828746454143238280) (lf 1008911881190506540) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 8707908114877520871436) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 8781695115361749106744) (lf 7315726437) (lf 7315726437)) (lf 3260781)) (node (node (lf 7046832165) (lf 7896107283534492270646) (lf 7046832165) (lf 7046832165)) (node (lf 117111747322053) (lf 135249997512726) (lf 117111747322053) (lf 117111747322053)) (lf 132507057627309) (lf 10200743952))))) (node (node (node (node (node (lf 1106053) (lf 14228357136) (lf 1106053) (lf 1106053)) (node (lf 7046897713) (lf 123158994010166) (lf 7046897713) (lf 7046897713)) (node (lf 8412670172896167502018) (lf 7969732112650693017622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1067481769849749676)) (node (node (lf 109961364447364) (lf 7379409281792660979736) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719405) (lf 6051171642093026263048) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 118760544075846) (lf 13758980235) (lf 13758980235)) (lf 2023543)) (node (node (lf 117108525670533) (lf 131956428996720) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 96766150443016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 8560118003799113007142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178789)) (node (node (lf 972878684850651272) (lf 116561924161580) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575925) (lf 96766553096206) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 7969885260326791331908) (lf 7852564549) (lf 7852564549)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1080958476085461008) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 1080976073640771648) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 7305793441184017317910) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1144046262788374758)) (node (node (lf 112711552966797) (lf 1008905282778464280) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477585) (lf 7231799291609604079624) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 1933420) (lf 1712209) (lf 1712209)) (lf 16577896681)) (node (node (lf 87421443301523) (lf 9371756724247253647390) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 7674737322161552801800) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 134151559610406) (lf 15101272279) (lf 15101272279)) (lf 3391797)) (node (node (lf 122058542669966) (lf 1008911881324724270) (lf 122058542669966) (lf 122058542669966)) (node (lf 8523358271) (lf 8560027918612425900046) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 7969930297422576746566) (lf 7047274567) (lf 7047274567)) (lf 3539327))) (node (node (node (lf 2617319431) (lf 1080963973643681808) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 131954818023496) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 127554355527716) (lf 44535120437257) (lf 44535120437257)) (lf 132507192107185)) (node (node (lf 26939175854093) (lf 117657945423896) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 127552476479496) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 7305739405685070168100) (lf 16309182611) (lf 16309182611)) (lf 208914994790460)) (node (node (lf 7896026205551489900690) (lf 13691502622) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 118756383326216) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 8560181059691454447664) (lf 1827019) (lf 1827019)) (lf 3473729)) (node (node (lf 1026915284114751620) (lf 7084369478396991160372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325151) (lf 8707908115977032499214) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 127557308317776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 123158389833758))) (node (node (node (lf 13356032135) (lf 14362001424) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 17047388286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147913) (lf 127555160834096) (lf 128106595147913) (lf 128106595147913)) (lf 16577896691)) (node (node (lf 12013723795) (lf 1080962877085319220) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 7231871349203642138632) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 9003056033251550101540) (lf 65426915254295) (lf 65426915254295)) (lf 3449251)) (node (node (lf 10330573011789929414664) (lf 1144037461258649630) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526453) (lf 8560027917512914272268) (lf 12953526453) (lf 12953526453)) (node (lf 1892581) (lf 107764488110136) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 3825524773) (lf 14228553780) (lf 3825524773) (lf 3825524773)) (node (lf 565315) (lf 8560226080294565445652) (lf 565315) (lf 565315)) (lf 16040943787) (lf 1736771)))) (node (node (node (node (lf 1597573) (lf 10603446288) (lf 1597573) (lf 1597573)) (node (lf 10920940896786848202760) (lf 15033876534) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8412670172895966150788) (lf 6789149499130388987926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826572574823)) (node (node (lf 11476770955) (lf 6715389545532692463640) (lf 11476770955) (lf 11476770955)) (node (lf 4362477615) (lf 7674485120582419595272) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082829) (lf 1622086) (lf 114912724082829) (lf 114912724082829)) (lf 13798700558169410289718)) (node (node (lf 7822122132367603810436) (lf 94568603549726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508503) (lf 7969822176946659196936) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 8560181054193896308774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211559)) (node (node (lf 12617752724) (lf 131952938975276) (lf 12617752724) (lf 12617752724)) (node (lf 499765) (lf 114358739402766) (lf 499765) (lf 499765)) (node (lf 16443580645) (lf 7969930296323065118788) (lf 16443580645) (lf 16443580645)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 864786790262095888) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 131954281152576) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 7674737329858134196246) (lf 44535120453701) (lf 44535120453701)) (lf 1144045712696983726)) (node (node (lf 918828892453707914) (lf 100065759117336) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106114751783085) (lf 8559964864919107715080) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 6494001601647080685604) (lf 123709085556937) (lf 123709085556937)) (lf 16577667257)) (node (node (lf 100615985504407) (lf 1008906382692761630) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418967) (lf 9076689871766028861448) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384921) (lf 7674674293757002055728) (lf 14564384921) (lf 14564384921)) (lf 3506487)) (node (node (lf 1351843) (lf 1008916279371300910) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 8560036925811680657422) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 8560262136579375169606) (lf 7986798663) (lf 7986798663)) (lf 123156242300952))) (node (node (node (lf 2617434119) (lf 123158187737104) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 8855401035659521736776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 101166210285606) (lf 57730333810761) (lf 57730333810761)) (lf 132507057856721)) (node (node (lf 44533509398543) (lf 123159530635288) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 6125057697579801018376) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 101166076067876) (lf 134704470319301) (lf 134704470319301)) (lf 210015244632126)) (node (node (lf 1253401) (lf 1144026466142371870) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 127552476479496) (lf 4362543157) (lf 4362543157)) (node (lf 17114603743) (lf 8560226095687728234544) (lf 17114603743) (lf 17114603743)) (lf 3178821)) (node (node (lf 3691372583) (lf 1008906384169156660) (lf 3691372583) (lf 3691372583)) (node (lf 11806208975238779568176) (lf 7674521155976508391444) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175145191) (lf 8707908156658962727000) (lf 16175145191) (lf 16175145191)) (lf 12214362166))) (node (node (node (lf 1677860873) (lf 15034122256) (lf 1677860873) (lf 1677860873)) (node (lf 97318524477583) (lf 16107962480) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 114361557975096) (lf 128107668906181) (lf 128107668906181)) (lf 16577880243)) (node (node (lf 86321931657363) (lf 123158188490816) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 8560036922513145774088) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 130852890460196) (lf 135804250415315) (lf 135804250415315)) (lf 3326217)) (node (node (lf 101715094462613) (lf 8855220876281263800364) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 7674674273965792755724) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 8560226100085774745656) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 3288653833) (lf 139650057355316) (lf 3288653833) (lf 3288653833)) (node (lf 1663171) (lf 101165136543766) (lf 1663171) (lf 1663171)) (lf 7584194605) (lf 1835203)))) (node (node (node (node (lf 1597575) (lf 1144001175226662928) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 1080980471016194102) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 7969786155846221561878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13503584177088541573222)) (node (node (lf 909820592747806859) (lf 1008900884731887640) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62126769446959) (lf 7305577260705321746440) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 127557845188696) (lf 114912724033677) (lf 114912724033677)) (lf 17114783975)) (node (node (lf 7822230220957885309060) (lf 6715398556030482104350) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 7305793433487435923464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189121973370952) (lf 8560262118987189125158) (lf 189121973370952) (lf 189121973370952)) (lf 3391789)) (node (node (lf 1288063580368977934) (lf 9372026947921477763116) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559197) (lf 130851414065166) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 8560262135479863541828) (lf 15906676933) (lf 15906676933)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 116559909863440) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 8855401031261475225664) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852103) (lf 9076843001849941131286) (lf 48933703852103) (lf 48933703852103)) (lf 62129856946225)) (node (node (lf 96217938911371) (lf 1008911879848329240) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995961004) (lf 90169080578056) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734856) (lf 8560036937906308562980) (lf 123159329734856) (lf 123159329734856)) (lf 15638143161)) (node (node (lf 118209782161559) (lf 105563719991326) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 8707800026287440527368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 9076626843361478115376) (lf 14564368585) (lf 14564368585)) (lf 3391803)) (node (node (lf 1351717) (lf 117659421818926) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 8781442890692871716878) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863)) (lf 14228357187))) (node (node (node (lf 10134560903) (lf 13422362640) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 16107798640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754491495030974873608) (lf 129753513033766) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1085498367919587536)) (node (node (lf 44533509398537) (lf 1144037460855996440) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864371) (lf 7969732104954111623176) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098997070630109380) (lf 9076689887159191650340) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140204243140798)) (node (node (lf 31337759301641) (lf 131951999451166) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511056563710617616408) (lf 78074720927756) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 17114587295) (lf 8781623053369664536624) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 100617059360903) (lf 8855301945472603127860) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187618913452080) (lf 114359142055956) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 132506789388489) (lf 129756868477016) (lf 132506789388489) (lf 132506789388489)) (lf 13423370312))) (node (node (node (lf 79791760533807327459983364) (lf 139653010145296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131404458745999) (lf 76974940848136) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035209) (lf 1507384) (lf 128107132035209) (lf 128107132035209)) (lf 7852564533)) (node (node (lf 117108525670547) (lf 1080973872201597000) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 91268592222216) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 7969786164642314584102) (lf 135804250415303) (lf 135804250415303)) (lf 3490065)) (node (node (lf 119307280490633) (lf 1008906383632285740) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371881738282) (lf 8560226075896518934540) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1990891) (lf 9076770962947600744504) (lf 1990891) (lf 1990891)) (lf 3178857)) (node (node (lf 7046750217) (lf 1008911881861595190) (lf 7046750217) (lf 7046750217)) (node (lf 11953940559313576148996) (lf 118757322850326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130307900154029) (lf 774702701744422928)))) (node (node (node (node (lf 7158066364012550996100) (lf 112161729118224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 109964048269376) (lf 15772016811) (lf 15772016811)) (node (lf 127007083520135) (lf 7969822184643240591382) (lf 127007083520135) (lf 127007083520135)) (lf 132507192058031)) (node (node (lf 112711552835723) (lf 95667712540696) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 82472499068936) (lf 7583703085) (lf 7583703085)) (node (lf 936861435992506508) (lf 1769560) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781943)) (node (node (lf 47832447000599) (lf 9371729702649489375262) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 8707745983091911983112) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764553) (lf 9003056034351061729318) (lf 119311441764553) (lf 119311441764553)) (lf 3408175)) (node (node (lf 122606218043535) (lf 100067235512366) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 6493992582353198022670) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 127556503011396) (lf 15369543845) (lf 15369543845)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 12080021520) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1144026468960944200) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 101166076067876) (lf 48933166964745) (lf 48933166964745)) (lf 62129722695761)) (node (node (lf 95667109314694) (lf 1008916277894905880) (lf 95667109314694) (lf 95667109314694)) (node (lf 131954281685164) (lf 107761266884616) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309199059) (lf 6789194542823244169252) (lf 16309199059) (lf 16309199059)) (lf 1108019664322756792)) (node (node (lf 118208171532423) (lf 109961766567966) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 8560262102494514708488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 8560172052492199690288) (lf 15101272217) (lf 15101272217)) (lf 3350935)) (node (node (lf 99517413499013) (lf 123159530815534) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 7969930266636251168782) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 8707836094666878156880) (lf 16040911015) (lf 16040911015)) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 14228750352) (lf 11208351879) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 139653010784382) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013063) (lf 107763951239216) (lf 119311039013063) (lf 119311039013063)) (lf 1085498367650955440)) (node (node (lf 1543675923) (lf 11678220334) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 9076536749378697986056) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070629994644) (lf 9076770951952484466724) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3187075)) (node (node (lf 48929945329673) (lf 1144030864188882974) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 114358605185036) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101313240) (lf 129754184122416) (lf 15101313240) (lf 15101313240)) (lf 3178833)) (node (node (lf 1035923583015338118) (lf 8855337974269622157364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624304824) (lf 7674674278363839266836) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 129757942218856) (lf 7449976939) (lf 7449976939)) (lf 1671235))) (node (node (node (lf 900803497552822404) (lf 900805697582202904) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715651726) (lf 7969624018563054534664) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262138234951729288) (lf 127556503011396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547861)) (node (node (lf 99516071190661) (lf 16107405424) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 7674638242969750470664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 96768163708966) (lf 135804116164759) (lf 135804116164759)) (lf 3408159)) (node (node (lf 972861642219094152) (lf 8855301941074556616748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 82472901722126) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 129754720993336) (lf 7852597349) (lf 7852597349)) (lf 3309933)) (node (node (lf 3825508361) (lf 9371846809433940754486) (lf 3825508361) (lf 3825508361)) (node (lf 125907840344261) (lf 1228822) (lf 125907840344261) (lf 125907840344261)) (lf 130307497500845) (lf 1080947480969019408))))) (node (node (node (node (node (lf 1138821) (lf 774706000279355408) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 1144026467752984630) (lf 7046832137) (lf 7046832137)) (node (lf 7822338331541218279556) (lf 8560027923010472411158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1080994217999302828)) (node (node (lf 1006739467) (lf 86871619387416) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 6124958618387998687240) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 127556637229126) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 69826975260727)) (node (node (lf 117110136348821) (lf 6420241643651337650206) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 7231952413996934955016) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 8707691956389057855526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309861)) (node (node (lf 103914386137229) (lf 123158993928236) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 101164599672846) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 8560181070686570725444) (lf 7852564517) (lf 7852564517)) (lf 3277173))) (node (node (node (lf 4630618117) (lf 1144008871808172048) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 14228652096) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 7674728322658879438870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1080995317913796782)) (node (node (lf 774704907278172292) (lf 8855247886883911794712) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834161) (lf 7305586267904576503816) (lf 7583834161) (lf 7583834161)) (node (lf 62127843385361) (lf 1949806) (lf 62127843385361) (lf 62127843385361)) (lf 16577896633)) (node (node (lf 100615582834835) (lf 7084369466302363254814) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 7969885227341442498568) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 135251071254566) (lf 123709622509721) (lf 123709622509721)) (lf 3424565)) (node (node (lf 999903581552427150) (lf 8855301942174068244526) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309039) (lf 90169483231246) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 8560226107782356140102) (lf 7047274535) (lf 7047274535)) (lf 548880))) (node (node (node (lf 4764803079) (lf 900825483422728208) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 139651399532616) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745221) (lf 129753378816036) (lf 57730333745221) (lf 57730333745221)) (lf 132507192074449)) (node (node (lf 44531361898509) (lf 15033630744) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 129751499767816) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 7969822192339821985828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2089087)) (node (node (lf 7896026202252887867526) (lf 116561924046878) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 8707908112678497615880) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 9076689893756261417008) (lf 1728715) (lf 1728715)) (lf 3506497)) (node (node (lf 1026919682161262724) (lf 7379517383576880857140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9371810785588483047582) (lf 127552879132686) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1908841) (lf 129756331606096) (lf 1908841) (lf 1908841)) (lf 11543273516))) (node (node (node (lf 7305658333200028598407) (lf 1835024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524510375) (lf 15034138710) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013061) (lf 129754184122416) (lf 119311039013061) (lf 119311039013061)) (lf 16443662547)) (node (node (lf 14161207443) (lf 12215091254) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 7305658325498614562824) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 9076843009546522525732) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 10330573028832560988168) (lf 6715398563727063498796) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416622745) (lf 90169349013516) (lf 12416622745) (lf 12416622745)) (node (lf 1925349) (lf 7969885253729721565240) (lf 1925349) (lf 1925349)) (lf 3539287)) (node (node (lf 2617548809) (lf 117659824472116) (lf 2617548809) (lf 2617548809)) (node (lf 581699) (lf 8707908119275567382548) (lf 581699) (lf 581699)) (lf 1071986469458493610) (lf 14362001443)))) (node (node (node (node (lf 1138823) (lf 116558835990544) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 131953610063926) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 8560036930209727168534) (lf 1630279) (lf 1630279)) (lf 69826572574767)) (node (node (lf 13624254603) (lf 7084324427007554584600) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 8559928836122088685576) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 118761215164496) (lf 130305886871749) (lf 130305886871749)) (lf 17114783987)) (node (node (lf 7822230220957885309074) (lf 1008900885134540830) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 8560117987306438590472) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 108862791794726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375401)) (node (node (lf 12617752716) (lf 1008923975818592300) (lf 12617752716) (lf 12617752716)) (node (lf 499757) (lf 118756785979406) (lf 499757) (lf 499757)) (node (lf 15638241477) (lf 8560226106682844512324) (lf 15638241477) (lf 15638241477)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 900815587817930768) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 139650862661696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 8560181045397803286550) (lf 48933166964805) (lf 48933166964805)) (lf 1974385)) (node (node (lf 918828892453707908) (lf 1008906382290108440) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849709) (lf 8707538817509052563464) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 6789149506826970382372) (lf 132505178579145) (lf 132505178579145)) (lf 16443580633)) (node (node (lf 118208171548823) (lf 8855256897381701435422) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 108860778528776) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493385) (lf 7969822198936891752496) (lf 123709622493385) (lf 123709622493385)) (lf 3522871)) (node (node (lf 1368227) (lf 13691633710) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 91268994875406) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 8781623065464292442182) (lf 6912794663) (lf 6912794663)) (lf 123158389784600))) (node (node (node (lf 4764917767) (lf 1080969471201902608) (lf 4764917767) (lf 4764917767)) (node (lf 8707655931444491223180) (lf 9371909869724328706120) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 108862791794726) (lf 48933703852041) (lf 48933703852041)) (lf 132507057856689)) (node (node (lf 26939175837705) (lf 1080980469002928152) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 6493992579054663139336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 107763145932836) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640382)) (node (node (lf 13745439023113) (lf 14228373534) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 129751499767816) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321375) (lf 114361021104176) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 6912598055) (lf 9371765743541136310324) (lf 6912598055) (lf 6912598055)) (node (lf 1441187619047702584) (lf 82473304375316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789404873) (lf 8781695132953935151192) (lf 132506789404873) (lf 132506789404873)) (lf 123158390030390))) (node (node (node (lf 40133852274697) (lf 131955623329808) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221927) (lf 17047486590) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 118759604551736) (lf 119310502109321) (lf 119310502109321)) (lf 1108019665060905138)) (node (node (lf 99516071190675) (lf 13423050824) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 8707610875103090622472) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 134151425392676) (lf 119311441748119) (lf 119311441748119)) (lf 3375377)) (node (node (lf 101715094462601) (lf 9371729710346070769708) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 8560117989505461846028) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 8781587028970692018232) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 7046832167) (lf 1080980470881976372) (lf 7046832167) (lf 7046832167)) (node (lf 1728707) (lf 107762206408726) (lf 1728707) (lf 1728707)) (lf 13429734148749317144620) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 783720896249823248) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1080987068085960758) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504384708614) (lf 9076590800270807924758) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 140203907735787)) (node (node (lf 1155085) (lf 8855211858086892765208) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 7674512142180183867400) (lf 62125695688721) (lf 62125695688721)) (node (lf 130306155323533) (lf 129756868477016) (lf 130306155323533) (lf 130306155323533)) (lf 17114783959)) (node (node (lf 1237015) (lf 918829992098775070) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7674728314962298044424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549287205854838808) (lf 8707836071577133973542) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3440941)) (node (node (lf 157234323775510) (lf 98967723868206) (lf 157234323775510) (lf 157234323775510)) (node (lf 12685058221) (lf 135249460641806) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 8781623064364780814404) (lf 15906676901) (lf 15906676901)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 123156979630096) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1080987068757049408) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 129752439291926) (lf 57729796874311) (lf 57729796874311)) (lf 62129856913489)) (node (node (lf 96217938911367) (lf 8855301930079440338968) (lf 96217938911367) (lf 96217938911367)) (node (lf 131953275027628) (lf 91268592222216) (lf 131953275027628) (lf 131953275027628)) (node (lf 131955422757064) (lf 8707610890496253411364) (lf 131955422757064) (lf 131955422757064)) (lf 135256306680024)) (node (node (lf 100615985488019) (lf 1008911880250982430) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 8781587002582412951560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 101166881374256) (lf 14564368537) (lf 14564368537)) (lf 3440955)) (node (node (lf 3557138469) (lf 15033810990) (lf 3557138469) (lf 3557138469)) (node (lf 12953575583) (lf 8560117990604973473806) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 129755660517446) (lf 15638257831) (lf 15638257831)) (lf 810734798842003486))) (node (node (node (lf 11208302727) (lf 123158724673552) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 15034122444) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 130853024677926) (lf 114912455614661) (lf 114912455614661)) (lf 1085498367919587504)) (node (node (lf 10035244958226898321416) (lf 10604478494) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 29140480991253) (lf 8560027915313891016712) (lf 29140480991253) (lf 29140480991253)) (node (lf 972894631594852500) (lf 108862657576996) (lf 972894631594852500) (lf 972894631594852500)) (lf 140203706269886)) (node (node (lf 48929945346057) (lf 139648580960286) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 90169349013516) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025179345) (lf 9076770958549554233392) (lf 123710025179345) (lf 123710025179345)) (lf 3162439)) (node (node (lf 127005875364007) (lf 918844287226544180) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691389105) (lf 118757188632596) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241481) (lf 130856380121176) (lf 15638241481) (lf 15638241481)) (lf 123158724673603))) (node (node (node (lf 110511187370119) (lf 711654513232298008) (lf 110511187370119) (lf 110511187370119)) (node (lf 7010555477762724118670) (lf 6124949611188743929864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769540) (lf 108864805060676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1675403390463279156)) (node (node (lf 86321931657349) (lf 1671324) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859460773) (lf 6789194527430081380360) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441649815) (lf 8560081975002093977638) (lf 119311441649815) (lf 119311441649815)) (lf 3424537)) (node (node (lf 119309428007061) (lf 918839888643096620) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 9076734909961325903884) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 118759604551736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625)) (node (node (lf 3825606693) (lf 8855301946572114755638) (lf 3825606693) (lf 3825606693)) (node (lf 11953940559313576148996) (lf 127553416003606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057823949) (lf 819738698689216528)))) (node (node (node (node (lf 1089541) (lf 11543085072) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1008916280579260480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 8560117995003019984918) (lf 127008023044231) (lf 127008023044231)) (lf 140203907735727)) (node (node (lf 95118293049477) (lf 1008901984243531800) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605713) (lf 6051207670890045292552) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062963875027697804) (lf 1900648) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16577650871)) (node (node (lf 47830836371475) (lf 6715425577628246376478) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669491) (lf 8781532959386884407304) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384981) (lf 9076843010646034153510) (lf 14564384981) (lf 14564384981)) (lf 3440943)) (node (node (lf 104464276177038) (lf 1008906383766503470) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592311) (lf 6789140487533087719438) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 129755526299716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 864791188308672528) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 14228717640) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 108862657576996) (lf 57729259986953) (lf 57729259986953)) (lf 62129722695729)) (node (node (lf 95668115988618) (lf 8855337958876459368472) (lf 95668115988618) (lf 95668115988618)) (node (lf 3691421747) (lf 108860778528776) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 7969786163542802956324) (lf 14295916691) (lf 14295916691)) (lf 135255501242552)) (node (node (lf 118209782210711) (lf 954873082769113118) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 8707836055084459556872) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 107763951239216) (lf 14564270233) (lf 14564270233)) (lf 3375425)) (node (node (lf 125906229502117) (lf 1008923975952810030) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 8560226076996030562318) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 8781623070961850581072) (lf 16577781959) (lf 16577781959)) (lf 116558836293662))) (node (node (node (lf 13355835527) (lf 15034056720) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 14363033686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 108863462883376) (lf 128107132035271) (lf 128107132035271)) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 123156980531246) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 90169080578056) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 118758262374436) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 48932092846101) (lf 1008923974879068190) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526455) (lf 129751768203276) (lf 12953526455) (lf 12953526455)) (node (lf 15101313232) (lf 135251742343216) (lf 15101313232) (lf 15101313232)) (lf 3244369)) (node (node (lf 1035927981061849222) (lf 9371846808334429126708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624304816) (lf 101165002326036) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040960235) (lf 130857453863016) (lf 16040960235) (lf 16040960235)) (lf 1671363))) (node (node (node (lf 109960357789828) (lf 10470227992) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 8559919828922833928200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769480) (lf 129755526299716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443547829)) (node (node (lf 117108257235077) (lf 17046929534) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 7969786148149640167432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 7231952430489609371686) (lf 135804653068487) (lf 135804653068487)) (lf 3440927)) (node (node (lf 972878684850667668) (lf 109962706092076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 6789077437138304417806) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 130854232637496) (lf 7047258181) (lf 7047258181)) (lf 3162479)) (node (node (lf 7046897701) (lf 13691699254) (lf 7046897701) (lf 7046897701)) (node (lf 112713432342661) (lf 6125057705276382412822) (lf 112713432342661) (lf 112713432342661)) (lf 1080994218402152652) (lf 98966515908624))))) (node (node (node (node (node (lf 1204357) (lf 819741997224149008) (lf 1204357) (lf 1204357)) (node (lf 7046897673) (lf 14228570166) (lf 7046897673) (lf 7046897673)) (node (lf 8412634141899923931268) (lf 9076536757075279380502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999)) (node (node (lf 2885804043) (lf 1008893188150378520) (lf 2885804043) (lf 2885804043)) (node (lf 26941189365777) (lf 6493893499862860808200) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082885) (lf 129755660517446) (lf 114912724082885) (lf 114912724082885)) (lf 69826975162423)) (node (node (lf 117110136283269) (lf 7084324430306089467934) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 7305739390291907379208) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 101166210285606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326245)) (node (node (lf 103364630315148) (lf 117659287601196) (lf 103364630315148) (lf 103364630315148)) (node (lf 532541) (lf 107761669537806) (lf 532541) (lf 532541)) (node (lf 6778560549) (lf 8781541999571487998020) (lf 6778560549) (lf 6778560549)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 810743593928343568) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 117660629778496) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 8560172038198548529174) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1144046262788374702)) (node (node (lf 918820095354028164) (lf 7084369463003828371480) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7583703057) (lf 7674521149379438624776) (lf 7583703057) (lf 7583703057)) (node (lf 184725470322760) (lf 1998964) (lf 184725470322760) (lf 184725470322760)) (lf 16577798361)) (node (node (lf 118207768879251) (lf 918834390145351710) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 8560181037701221892104) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 7231952435987167510576) (lf 14564384969) (lf 14564384969)) (lf 3359031)) (node (node (lf 303139) (lf 918844286823890990) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 6494001589552452780046) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 9076734941847163109446) (lf 7449927751) (lf 7449927751)) (lf 711652308504789016))) (node (node (node (lf 1543626759) (lf 112163071459344) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 1080980472224153672) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 1343524) (lf 48933166948361) (lf 48933166948361)) (lf 132507192074417)) (node (node (lf 26939175854089) (lf 131951596797976) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 130851011411976) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 8560118002699601379364) (lf 119311307530437) (lf 119311307530437)) (lf 1720444884563640382)) (node (node (lf 7896026205551489900678) (lf 963882481047224350) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 9003056017858387312648) (lf 35737953558553) (lf 35737953558553)) (node (lf 14899888330) (lf 108863462883376) (lf 14899888330) (lf 14899888330)) (lf 3522881)) (node (node (lf 8412526040113556504708) (lf 918834391621746740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 130851414065166) (lf 1581121) (lf 1581121)) (node (lf 7584161865) (lf 130855843250256) (lf 7584161865) (lf 7584161865)) (lf 11677491246))) (node (node (node (lf 1122313) (lf 16107044880) (lf 1122313) (lf 1122313)) (node (lf 97318524510351) (lf 131955757547606) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 1441840) (lf 128107132035269) (lf 128107132035269)) (lf 16443662515)) (node (node (lf 945853788350218387) (lf 123157517402166) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 99517816152213) (lf 7674593206973476683784) (lf 99517816152213) (lf 99517816152213)) (node (lf 1540279456911376406) (lf 127554355527716) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3514795)) (node (node (lf 10330573028832560971784) (lf 7084333445201925619756) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 8560036924712169029644) (lf 12953526425) (lf 12953526425)) (node (lf 1990885) (lf 8560181064089500958776) (lf 1990885) (lf 1990885)) (lf 3211609)) (node (node (lf 7046750245) (lf 15033860148) (lf 7046750245) (lf 7046750245)) (node (lf 1614019) (lf 90170020102166) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 123155905757200) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 139650191573046) (lf 3154485291) (lf 3154485291)) (node (lf 47833655336967) (lf 91269531746326) (lf 47833655336967) (lf 47833655336967)) (lf 69826438324271)) (node (node (lf 11476787339) (lf 7379472332187444281368) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 78074452492296) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 127557308317776) (lf 112713566560397) (lf 112713566560397)) (lf 16577880279)) (node (node (lf 7822230218758660702340) (lf 8855211861385427648542) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 8707691939896383438856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 8560226090190170095654) (lf 1777753) (lf 1777753)) (lf 3457321)) (node (node (lf 103364630315148) (lf 1080987067414872108) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953559221) (lf 127552879132686) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 9076734940747651481668) (lf 15638241445) (lf 15638241445)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 112161863352336) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 123159530963008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 8560226081394077073430) (lf 57729259987013) (lf 57729259987013)) (lf 62129856946281)) (node (node (lf 1171471) (lf 8855256894083166552088) (lf 1171471) (lf 1171471)) (node (lf 132504104607919) (lf 9076473698983914684424) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 7305658340891777351716) (lf 132506252353741) (lf 132506252353741)) (lf 16443580601)) (node (node (lf 100615582834823) (lf 9371765731446508404766) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 7969930263337716285448) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 8560118009296671146032) (lf 15101272277) (lf 15101272277)) (lf 3277113)) (node (node (lf 1400995) (lf 123158993944622) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 7969786151448175050766) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 118760544075846) (lf 16040927463) (lf 16040927463)) (lf 86871888125982))) (node (node (node (lf 4765048839) (lf 1144019866924613648) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486540) (lf 14362968150) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 118758396592166) (lf 57729796874249) (lf 57729796874249)) (lf 132507057660081)) (node (node (lf 44531361882121) (lf 1008923974476415000) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 6789140484234552836104) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 7969885242734605287460) (lf 119311307415701) (lf 119311307415701)) (lf 140204243271902)) (node (node (lf 31337759301653) (lf 117658348077086) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 130851011411976) (lf 3825639449) (lf 3825639449)) (node (lf 17114587351) (lf 8560262124484747264048) (lf 17114587351) (lf 17114587351)) (lf 3260741)) (node (node (lf 6912663591) (lf 105565196386356) (lf 6912663591) (lf 6912663591)) (node (lf 1441187619047702576) (lf 96766955749396) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257865) (lf 127557845188696) (lf 15638257865) (lf 15638257865)) (lf 12885450816))) (node (node (node (lf 4899086345) (lf 139652204838928) (lf 4899086345) (lf 4899086345)) (node (lf 131404458762415) (lf 123159665344598) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595131529) (lf 127555697705016) (lf 128106595131529) (lf 128106595131529)) (lf 2007157)) (node (node (lf 117108257235091) (lf 116561655595080) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 9002758780282980319240) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 6789194543922755797030) (lf 122610110881991) (lf 122610110881991)) (lf 3440913)) (node (node (lf 119307280507017) (lf 918833291573231660) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 107761535320076) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 114361557975096) (lf 1990887) (lf 1990887)) (lf 3162467)) (node (node (lf 3825524745) (lf 9371909858729212428340) (lf 3825524745) (lf 3825524745)) (node (lf 1613893) (lf 108861718052886) (lf 1613893) (lf 1613893)) (lf 132507057873101) (lf 17046683715)))) (node (node (node (node (lf 1597579) (lf 864785690750451728) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 1144037462869262390) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 7305739397988488773654) (lf 127008023060679) (lf 127008023060679)) (lf 132507192090799)) (node (node (lf 95118293049483) (lf 7084333434206809341976) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362477613) (lf 8559955857719852957704) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 130856380121176) (lf 130305886822541) (lf 130305886822541)) (lf 17114783927)) (node (node (lf 30238650343447) (lf 95668115193886) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 7969876220142187741192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189121973256216) (lf 118758396592166) (lf 189121973256216) (lf 189121973256216)) (lf 3457325)) (node (node (lf 157234323775502) (lf 1008905284254859310) (lf 157234323775502) (lf 157234323775502)) (node (lf 12685058205) (lf 1163278) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 118760409858116) (lf 16443547845) (lf 16443547845)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 1080959575597105168) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 13691846728) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 91270471270436) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913457)) (node (node (lf 783713206178758790) (lf 9371810764144247308312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 96766150443016) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430984) (lf 9002758795676143108132) (lf 131956429430984) (lf 131956429430984)) (lf 135256306679992)) (node (node (lf 118208171532435) (lf 9371810767442782191646) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 9076734907762302648328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 7305793455477668479024) (lf 15101272265) (lf 15101272265)) (lf 3506491)) (node (node (lf 3557072901) (lf 131953073193006) (lf 3557072901) (lf 3557072901)) (node (lf 17114341567) (lf 101164599672846) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 134153707094086) (lf 16577847527) (lf 16577847527)) (lf 819741998096760862))) (node (node (node (lf 13355786375) (lf 1144024264971190288) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 131955624083568) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 1359910) (lf 128106595147973) (lf 128106595147973)) (lf 8892402629997261095088)) (node (node (lf 10035389090457605750796) (lf 123155906789406) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 8707601867903835865096) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098997070630109332) (lf 8560262117887677497380) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1148553160883421374)) (node (node (lf 48932092846103) (lf 123159530684446) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 96766418878476) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958062288) (lf 118759067680816) (lf 123709958062288) (lf 123709958062288)) (lf 3260743)) (node (node (lf 819750800901554310) (lf 109963242962996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 869299194305118384) (lf 1212436) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175145161) (lf 134154915053656) (lf 16175145161) (lf 16175145161)) (lf 1144024264971190307))) (node (node (node (lf 110511187370117) (lf 810733705034629144) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959783715651750) (lf 6789032397843495747592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7969930299079227113608) (lf 114362363281476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662549)) (node (node (lf 99516339658901) (lf 14362574934) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 7231916385199915925512) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 8707655927592038826022) (lf 135804116164807) (lf 135804116164807)) (lf 3473689)) (node (node (lf 119309428007049) (lf 105564659515436) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 118756651761676) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 8707908139066776682552) (lf 1876069) (lf 1876069)) (lf 3228009)) (node (node (lf 3288637449) (lf 109963377180726) (lf 3288637449) (lf 3288637449)) (node (lf 1459221259480481796) (lf 130851950936086) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 132507057823917) (lf 864774695634010128)))) (node (node (node (node (lf 4630585349) (lf 116559775629328) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8855337980866691924032) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 8781478923887937257494) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140203773485231)) (node (node (lf 112710479093893) (lf 7084360455804573614104) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446957) (lf 6124994647185017716744) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062962225558880396) (lf 130857722298476) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140204310192311)) (node (node (lf 47830836371463) (lf 98966650126366) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091735) (lf 9076680864566774104072) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764505) (lf 127554489745446) (lf 119311441764505) (lf 119311441764505)) (lf 3457327)) (node (node (lf 122056462221454) (lf 7379562416274619760686) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592303) (lf 7305649321597894688782) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 130855037943876) (lf 1892455) (lf 1892455)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 12214255632) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 117661166649416) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852101) (lf 114360215797796) (lf 48933703852101) (lf 48933703852101)) (lf 62129454063665)) (node (node (lf 95668115988614) (lf 13691453464) (lf 95668115988614) (lf 95668115988614)) (node (lf 7717969971) (lf 114358336749576) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 8560081973902582349860) (lf 16309215443) (lf 16309215443)) (lf 134155989614776)) (node (node (lf 6715326495144419672198) (lf 8855337962174994251806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 8781623031379431981064) (lf 35737953558581) (lf 35737953558581)) (node (lf 8265118743802991411352) (lf 7674737344151785357360) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3408193)) (node (node (lf 810742502000967812) (lf 1080987067549089838) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819226783) (lf 9076734911060837531662) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 118761215164496) (lf 16577781927) (lf 16577781927)) (lf 963857187447791646))) (node (node (node (lf 11208417415) (lf 131955086458896) (lf 11208417415) (lf 11208417415)) (node (lf 91277957880799342247591950) (lf 1835220) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455614601) (lf 114361021104176) (lf 114912455614601) (lf 114912455614601)) (lf 1990771)) (node (node (lf 12013707411) (lf 12080873524) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 6494001586253917896712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 8707908128071660404772) (lf 65426915254343) (lf 65426915254343)) (lf 3219847)) (node (node (lf 48932092846089) (lf 9371909846634584522782) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639129) (lf 1146892) (lf 12416639129) (lf 12416639129)) (node (lf 15101264080) (lf 7674728341350577111096) (lf 15101264080) (lf 15101264080)) (lf 3293521)) (node (node (lf 8486322024707295297670) (lf 1080976072835465268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624272048) (lf 7674737328758622568468) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906726059) (lf 130857722298476) (lf 15906726059) (lf 15906726059)) (lf 15034056867))) (node (node (node (lf 900803497552822404) (lf 123155772538904) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 76974940848136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443753096) (lf 1605700) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443416757)) (node (node (lf 117110136316053) (lf 15034122396) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 8560081958509419560968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 7305739406784581795878) (lf 122609976533143) (lf 122609976533143)) (lf 3473695)) (node (node (lf 7969822186296669536392) (lf 1008916279237083180) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 90169483231246) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 134152767569976) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 7046733833) (lf 116561924243510) (lf 7046733833) (lf 7046733833)) (node (lf 125908377247941) (lf 6789140491931134230550) (lf 125908377247941) (lf 125908377247941)) (lf 1080994218402152620) (lf 100066027552784))))))
set_option maxRecDepth 524288 in
private def p23003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94a78dc0571c613c6631785c887eb00a41fa4f17802a029278ac5b91c993c4e2ee85fc8ecf164c3b34f118572380c15d4e0587723812787c48309393c36019846d02dd3c2e0a2801501751b5e2a786d69e13024405d4e4380f2001405d457d835a0cbc7214325835a0c942df81d883bb06b40ee44f38b7a13ca1fac3e30afa0fd2783ce810a8e03942624e2f80c638ba208c5a308213c1604685469e07017471841dd8b7e077227bc4fd09ed132626485468a030fa4030850108493c062d9842387d2015c2114eff8c8e176276fc58d1dbd3bf62a5855c9dbf133c76f47318f361cc41b94ef5876e0f720b9c1731de93bee1f485b308c6108a3b1c1ad0ec53be634e83369def00bc03c4ef5805e01fa204c3e708113bce2b286249ddf0dfc13a478f86f209d23b3c3e700723bba3a6c2eb05ca0e0228bc74d0f1e1d9c28b4ef184d63992777c497080d123e247854689ef13dc2a34eed8b4e1042099c13303010cb6346857486530ca419683809dd7115c2ec41dd864a0772774c5dd0c493b7e1f38ede9dcf086c1c04ee5830a0442771c01f0a153b7e01e8ede9cd716d47354ee1835a077276fc46b081116ae1f285ab09be104a76ec1770101160e1e18553034113c611f8235070113b627884ed0a8d142e1f1858307e9142628485410a1539160318e449db712e428346298cc6165c2ba433987ce18a20b7c16f1d090cde19b837b06713b660038003027d3b5e0018140883f0fa420f4ed580ba108a181c6950d2e050a17fc30306ee0bfa769c6c91da337b40ca4ecf8a9215623b1c0630ec53b3607c84d689e713cc20f4ecb877a1b4a764c02d00f200340544147828e2f440ad8c6c828f05640af8bd48287051c00781429cd31a5c7344ec79d8e3b2462181fb18dd3b260ff820718753b1e5618ab903fa2aca762c1ab006e06fa761c34f06820d2c4534ec19d822f54636814f17e53b067608bd102ae2f22760c15d02a22faa75fc0dd02113af62588ebb8a6e157a302c015013237f2300c6050aca18023cac7950e2f1e0c38b4eb9831203746fe4eb78b36071a75ac4cd0a8d3ace1ba83218a9a068a18ec321063a0e020efc3bb077e077a758c3b906613aa606e81409b7b36f46dc862f1b751c4e75487129d5f03740874ead811202ea755c08901513aa63c9879c9c1b38342a34ea781e6062a752c7a30e730dcc3a487388f3f0c4c3cf87298f161ca2751c54d0ab13a8604480a69d3f12ec3364e9d811202e274dc1af042a006a74cc3b307ad3a5e00885749d2b16b4208c3e508211e163bf87849d270b041c04e91807a042a747c1ad0b7615d273fc0e509da13123b5c0511cfd1d7e3b5875e8eb71d543ad4e8d801e005405c4e8b87ce11b401984089c53069c71481b89d130e7c1e54e87870e1b0a1f9c3e307e51d563c687549d0b014c03d4e8387161b0a740c6650a8d39fe109808f016d39f606e810a815b154c1e186d4815702ac00280ac8edf0eec3b74e7b87f2126a34fc54f0d3e1b4a73cc3a7022e065272ec39f1cb91b8e2a583e1876e1b52089c6e30df90436086800702250f7e0d580310b320bbc0e2408387c20dd41ef40818106000c04046df807a101236ec0010dbe1b7273bc5e1090939d6046848b0151109e03084269ce71a3436985410cd938861558e208deb1e2c37a442787d214042de84268daf0f0436b4e718b1a100a737c58f0bb1076e0d681da9cd706b47354e6d835a17040ed4e6b86460772734c3bd0da1399e32486268997132c2a34e65835a16d40ed4e6385920e02730c2c10665397e01e810e9cbb0e1c1e7472f8efe1cba0ebc1ad03ad10861f484209cb712e42a34e5988ae395272bc4910c9e12d23bec78d0ef91d462cd803f080d116e3b58750884313d422d84209cab16cc726470781be0e02370c6e10e0d394e134826507011da63bf87689ca3024405c4e4f87d21082726c3e90845392e2dc85c104ed39161f48e449c93181c13d4e478bba188a722c5c10845390e2df81dc9c8306b40ef4e3f81ba04fa71ec4ab0ab138ee1cc83d09c73040c079801a9c6f03bc07e801a9c6b084c13d4e338b7a38c61f484269c5f0fa42e084269c5b06b42e081de8edb12ac24d47638b8207723b0c7930e251b8e37187608e571d8c3b6872a9c570e4c0c64e298ea21dac3824e27842609da712c56f0ae6188a711c5630aca188a3c0c06b156d1b9637287809c430e441eb4e1f867638761bf827e9c37027c0c64e19835e06c41c04e178426093a384c7090f1a1d2a70ac37904fd384e028807d000a02e2708c059017137ee1ce8dfa9c031b9437880d68de738041e546e78dce1bca707c0b50345383607281a08e471e4c3914e0b87d60fb42a34e0985c6380a703c3e90b7201842114e058582380e1098395070138063c8873e9bff0e5c07b818a9bfb06340c48397021d37ee15e83129bf303fc0c1476f82560682314c5970811189e313856d0c5102fe0588b82817b02f400680be8e8f1e8c1e586e98dd21d1a36dc6db0ede15826fbc12f03011c7e3c1871e8e331e6c38c4df581ba006a6f9c4b909ad1e463c987909be3014405c4def8e7a1be63cd86f89bdb1e84380c76d0e011e663cd87989bd70e3c1eb4de9872a092a6f3c7990f361cf26f2c0a307a70e640c643d181f2062a1b5c3d306d60f426f1c481093137861a3839d07a1) (q (ReplayFast.packedGroup 6 0xbfa66fcad719be07cc65a45738b2217fc2b98680838f16640e3427d8d2a153c369427984fa0df413c506981f20622820c3972081419e30e905ea0cb03e426a506382620602830c54b20bf0f0436a505d9bce1b222acc5490a4a156282dc3b706c141662a4855aa0af05240c04fa785f219f47d350558b7e0762829c3b707ad414607584c101cd413e1d982b4a09b0ecc825c367204541261408feaa06b0ebc344903486c30e3c1b083daa08f016c0eb50458a021e2c19946cb875e1b2a821c3b707b5410607b8186a07f16540e14fa9841e3ea281ec0e1207719a426250398646017c71f50378cd63eba81ac1210d9a37b40cc4e49815e3922819c7310e2208ba818c36307b540be02f81d69ab733046ad902d8b2a0702815c6970da51cce3948732a053072c12d502787263f82812c4af1df9408e1c983daa0430ecc15783dc8e431cc43904725841e0a2411847158e4a1c5280fc61d1cd1407629d855ea03715242ae4eb183a63ac280cc5f70be215d280bc3a30d9140561a58e88a0270d2c15283caa0231834365500f8b261022806c5450939402e07f84d6a013152c2ad500787a6062c01a809701d6006a802c7290df9400e2cb8406a00316ec0ec4fff8c3a0f0413b805b04f53ff62a585589ff712f40734ff983ca33d27fbc36707b53fd62ca81c49fe703dc17e4fd587220aac7ea4ff189721412188c1cb06213fbe1588fea9fdb1524292855a9e573cac24e4feb86ce020a7f4c4b50abd3f9e176803b0389145e2db85169fcb0ec41ae83d69fc715343b74ea58d120af47524fe187620d741ed4fdf8b7a107a7eec3d706fa092a7edc54b1f993f66082818a9faf1524291855a9d4b3a943664fd587660f727e9c0e91e653f4634486c89f9f0af43984fc98a923f227e6c52f0ab53f2e298855a9f9314642ad4fc79c463e8a7e2c5b503b13f0e2de84229f8312142a34dfb89ae134c01e8dfa9bd70ec41aa8dea9f7f00ec0df4fbd86ba020a7ddc1150d060cd27dcc58f03813ede0308e4e9f6b0ec41ad83da9f671bc437f4fb182d23aa2783c58f0062070a231c4631e0d37d602c8df49f5f037c1664fad8a961b4a7d5c05d1e293ea6398871104613e9e01b81c29f4b16640e04fa38b5e1762775c58d1dd53e4e2cd8f929f1700ec7c54fa18aa2068a333c66705993b9601a8ee49ecf166c01f8f6685ef00ec2cc82f703893e7e01c84049f3b166c01f840a9f3708741c04f998a8e03842624f9784d60ad27cac2ef03893e4e01f840889df13bc27485469f2311543c14f8f899e1b7a7c6c58d08ce1e0a791c03d1e451e0e01c87829f17163c17681c49cb3018c72c4f8980c239522c3c58707e53df62d98f7c9f0f194423385d89f0b12042f24f838b6617627c0c2c106693dfe32882ba9efb117473f4f6980be3da27bdc23307013de62cc81c49eef0e5470b4f75806201547b44f738b1e070a7b8c5410ab13dbe02980789edb19fc26d4f6b82d201e27b4c5b50b1e3d9e77081db038a38140e14f658b3607127b1c37d049d3d8623986510bb13d7e019846900f93d762cd81c29eb708ec0e14f5980a605b403c4f57806206fa7aac05500f13d4e02b846300f93bee02b8efa9ea300cc237807c9e9f0e5c0c54f4d84e202ea603c5f90cad300e60184e1180d3d2e2708bfe9e930b0417c4f478b7e076a7a2c21b0ae9334e33f867d081517f6268840a8bc715b42fe408b8bc6022c10e4c0199a630027a1c3b507b93d0633f84d29e7f015c03c45ab822e282228ac5ab09be145228bce250d410fd628b83f4823b16e47184001823a0002027c74b0eaa013a79ec3c30aa6068a79dc37506753ce60198f378b1a101a79ac5430ab93cce1c9818a99b70ed40ce4c0789ca336a601cc0309be301a28ac7570ed21452798c05500f93cbe0d685bb1dc2006c796c2c701cd3cae2a185588f1b01543c64cd389c2138c6694f2986be0cda793c54d033d3c963b985c897cf30f462084e117cd3c8e26883389e43015c7274f0780ae1e2277fc4830125387e1dc8e1e99c318fc31c8ce09ddb014c03e4e0f8d7e198c35e4dfb8b26101a3cdc3bb06411e4e2a084d68f1b09b42dd81da8f17170421247898b6610923c3ce0b1e0d1e0e1f38f208eff00b403c477180a201e23aec5af1dfd18a61f386288373069c0dc43f187c60fc21fbc3e307ed1d2619f8dfa83a306a40e8441387ca104a39dc3bf1c1d10561f2841487eb11141fa472d8e921cb2375c73b0dd51d663c187588e1f1e0c38746f18f061bc2392c78b0e491b663c986d88e4f1e6c39347378efe1e2239ac7870eb900063c680008ac31dc42b043738e6e0dca399c73506e51b66399837280031b640004ed58ae617fa75bc5b9083d01260248eec9d2b14647674e7f87d23b520efc1ad03bd39de0d58eb687db0fb473f404f809e3a521f5c3eb1ced1b7e1f386de9c430ecc710442180c21082738c3e71ce139be2da8e6e843b06bc10e41d9835a0762242c3eb0909071e0d581c6838b06ac0e241c1835607020e1c1ab038510161f3840488170f9c205442587d21092166c1b1059913161f684c4837f06ac0df440787ce101a201c3e7080515f602f857c8a0316f42804e6b80be39aa778c05b1de11a7e1de869e9c5b018c716475187ce1d42790c493080d3c7e25c85029e3b048c00d42538cc61a82126c24d06f2) (ReplayFast.packedGroup 6 0x3864368821321da11b419646d78d2a1b5a236c1bd0aca15ac2b485d50cfa43dc2ce846d1d8d1f36161801a8c43294431085fb037a175433e90da8c43187c31083c11c0a19545d387cca1f7084c1ca80a31c060944173818ea1070a8c6334ba7868a31ca3bec67d0d6d19561ca8e031c320b142ba423d847a28a22efc1cb174d08f653689e721f608f432a85df0566177c88e83590ef9177e30e85df0bde17d425691110c9a417c1b6854f06ca1a3434986ab0026444c03c9082a22312b430e91109fb30e1c88f912107991d161cb8fd91c36062c39d86050c0703c400d45df8c3a0f043a2864f0c9a417c1b685410a9e1a9434986ab1e36164c30185df2226102c3a684d6a2273c6c0018033210738c423e47458c3a0f0482f836d0a82444c1e083590d261aac89185df0c06420c47f46e78dce1d12891c277223209ea32aca6d13ce43ec11e865522460aca10ec48109060872892cb8116fe079c5c7510f8316443c0c651238c3a0f0414080ad22453d1670c8f450701448e1c3833d06ca0d642eb8653095a444c88f83c922431cf437c8a0b10fe39e446b511f87420e744955113872e062c0c682e5006a0e0410c80a88cab29b44f3865522254476148829d12d13dce01b8f729fff0e7c7ff477d86ca1df232aca6d13ce195487d511b80ba11ea88cc05b1dc1443e01a80a89c1306340c580351d55195630e85d70ca915e64d1828d1706268c4f9904703960a34624423d945215e42f885f71c12190c11e864f0c9a0ab405680bd0ee6443c1de911596fe2e3c0ff81e71502441c5c0510f872a1b4470c86ab221e0cb2888c5d70cb53ffe1ce899c9c1344541b28359015a382488883c11c69382605e83c1042638247ff8e9c802f154c1e181a30c26386400b808f0aea445e1628380a22b1874889c36506b24446151877ca21f0f9c1f484748efb3c2c3be510d8162065a875c3811c32427e10b85748efb02f45c18773936a02c44a846138342068c02c80ba8b4301e423c45798c5a10a42eb82a318ce427c6518c9d194a16842bc85db0ee61df4309509f8bae43ac1ac83650c9240046488c9d18ae3c2c84f81e7172e311c062823b16bd3dee6f783c885c70e541718f7a9e17154c1e190b50342068c34a80591e15442e00a8144a21319a42ba50fba1f628a278dc47f1e3611d2883c05503ad43ee88390fa9c13084c1ca8e090491441e1519103054643c41ca82a30782380c1728c670486063c47c5105856e319a881c2bb18cd4406154829d131d43ee87d82a3057629ac4c485eb18c943fe082818ea1f70a8c87883c114a243ec47c50fd8c4215d287dc213072a028c70182e304a139761488e5ca1f3085c7c250f78d7e1ae42ea832ca1b314cc86c50f58742065a879c3990146093a878c2b918cd43be0588117032543b630f8f84a1d718741568654a1d30eec1c04f5b806e3d6a873c3971fb143960908194a1c7151424c50e1872a041486fc0a3031d437607f84daa1b70fec2ce50d987f2136a86bc57521a2075419950d58bd6328a869c24d04a2084c15c50d18d221a6c2ba50cf872a0ab40de82130495433630b861b0ae942ce2398f3087eb11141fa4605800a1812849c67f212540461d6901083bf018c0ef45798b4215e2149c2910525419625c90649fe70e5c7f94f878b1a3e1a7e8c3a91fa13c6629a90b29dd7015c78c45878056161a771c5b31dd5142e2238ee2805300a4285503982d640e27d8c0531f6113ce1f484f29d070ed419046f38de63a0a865c39307a1199e17486668bfb165c2fe4f5d807e3d7279cc46f1e711e2e031878a9cef00fc73b50c9876a41e27e5c54d1f95431e0c5818d011238e2849c2c1020a424a862c3af0d91430e348869b21093b2e2a58ecaa18312bc2ab50bf870a0a741e450bd820a19fc26b50078732401a85dc61d015942e60cb8fb301b142de08c8194a16b154c1e186d2a1671504805c67f201542c609583bb06610db61e0861d0da10cb6349832c862f12342a34315862e0db418a41df8b8238c42a881df0341199e06f86669e33117c85045fd807a17f22bcc5791e313c062378f009ecf014c06e816902892ec602a85bf1ecd2a1e5438bb1040a07cc5d34bb1976207ac5d54a87950a2a1c0f68a8ca15f2a140f08a8297372e6c5d381e5150d42b614683ad04c142ae0018e4ca1530fe423f508980b2052274bc5892111004e0098e96a11b119c84650a786b20d940a14247806e091a81fc03f207d165632685b5212d091e2ca82470385429635285069f0719342c48f82a14716dc31245ff8ada17fa81fc23d207d3e562cc8f94a14300b403e509f84e202f284ec05f0646075a84dcdef079939b60318e6ca1331cfc1e447178e2e1d0a84bc5890bb1422e2c9803308d2422a84ac02f02f920de41b8293102e0a244264293850a0a4c4114837902a20dc14f882aa1270d6417e5091807a3afa847c5dd1d1d42362c9908b8922101a844c64b0bb10fce71483f2a10f0e841e650858bde17d42ba50838b26164426950818e521d027b6c0910a8d041e0838f6ca0ff04dc09d801a827b0eec2a8813d034141f61dd812b033941ee2a8812d033d41e62a8812d034141de1dd8139033941d60c78f23094141ce2cb8f23081241c604f818ea0df15142a18506a0cb147c832506d9b1a2cc42188da489d713ac2a3506b81ee))) (q (ReplayFast.packedGroup 6 0x1d060ce80511c85023e1a4808e8e33341c57981fb19711b960fe8c368d93072c1a48ae08d0f005c514468580a60512320c02d0491008610982751c4e02bc3038021032d184680090550da1183e00381448b4b09ec13a85bb0b0b0154770457b83ae411c02f819c857f0e541ed42719aa6353c3178d5084bb183488680219bda1b2a00bc3c7002d006634b90b4802f005c1d1838700320cf41e6873d0df209740108e8f06b209c415f8de5140639e44a442bf872a0efc2c242719bca230200cc25d1d1e15ec639401784e20cf474782cf0032097400b8021054602041b587430dca29ac15f806b1591161670182e5224109c6747825d04e215ee7028ba884e33a3c0108017059e006404082a304ba0dac3a186e504e2452c15fc8d3118222ec1e090fb0b8e12942f3864084e30204468913300d609c417f810514e109c657a8395047643fc538425d802e26fa108c3bf1c05059e2fb90ce802f0a8c89d80168277027412440179d1e0a8c00b88f106b20e541c383a3079e1d0437a87430e1e1cf43cc82c1226e0bec17e81b301d223140358351041205840e481150d920cda00bc2a3070e00841ca8e8f1ffe2ea41e4873d0e861d043cc87190e4e1c3c37a8017118a01ac15f8081027626747e889bd0422059c07489ae8423143c13889ba827701ac505862d1fa2072c10582090422069c2bf8a6502761f5412e413b95e638b40ec81d702762cb42b180030a3a10bc2048b20857f01ac4da8a0b085218b40e5820b0412069c2bf82110fd209762bd86c70622184415f825c8af71a14343825d8db63c92108c2110c1e0972138c4b9217904ee82a8e2d03ae017c28440179ffe0a8c1c38e8f17520f2439e86f90042379487388c514b6005c4dd8a0b21de2542014cadd03ce2d2a010c2a30041009e1ce8347079900860108c67004e381415c40279d1e04ec6338ba918e62e9c65388c500d62b247ec80810852087c16783bf1c060b8c1728c4717ae161401381b90e0a116c0148c7f00663d643b8819c827743c4010d13b21d20d648748271067a18b41d18e8f070e0f24633873d0df21e645d38ca7027601ac56480810852175c64e857b220e315c0d481e70b4a311c2e482ed037608ec3ba8bd70ee23d6403c8b5f172e2fec02080570042021464580db07ca1b7209dc89d115a44347e881cb110e233c62b855103ae411c09d819e86e3096c1b8830ea1d309c48a482c107463a3c1ca8387079e1cf437c8ba711ba0bec88690f7046643a446b51499d1e2ea463948f194da3a3c00b82cf0032020405e877311e22a025d4c351068a22b2478c06b00de22ea138ca6d11e2319c1ac8ba9078211c474788f1067a3f641e085530e7606840d1814504e21b5a478cba91c0a3a3c167801910fe23c48a4806d01022ae28a5c06b15712ea65d490f0a29321fc1a388e6a28f0b0c17d4ba994da005c5d4514581022b22776ceed1219450e3138ca4a28319fc07f82fea27f26ec0e58a10a22b44547e28b80a27b0df4128513b855a319a89cc05100b205ea896c131083214227ddd0c51f760652893c545093d1f360d887cc9c931b2c7248196a243437c52851138782154c0568271034541c615691388d931a0c364505f80b6076a78ec4a301b1085e10b8380837b0e540de867d05f51b9e37380d8935f437c4d7412982523c72785c05100f93bb60cb80b112d13a3e6ff88f89c0317ac107822e975302f43b98b96972b072c5d44a599c021bfa3f0c0bd05662e0a3efc1231ff51f0633785e70d851df66f781948d3f060c776817c8c43147c25c8ecc88e30b0c701431984b60dc418c446d816a4482185c10120e108f605883ab032d023e5c290471895005e05683c30aa6023c00b401988e229b44f3823d08da00643108773017a175c5c78b850d3e2e5435e852702862dec185835111591a7e34981d903e22e02310ca6d13ce08f4236847100323c2a2fac1a30112184a00bc6190c2a0e541e185530346184c00b8089072a17dc0de8250811f068c047861280330ef416085d70c4239a434b877d0d7a1a7c30a8619216a0ccc19a853d00263a3c00c81408b4337bc1e7447188da29b430e83c1070e08f44f385d72176188436b8e6920be0db488f85430d2611c414087c1079e1cf437c85a10a7a1afc337867d0d86179c2fa47c18502187485d8e69223e0e1c3cb86e9225a0f222fac6530fc212b43ef45a18d2639a488f85d706061f0452c84ad0ca617bc2fa908500260f9c00583e90b411f8632984ad0fc244ac2f2857494b323045018a59068e444a238c36d0c3a417c85d86d70bae196c256913913120a742388f1914a911c6893847118b2318c1038ab6a2730db4349861d1cd20f041099122a25f0e7c1d08918937f43c414882a9137d3bce2b18ef288db11b489751378cfe297a89ac05f03b544ce33f8a70a26308341c0512f8572420a896c34514151fc66528c9d0c5e328a236ca6d13ce08f423647c18f821fc485b87aaa2570dfc1bc8f44a25302e413f51278d2e0c0c62c8c6117d2055c45688cf0242221a890c0b3003544460d08e0d028911b62369110a227046c5f55111a202440a87bc87f06a23162876c2fb05fa436e01d81c29ce725cc1a388928c430b1433c8e7288db18842368a50974f19fc47f446d872a0f043688e190fd611b42f985fb065911b63f583950782) (q (ReplayFast.packedGroup 6 0x39e22ccc59912193bb61b18ba89d631be439e887f11d60d1c85f4599874e25e42cc8893070e39ce1e68def1cf12ea66558e8f18e622ce5d489f3069222ca655c08f071e0ecc1ed42679956319a0d8c3bf072e099c0d883809cd3086404c8efe8447088c3614e438b1e162c17f4caba20225e41508a3496fb0a8c14c897894ab181c057827886171bd437e42c387f2135209cc1391d6106c616181b10616382c23641af835e06b413b47958f2a1b0a196d005061d0be617c832d0385263e0288e9c8d9b1a24366467d858219f433c90d692bb12e428d83f909a504d609c813500351f0e327805f04e91bb601a803705fd198e14c82a7131d193e13d82750c8716ec7704629800602ea301c00500f1023e047801719560acc63345e780d622ca047c363011d0c2e1cb830a8b3339cc4bc4591870a0f3a1f0d0e7072e37fc70d86050c063d3a10ec67f04390ef6873895686e70ebc37c87991f750dc61de902a865b0be42cc82fc85d31804632408f811e3a3c63983511189023e0478a2884b7447482f89a2843b04147ec408f8106005c15a88f9072e410c04741b386922df207bc70106e5023e47c808f01ee23140d988f9072e2b8c00b83db12320dec1d890ed1256158c0e5834903b2312a0d9c8f9072e0f6c10e88f9072e2b8c7218ed3041e023c00b8cab06f60bec88681b30df60e343b0822d04630254715421d91f2023c07b88c511f20e5c03583db06f60ec417e899d01d2045c73c8349031f1bf437a816081ef3fcc1bd8360811f23e41cb8ae3136a023c07b83b720a6386414086430c9e1dcc1f086d10a86198c769818f0f8625242f7832c831f083c1cb8e190bce0eac10e809521fe295434985ef0c52126a07bc8f9072e2b8c4a888f9072e2b8c4da808f0bce3b4c00b80f70462025487f80b1041e0a1c721859105d20b041d8910d0dfe1c7c12d81c906660f5c331869d0d3629542f7818f00263aa2174c0b1041e0a1c721910d0dfe1c7c89f825a846302c410782871c8608761c682311e4a1c42047c01711f20e5c571895d012a43fc04783b706e225240c782e90702087424e849f095a41ca1b8c95d11f20e5c57189b5002e03dc04a808f076e414c14087731ede1bb44628a511dda063c25682e9093a098610e8380811f23e41cb8ae312a2257404789b5041e3e9c47c8e69012a02c41cb8ae31c860dc416083b1221a1bfc378871f04b609840e4860706661a8c32984a300d603621b8c0b1221a1bfc37e86f10e3e1ca4130860706e23bb42eb84ad0ca50dc61b88a029ddb01ac78e9074811f3e9c47c89b51cd20e5c5718e43002e264400b88f9072e2b8c77686fd0e521bfc38f86f1121a02c403580d90946023c1b88973058244c412d90ad0392181c19986a30ca50dc608b81cb06920dc2047c3b112e6072c0474fa7851a26d2734c01701ee23124aec0830502005c47c80f7136a0e5c57190410cf2020c140801711f203dc4da839715c60edc13e8e190ee623147d387c3065a18547348611028624ac0e5895c9f4f3e9c11e50419c8623144a880b11f4e44327d9c06b01a93e9e0358fb281ef0e5c07b904106c20dec7d34fb39f66035282fc291050e25e27ffc3a3079d3fe6107822c9fb314746f94f6f87563c9637c81969da7005c4c44ed18a561af264acc950669390e1d583ad12c532fe5708acb03fa2baa196c67d0aea0cb430c86d08fab1f5455c8c4b03e631ba655c28d053225a2566cacd197e3fe457f4acd959a07cc0ff8caa9c5b079c6254ded80a2015413a4d53825e3ac2660c2a3051a268a5e2cb0319f607946604acd959a079c56f413b872a06ec09d4ae3876a0f6a15fc3af05820ccc1eb8683022a3b4a12ec543012e024a00bc017057e09741d98a2894e3080410281eb1a0523460f48ae2861302f45bd425d802e0afc12e83b71451097600b8a2906c6020c15f83b5076209740ec9047220e16d45e2425d857e0ec41da82b111a20ac415f83b507620dec1ca8c5704ba072c4e0425d98ae0974639830903960c1c0f881ef195224645388c9d15921a8c0b482fc955f1a2408d8aae8e830ebc76886ca8613315c1848c72857f005c15f8a288af714ac2844579885e2c8a15fc363057d00861d78020857f388415f43d785820cc215fc017057e0f5c1b1857907ae1d041ac857a8ed701ac54d457993460a3449a80b1072a15e45c182c106ae0e04459876b0f0135460d080590345285603c877f005e061a3bac053027d0f5e00b82bf072a0f5c51442e3805a01ea15fc2bf0e82005c1b18359134607240eb904700be067449a80b105c64452014c02915e51d0615f8359057e005c1b189a313e6072c1b288b300d62ad43a08935142a02c45c047418e823d640298005000e1dd40a24ca795062a240fe8a8c992b16fc82f4bc58ee62a3c5e28207176d28560288a1500f12e9e028807d142b001405b49bd80a23ab24aec88712ba0d2408d8c0a84bb0974468c9bd1339097612e889d123201ac1a4811717d62ae476c8f6e84bb28541d28c4b06922344443825d11a529c61d78c21032a0c2438087a1218928560e589bc937f0ebc7e881211da126f650a892b142e26be1d5825c91e323c40fd81ef186d23c655a88bb83c62aca3eac7d503e207bc56147d598a2081c55a4687992a325c3178c92857f0afc34342e785ce0e023bac5510c25) (ReplayFast.packedGroup 6 0x102a8a5c3a1216d440e02f8ea8884b018421240a5801a000c0524b8b8072101a307c60f22062a040698b8aa26707fc0f28d0e9a27267c58b913316752ba66898b3b03da2ba28a4c54509ad44fe1bd837505f544ee00a800701513a86070810a8ddb1bb475050ff872e43fa67ac4491b1529c65388cf4a26f00e4204499f933e364c2188daaa26710bc592499f887a11246c1480990120a8c4cf5131870e3ffa890c1150a1144762c5858f05f5344e0f582051a25061e0c38404a22b16342044a7794ee2bd40688b08830f0e5c0808039030d32f665e8cf303ca2bf2538ca71222a07b41018ae0a22b29c457581e91619443608582f8996332c457481e115a532c60fb81eb1961442e1c39086a2130e841e742ef85da0bba881c60f018e032c55f499f900a0a5c404461f8c3e30ea05bc005000602da422c84505460a344cf4845908a0a2c41642fd85fe0bf41ca81c2a1d70e5487551019926313c0f88c6ca1f7368c6dc843d165d340e2c9840296b7340c87d8b5b01822afa87dc0c5019229ca879c057006201f2681cb8b16a6033c540460f9706183c62f4cc780623c2a65fccc721e6340c0f381ff197d43ce663820703e232fa681cacf03e632b2663ccc71a06078c0fd8cbe9a07340c0f28b0c998f331c65981ef15a9335e66b90f303ce07fc57450f395a607cc6584cd799ae2cec0f28d1299eb43cc6778cf5040e2b7a879d0f315fe07c457a50f383e607bc69749678ade1312483c90712cd0bbe3a882ef09b5259e8798967053220aa483c2a321f52026483829910110c461d28310a1fb0a2c14b8904a1f70a2c14b88148dcf1b9c1b550f7801a442a879c28d0506205a877c00f000604423d5c121033119de33b87aa8e271c943899010a1d30e8c1d08962a0eb41d40d2502d9eba40b476284a0a1cb06d44e850df956e3d5c61c50d5825e074c19b50cf9d8a3efc0c347158e2a0b7a77ac3931de942fe02c8140a0eb41d41c050899d1e4222858c015003142b604e80f5030d00661e1801904fa051283ac32b20e91d261ce87488c07014430180b88c53001431450a9800a000c05c50a3806201e2747c015001e02da653ce0b2212151a5dacca7040e3a3a5cecb9d176a07fc6535073a0e6262283ac0e30cd541ce0da89e68cd719ac16648d3857a0e9c469417983ae441c02f8178a09f03d483a47478e8e3f4239cc1210e710c2e016817883270e6486f416182c20c2c0c94231846241cc47c4fa59d3a193a6adc1e716611b361d486cc91bb02c485c43ad875a4432331c8dd0396239a118c2310cc60f1c88143bd9f4a40b47628e771f7e0ef2118c2311181240e0da8c468d87413c1ed42318cc6005c4818231057628d44bc81b50bd6356a118c989002e06d411890a284430e2411082db05a21b0a481c989120606d400b8c47205a4352851cb5f1d8a311a840c3a9022e063e0c78194a0eb027c0c450739bca294282fc0391d55414e3478699203141061d383af142d40ae10783890db13d0e1c98f42a00b17e48794ff3800a00540874e018ec21b6416b822e871b083c1c687610db20b447004fcf9c463c4a7ddc33f1ef53e9e24090a28e930cfc3a44f6f802a003c05d4e9f8d2a3a7a189c34306253c961d28fce9ce70ebc73942e1857a0b8278ec3b91c4d3bb622f807a8987130c3364ee596b231ac0688c5884a71af412986be9da714cc8544eb1858e0cd274fc51d1db51e7e37c8799011e1b2c057860704fd1e5e01a8f171dc90b5616a822c8e730ea4344879f1fa11b0e39c87970d85325683e812b192a42c274cc58f038932ae16486771d3d0dce01881c486df1be43cc837306fe32aa131c60d1af9097e131836f04bd3a3e0fd8ba29c930b0c2a28e7a8e931d2484083c89c5b19ec35f4e19873a0f32655c3af1c912eee1d390e4975300fc7b248d382420c4c8028194919f0abc74c48c1802e279a43fc87f13960d2c4f9487f86820d144e847ad800e003c03c47ab8cf615d230fce2d18dd13b62768c608c1f032455b45e78c3e43f22ccc1b10c1e02a226cc00302150afe5dd8b7101822cba133ce7d05f106c60068003015104e61d78194816b00b4798408f875e065a00bc01702720d8c133401782720d6404782bf217629b43d585e711f216645058ed3071a005c26c8b7d1ffe1cf43cc82bf1fa202d42a88a64816b01ac15f808f077e068c1cb80b5002e13645be8ab7036229423d5c5e711f204e42cc8ed3071a0cf415f808f0f5a1eac45688d3073a0f34460873d0e8a1e642a88fd1119d179e26c8a288b330d9409c44d986c604e205ac3bf01690ef624f854509b104e60478ba905820afc09c83bf1d1e179c1cb8599142a38641de83512295179e747859910fe0d446394599995628a21dec7ad07c2230205aca15016a014c0ce42bf9d62099c2cc8359011e166480f8e8f1d62023c2cc83b90582005c5be8a6d1e3a0ef404782c1077229b400b8b7d1dda0e341cb801716fa023c1dc82c1057e0dcc0e9873d142a3ffc2f38e53156d3c7646b8eed06e60e3439e8fff11d53bb64bc8991070e0e841e783730e793ac6047859907720e3c1aa83da84cf005c15d82668b33282c5d48eed1d623c742cc90e712ae439c19e83a71e4a42fc39e86f91cf2232a792d0e7145d166600b85989e3b0d945d44eb191ce3bb474780170b32235c43f83a71d62)))) (q (q (ReplayFast.packedGroup 6 0x163c2e885890b1a00740e68a1b0ad615a434b80010776275c04382a5069634d46bf8d7b199617ac16e8a49147626045ee8353093e134c01a8235047e0ae42a080e108da41d2043c6a30d5217542c785890b1a007403f81cd14360e8c34189d7070e405c3d186e92025000634b807f0d461aa42ea858f0b12163400e81cd14361a0c00083f313b900062ea8697060a1a8c354858f0b1a007403f8a1b070e1a0c1f981070fb21f5c4a082a506960e841b58d631afe332c39e873f036e0b5c37c85870db206540cb874b010e047c00043f3854a04120e6ca1b059e15dc0e683d7068a0d4445482c105f60e5c43d43d79ac635ec66585eb00560fca0e6d06b226e23ba083c1070d3a1a5c526410793f21a544fd410587464174898407f803a17442c785d50d521a8c25b810500fe287c1a888bd20d623ca03fc58d18fe0f5c21684470d4e1a8c35485d50b1e17442c6801d096e041403f8345039a284c89b8106839b1a8c35485d50b1e12dc17f869d05820bec0e6858d0b1e215c8b38b2c87af1a8c354858f0ba212dc1eb906b226e24021ebc6a70d461aa42ea858f0ba2163400e84b7020a01fc89f8345020e0b040de8351112a0a5c7888d56820f0d44457407fa27e28c489b8107116a01c41a489f50d3a28cc2888b4300fe014c02a83d6820b142c2ea85d1020a291a285c6a90baa1634353850a820b1a9c2c684b7020e1a8c354858f05fe041489b85d50ba235d46b188f3085a111c6b48b1100ae01fa25bc6a70d4617442c6801d096e274c36086e109b60d4445280f911c51b8635386a30b1a1b041a985d10baa12dc4ed86a90b1235d46b1843f085a111c6b78d6916223bac24f89de8d8317444f684b78d461aa42ea85d10b12007425b8a1f069635fc360834b1af512de35386a30ba2163400e84b70dc21baa382cd6305b63332375d15514691b8635386a90baa16341a5850b9aea16c42858d628c4b16342c78cdd199a454c223846315b912de2e8801d14621a9c35485d10b1a00742ea84b70b620d2c6ba850b885a111c58884231ad112de518834b1ac507361ba83770a021e2c19840419a1a10b4684401d803a16342c485d10b1e17542b285670d521a8c2d886a7039a01021ecd1711641010602083d887e30fc456e81e316210fc638c8b210f1610b45964041a2aa01021ecca4710da01bc5a183d922c223321ecc04107b20fc20e6c01d0b1a16242e8858f0baa15942b386a90d4616c43538081008207348aa83f18f2e295a1a9c54509a5098e571808307220ad20e6c3d9010101ce2a48ff0808308c4438401f803e2b5c58781e315d9007e00f81fb03de32d200fccc903ca341200ec5890b1e1754354801d22ca2d3404086a901061aa42c78589003a45945a6916f096e33a200ecd230d52163c2c486a70b621a8c2bb85670baa17442c6909522de159413185eb0c4a3f74155814b078e20b400e8e6d003e332c588802b0b0e07943a980411a0d007e00f845b0b0e07ec82a874f16a20c1439782db06a5007e56e8ced0a16007c0f787531972010637581db008201ca00ed16f0d4e16c435186a90aee159c2b285d50b1e17442c4858d212a098c2f586251fba20b41f18d2305560e442f49159096e1b8422d8cb919da07341f883f722a600747a941cd8352052c1e3874b0e9e1cbc38286710682073436d4705904e072c1a9445b8056223c382845b07ed1b861f18ccb1afe341c0d3802b07ee1d2c3a986e1037219c436d81cf039b07347f088289a471a9c2d886a90ace15942e8916f0d4615dc2ea858f0b12163484a82630c4a0f64118488f8372078c16d8d2290af454c68681e31ad10f661c88ff707b2455a416c58d0b1e1aa46668d6303c607ec68484b7164118962f5879704622082131c5eb0102098c312882d22c21fca416c5eb00de2c8456e8b1116a2206601582db22d5189604085eb111e45dc40c4263810217ac7ee917322ea3f7415583d90c4a22e4714917702be20b41318856a2ef01ac7145175846221528b9c2ab010239b6736844722e333340fd8d62a2df17442ea86a722d938a65908add162200ac1f8834f1c5139b65908add162210b40f18b2d1cda2bca8b6cfe922d1372661f8d911b9200ac8b5ce2907ed372661f8dc905b635ba8b4c23110b9459e0178f309a4301540ed4ce99af633a40f18d20a2cb33a40fd8d7aa2c71e2c34e8762a12b163c2ea86a90d4e4254040915f9aea457c66e44b78b6201547a3858d0b1217442c785d50ace1aa435186a7016a0aac2508797096d42562c786a90d4e35d466e81e31a2e42548afc1fb168542562ea86a90d4e15f484a8f3089b3003c26c47979fd60ad48aa91591fae156c1d9915f0a86412c24f80a50f2e42840c14fdd87223f728abc3b122ad0f661c883b70dc60f641558624a2c345840af84471ac545865908b11085a055c59685011561457e8048fe10d4145760408b42a2b70e3c89f83daa2b344fc1b051579fae1a828aac4d30a82156a8a9ccd5085a3332379c383053e17ac3794df38a3237ca8a8c29f0b21453e14f83ca976b16cc20f4b9d976a2e723d5c3a70f55424e1c98ae28fbf03bc3ef44c3872e424a165c2cb09853a961d48ea4a08b01848224cbd996232f28a0cb1708822cea89bc365228133f62c6913691a3234467e81eb1609234610088d0956b07a455a514d8b2e) (q (ReplayFast.packedGroup 6 0xedc82545ed887a2c5216bc3c304f9087e16b821e817f0a3405f45e98d5219722edc3ab11b916b633f853521b916a60da829719750dbe15d836e8b4f0a3c56642df8e420b7a013c387004d161e160835507620cc22c0c3b5206115e656481e518ad0f9e1f387ea8aef0e3c1b190428ad3139460d45458a92140a285c6810d7d105620a8d4089fb152428244f7876a3e82083c107191512a64cf843b08a2111c6c2445b885a10e458c43e9888a2c9a1f3c3e907ce157c29b87d287d30fa41f387d287d312ac3ee43e788b60fa464583e7085a12a464d43e787d20f9c63f842b191513d6224857889b70ab47bb44a98952324225bc3bf034112a62aa8e0a88b70f9c63f44159aaa1394609440d96762b4c0fc8afc87ef0e4c81043f38a9a156a1f8cc611582031c5c64307860e324c646843519050f5e1eb83d997de138c64443d789c2137c5fc42d783f20b5a1a9c53509b50c1e1838c8f08723202183c44b0866321216dc1f903ea31ba16bc21f03fa34aa10fcd6b03ea352a027c42b009e161a10dc4591e41076e0298f6a839f1eb408741cd948a183452141b789ea3eda0d3cf9309563e7208fc5971be5042e87b8612810f042c1b0811080ff17ac42f404b805207fc0f98c36808317e432c4001800216c42ec402b876e1b4a012c54d076a0682009c4fd1fbd002e21480230d4616c435385d90026002c0018009004a00f4019802b22c6076c770804b21a2192c322821b1f0a17948a48e70805700ac009802500661aa401f80408097012c03f8daf086e36fa03fc43b089a36a2025cb43167210cc59640418e3207bc45d40258026000c2d884290d4e010472680251b52362421f8dae8083004c01185b10852176401586a70ca2012c018804122c6021c0fa811e8083004c02580230b6210a42ec865100621a9c001802b00fe0104043411f9aae351c2168d3c80ff16c4726404b8b6210a400980030d4e01fc0db8e4d0399004e01185b108521764353804b0026069c32886a30056047c35481b7039a458c0e788d11a79073e2238d1703d6355a0e6cd89088e36ba0dbc0230b621764328802b165a2c0c7228ab4834f069c5908b43087e2ce20d3c1a7089a111c6c841a79b2e110c6df40138d4e16c435180230056012c08f8013168636bc72c81ef1a2d004e21480230d4e16c4351802b0096047c009844d034e008c203802b036e121c0dc82011a8d06e627b8fde836f08046a641a78b6200ac7c38da91cb207bc68840138046101c2d8802b165a396457981a71f0e3e0c00980491175069e72c8af3005607a4581411f88521764316807f07ce047c219843b16a22ce47c6908d1f0e191453f8b4d16062d3c11485810bb617b43bc878503ea2b740d58e9903860b3c1ca8675049e197c84f411f80fe2d0c21b8dbf1f0e08046ab407f80fe2d0c2188d9680ff10b421d8b2080971a9c025807f1936041e2168c7e804b00946cb842b1b7d009620684330049021e8a98cdc8083078c0fa804119e501fe2d884290846322a025c42900fe021c02540b589021272025c023080e10242d885d900563d4c79880811a1a012c78381e30169012e01585b10d4e17e40f181e9016a351c74c8f870095021e03f8429010e00aa05acf0119a9021e7a98f311a1a078c0f48cd50092351a03fc07f010e10cc7c68c90810f1a9c64d407f8852008c2d885d90c5a00ac35186a700fe375c5bb8087016a36fc083875d0c9a37546e985db0b02047c2f6877b0ebe12a208fc21f04563c1c66e41078d4e00ac03f8d5703d207d468b8f7519b902d67b090b31aae07a468b40879e162f0406180c51aae3e1c6df407f8852008c20384090b62176435486a30d4e10cc03f8f311ea20204785801119223d848458645090e09e404380ff038a020c126890718cd021e26b8fd90a8212ec6538f8506fe0df419886d50d4101fe0298f50809712742a2900a8027008c2d8849d1fbe3954240868f0025012611d8f5c808f08ec7b9402b8d5231ca012cd91085a36a2011c0010b1a163c2ea86a90b621a9c024802307b2457c223842d07e22b7434e81e30e322cb40318ee080471a9c35185890b1a008c6cb804900fe163c2bb8cdd1bae374c01582db0bd645aa011c04900fe16342c785d50aee1aa435185b1010e17ac0128da1199a1c140fa81e31a7a342477880b50f1a15f42c28bb916de367c614869d008e008c23181b91b121c0c27085a70eaa1052012c07f010e17ac02480010b1a163c2ea85770d521a8c2d886a7087e10b46e481070d3a161442b845b1972140402b8eeb1efa3c545b28ba51812012c6758025060e09642d483f70e120742083c42d0aee118c31288191b6d021e000858d0b12163c35485b11b3a33a421680551dc236d434e84628093142c000401d91e230ec62581e51571000603f801d0b1a16242c785d50aee1aa435181cd1436000402483d7068a2712024c6a30d5217542c785890b1a007403f8a1b070e15dc341834b0092358c6bf8d7b19960e8c1f186710bd2069c80985870e7a1d2c3cc86db0c161b1a024c00100fe16c435186a90baa163c2c4858d003a286c2bb82a5069634d46b18d7f1af6332c1f186710bd2069c2c3874b0eaa1b6c0248d07039e021c26e8106809344643b19055176e35a413680491af9021e0f285ad1622118c6b4400180fe1a9c35186a90baa) (ReplayFast.packedGroup 6 0x148c3e581430a1e1f443df87a902261f9a3dfc7a70f7e01b41a3811b15363b745f54d639a121fb415487f107ca15343f7869705ae0f0c79e8583015a354487b8fb71e9a351a3f8c7f10fd9355625287d08fe314ec3ed8d0907c60f942af8fd7191631fc20f84910b7216cc3f84d4d883e393c2b18003080d348e203875e99df0e641e98097031602744fd411399de044c8a54bf997f2101268fc39907a600240c54d178d1232a2688c54d0ab9342675d84ab0fb533be1f2811909cd33b6251855e99d715447f84ce9936e02c44a9403784260ddc163824b17ba00dc00d4cdf99be366c2188db299bf112421e8d8899bb175c256847e99ab01743c44ccf8a9a333609a81a0999712446814cc9870a453a3c2c7850a8d291e58181ef19f5276652389d8997716c46544cb580360424656c097031900ee01d8e98994f084c13f4c9986f63872646c53b07e527162d880231ec1002600489c48eb700243ad4941801225024fdc00913f50f9e00483e693bf00244ef4677801219da09ac009026904a6004812891df0024477467d801219f22f3c0090bcd0f8600483e08e8b00243a2446d801211b2468c00911a1233600488cc9153002445448a580122292447c009111d21ee004887a90bf002442f48578012215a416c009105922be00488ae8aeb00242ba401b8012006a644c03f1f29319685781eb03ee2e620f4c1e903ea2b2a62bc4b10abd31166ab84df1a8d2d4e66f8b531a3207945a24b5383fe079c5764add95ba2d4a5bbce791bde37822b5c38316ed06b60f18d1e8357345c66e81e51685013e2a485232181004615e86d8801306ac62381ad18ae002400885790ad6079c6488c9d1ea63d44645804f18fd310e2558eba98530fb42a34c1b8a9a12bc2ae4b5f897214642834ae3972e2b8c5af46cfa002415436745dd8cb6177432e4c198a423b3a604c1bb0f99300e2cd8fe688b300cc02b845900f90cd634882c9066930060118e2c97f3000c72743eb811a122c1f5400b8d72002c35f4bef895e157a5eec2ad1c2d2f6e2038409090e131e263854697a3001c00181448efb0e843be915090530494414421f843e30fa33ec3590cf91e4e2a987928ef30e0c3bc4581871e160222dc43b08b513d622084f483b700bc0ed42f58a320bd24f6c55113d91c161d8870491bb0df446e43738b1e0dca5e5c5f321f108ae1c48e00844308ac1104bc19aa244421c6c28907191d166ff874486330e9418c48a5877222922ccd0f70b3119f61dc867c8e930e0c3a44187a1ce061a5dcc2c90cd91c661d08718976f0edc13e4ba5897a13525c8c21320092b861e083808dab0af439c41e18daa07840fb8ae096ef0e847dd8bba96bb13147e04b57898e0fb25aac3b906752b961868b8094ff2b940f38b26949b152c833422794fe2d745268b55044e2d5a52ac08f14aa1b2a5b7c6ab21692d960f68ad48ae31b5457a81e519dd012e0d083bf017500a6025802918a20794621456b8ae215ac0d681ab188e315c0f381e103ca32746338f6115912d4625c90a51fb10c4e3448312969f0f5c6418c9909ca2fca5a6cc031802333a579c54f1d3d2bae255855e95c703045644add96fe08ac5c84ad795362b4e0ab8ac094ff2934622822518c9293611582291871234e1ba833086270af4189481b867e234a03fc07f103529265248aa7183205645e54a4994922a540a98bda9493053c0a68b08948f005c42a4a3588b62c4a0d7c27b035e11b2519c00d0006029a518d09b032916861d082910b4208f250fc3bf0641284e06e818a93f70efc1f349f9850a3a224fac53b2011277e1c9818d13be062a4f6c4c1026e141a4efc025138a3a0a015c54b0055277626b909109a5276e14e913093af153c36743e78a9a0c841f381a093a7152c313475b80ee01d400d4411886a129c3ad8410938b022401a83e6933f068c1ba818c8d2f1a5c765498180ba393a4a0c5dd0b7215d2479c5370bae1ad23c9c3c31c190bd62a48f1e848b3f342978792838f00dc12282f5038d0f9e1f38df491e30f9c87547cd87ce1f3233bc3e70ced04d61f3813482530f9c09448ef87ce414a33ec3e70cf9179e1f385e687c30f9c1f0474587ce1d12236c3e708d919561f3865491c70f9c7a248dd87ce44aa468c3e7218d23361f390c291770f9c84748af87ce401a454c3e7203122961f390d6911f0f9c866487b87ce41fa42fc3e71c6d215e1f39084905b0f9c71c482987ce3cba413c3e71d3515d61f3857480370f9c00d48199c9a15b424247eb8a9e1a5436747dda01e127420247d9806610123ebcf47066a075a3e9c33f1c3116161a38e728a2b16d42c24045808a10ec28a479794d226cc3068a66839b07344d4478581c238343bdc37503151de61a686708ebf12e428c84d2875b39746f783ac8ebb00fc7ae8f771ec91d562d880230bb11d4e5f58ab90e9f05345e8474b800e3b5a397c2a306d51c861c190128e330a742c8436f87720dba1e6c383069a0f32384c54b0d9d1c0e1d887028e0b0d54730470386aa3e02375c3af216d15e62bc8c468d871b0c04146d1876e1b42370c435089e2c4a36dc1f703c207e457546d5995a32ec0f58ace8da73dec8a541c5838a092a360cb210d822cb2363c3a122a11b062178b4a8d1f29640cb467586f6193a338d14b1bde421a32fc11917f5193616082f88c4b))) (q (q (ReplayFast.packedGroup 6 0x29f40f68a7494132bec57381ed166102de74780b7021d024e00d84bd012527be22884451629261e33b898692bf12e428e8f40929f257c64e4933929e24ca4f6c475006611f24f2c7f900e2214a4ebced91cf927362de85b108f9261e28e86950d6a175c4c349b787460e7449749b3852226da4c3c51d0972153c34a8af313ae381c281495f885e322a4a7c0b1134123de283850302623c52478c5cb0c8a448a468cf930499233e6e1862f1b891e963d2809b0035217e7c9900f04a120e61098ae0905b0d2c1a288388fe30e640c547ef816226c23f6cb75166e03045df47e996622cd43178b32859b0b342b78ee08bf7419480186208be717ec2f985748f4b1e9400d42399fea08e23f3c48310591f9674c8ba908f506f60de88f08bdb41b427a85ed1b011e7e04b879e8fc7173c2ea85748fa735d4610815516211f3e1a3834d13991f065d48f7909a51b0666f86c08f73158c34047a5904e3bfa3cfc09d10f51df61c187d2824f04c409344bd812e12f236bc0571dd905be03d816f00a2067a2a8c37d1aa2209a236c551077e068c0d0813708d914a6294912c8c3b187436b4127824e006a3b0c12701d605f239dc5290e751d1641383808e77006c3ad90628e6f0e6428e83d30f4a062a387c09707a504b629585ab20f604b42bd89ed00ba006c04483d28d1b003c001810e839f00bc0e740df802a037c7cd4669911e1962305c1d516a90b563b08383073e083c16a902a897b027400d425f8d1a179a079c4bd01e5039633480e50989023e305825f011d182e30588630546289a12ec3bf04260e642d586d109ce11b4094825d03451b46075818a8d9714ec2ad468b8ace3b52005c6b90016000435f4661895e4072305c08f0cc2097e12f860a8ce706c485090568cc3023c532860b13ea289c527866111ee293c29d8dff0ce62fbc53346739bca413c39b838714d2253c1e789e5130e1cf439f85eb0efa1e441158e87022a2974106866f01f20f4486c817b06ea3cc43cf46618a9a0efc0d181a1016604a482788f68c1729940478c8d10c602f41058b968c13139c2a080eb1e5916ae1cc90ac8b231d94715456186ce424a26dc2af1fd511ae1c98367119d097e82688f684732ea424f42338396097c18c86070d061b42105c7cf129d044e11982390701035e2358652811f230c52785610fce16ac4318a6501ae1cec4c38863053a1cdc2c8873d0d96181c37c8a690e861c3c39f87910f320e1c0898a67095e253c0ca808f09b6431408a80af0d06387c3e0808103921e2c51f806b06a22ce410584351659044e14e87370b221cf4365873f11ee29a43c88799129e17ac52e86090c161fbc5bb90c50fca3a1c261866113ca1a2c33981128e77261c14e86970fd9035e5328a4f0ac21f9c2d588630fd2261c47b854d0e8a1cec50f80af0166306c14e87b90e861bc406b809507ca297206bc0d501ae01b42518ea30a6e1f8c52547e990c6261c14e87e88f730dac89887b8828b05142cc80dd03111b2e3cc8a690d96253a3f7c6f909b6253a3f6c94f16ee282239bc3a30742257a089c73702251fa68898c668fcf16ac5328a4f0fd226cc431902518361f9a3f4c9b30ac216ac4318291078e44122b0c561149d1f9e53483ad129d1f8e2528a3e8ac3379447b41138226158236ec1130db91f7e1cc87ae8b57230c2d588f68fb73c5c0a047b799aa196a26dce791411059e1df85f9072a084c156816709b6445c05087b68f7f12ac29b8ffc8b571efc513894f07263f840a185ab17f51f460aa8bfa8f9f02c44d947cb94b2023a3e0c5d711e61f0432947c988ea16f478d47c79f3e1b7c0c447c5872e1eba3dfca6513be289a3dec3f90a663372115c79104563a1a3ddc2ad17211ee61a689ee82770ab41098399077e059c88b813b0f6f223c23881ae8f6b11b473447b38786154c6a8858320ce42c43094311857a0c423d8c06b054e2c0a189cf331c56152c371802b1dfa40241f58313207a151a381c70322061c123d7c18d031600d43d447138bd61c4a3d4c3bb199e02241904037915200da079c0f3058512fe25f85748e5b165c20145d38ba6197227bc3b50aa21cb427b47a7825e1d923d2c18502061d6400488d100ba33aa089c1130fd11d9604c809f00351d662a884b9033e267c782887a85b30b64636472d80120682395c2b11e85186630c87ea8dcf03e41e8904f20d20ddc04c87df0252006c1ba853522720672273c3bf08da06721b7c35f06dd0f964168188875304d47b3431583960c52089c1130fc63f6c3f743138aaa3ccc71586e307d61322089c113062615344ef8fcd0f650c4e3738d0907ca1cb43dc87bd0f5e439c1c990cb0f6a3f843d387b70a22046c1d483130e56139a396c72d0f62432c3f1472d875e1b9c68483e50f521f8c3d887d102320e4c28884e721ce3f843b287c90f961cb418946e79fae1f9a089c1130f9d1b1e2a48b5e87c7217c00d840109a9044e3ed83e318361b1c29186c70a761f9c28787bb02261ea2363c3e317de1f6a229c4e321890f8e3d28d090fda355415487f10f7e1b143e887a900da0f8c22987cb068e1b9c0578a1f0f8e189c3068081158d114e2a68d0907ca04f41dd8d511c9e322a1f1cd090fa201b43ed8d550f760f8c36387b11bca1f121f1c3e307ca1d0c3ac85c708a51efe68487f11ac61fbc2a5900906e2) (ReplayFast.packedGroup 6 0x213e11888648fcf379414382b70d8a02f43138af30fce2eca3a7c87312c6270466e8a1701623332124c9f5109d0846109839504223024124461b853a264a1abc06b159d00de10983b91cc6223c15683b9006e1d3a0ddc12b1e5103b61ca83570c3603b41608f491aa606ea3fdc29d0552243a3f5c3791dfd1f9e49988488f7b30843fd829d11291d1615a8fea8467048411946d18a1632dc35e453399ae138c54e8c0503e62ff2079c5d7095a1ef41fc853301e611d402b87651cf61f9c72442e3814a0b8a2cec5ab0da21d1210ac0530281029e125824d0b3a085401c8493014d1d3e1568e268c2b107c7ef856f0e9d174634a8ed0897f1fac30a86190a9e175c2e884bf11ed0c461a0831097ab3b147df818885b3310416c8bd49a2b049c828801a8513072c1444d139c9e3edc02e819c9a0b0494796467b8cf641a2579caf3134123de34a852b11ee1faa671c38305164052666c2bd06820a225edc12701f503b61ab80ec85130e9c1444bbf9f3e2efa5ccc3a5173127be28789ee89ef0e4c27b479181361e4216ac28505a911962328bda992b0d9c0c04b8b8eb637dc00d4b31a09e38ac04c873a9533016c54c40fb86ce03ea0fbc1f903ee2cc25a0c49309a92c3e4a9891681df049407741d584f6075446e44538df21e6422981388b530d2c2d447b5867e2d02117c35f21aa0ee4117801a8edf449c26a467b8a6a03e476684d50cf62e2a304c37719290c2e1c18ccc825304ac1af860901ea0c2c0c44123a09e1dbc09187b502511dbe1df84e7034203ac3688541161d18263b7812b0c111df67e88de70ef9333619f874696a33f4441f4a55a18a04e452a868316a12d060908a3095331d8c77085b508f903b61608d530c3603b240bcee104f113ae24087e285f31d2c17c44a99bc6188a22dce8d217d0a6e152829b102d0fa668984eb0952116c1f44857886e36aa33ecb411552139459246699dce19f231ecde505750bfe35682fe85930b2454c45d3a23a43b22e6c4ad0b9a215c2e9866884e309c431e86330c6e372a31ecdd10c7a373265bc5670ac61a82655c89b0ff1307e30386cc979b184467d495392a6255232cc6590cb6172e2e5885692a718344a94b99841e0a0c8144b6799d2219a174c07f05d11f5e3eb858695db24cc41542c9859205640a98bcc87530ea44dec9bd19b52ac602d907695332ac4588814f15311f5600e8fb90fa9174e25685d2944f273435044f79e6613dc0c647958f921ad23c8c2151dfd0e161c288d88e47139464546918d2232aa369cc1f2002302a170c3a10da5088e15e83890e7e088c39182e085bf0af41d282de8e63289c0f5820516cd088e39e873f0e621e44111432d80e22b3a168c1f317310a26090832d0f5508be0928eb08443083c2f5822f05a2088414442d387763332117d03305a61e541174ad995da2b6467181f3196d2f264f78d14968f0ddc79d4b0f86ee039a577c00700060522576caed03ce07fc5774aed9a3607945a34207961e2f240f8820715d92f2668c81ef168927be5e489ef14692f2621f844b089a2c62587cd77161e07cc6824a9197aa2f240aa8a909a6b2cc487d8439164534568a08b2e9a1300f42034d07967a372c0f98d1499e706d44864ceb80c20502490c90d036a2482673cbd11d7d2efe6818bbe992b0d7c64a48d386ee234a077c2c701de3fea144c2891f51337e0e589b499bb27040e58a1693bb12e44ee49f9801e000c8864717870a1c5a43cc3bb192908ae1c3833f045642623a3c3a30e8d03ee295818081db03b407d801a90eb21d409088788e4b048445541bb8376006a085c54d0b060f0c34b82d702151c5e392871713f1333e2e8888e9187232445586891185319e2a68fcc98cb0c4c4644bbb854634d2366c6cd177517de2e885f70cb930de1bc8219221d0fae1f5841e90371a2440d4c21853e0aa43f94bbf9f3a094251acd8d1b72111c59843eb93020faa275cd13095228d21f5c5b91c8a09e2189c02b0a961b8c71583130ab63bf41f584ea80230e2c008471d897a0f4a18ac71d0e520c52493c11b0232249a5cdd13b036205021e4c34d07060f225cbc38f1fc1249608d811912492e461418ff8906f072c61b46cd8e021e843664287850e20da5bbc3551e91201e08d8119100d186e10c861a8e5f0d443974b758e0e043a5b2c05f1cc92d7e1d191508c370ee474945cd8c36173218ac34906292d4672291208b9b173432d48278dca21a2049c827012529d62a48b50852731945cd428785260a1a179c39914e90b9e17982e6936f0e844db4b5580a21dfa5a8c52f16a128c61d08a30835f0efc0d749878fd6186430a8986914322ac19f88a093f30e144fc4b3590ce20c43068868850f25dc14382a113492bce3068a2a85270aa4149829d12d52b860668ab8806f084c01b4a47948e34d4565cd0703d62c42523ca4704022ad23a7c7b90d6d1d16335874485931d3c610403783a60e0416481d5006d29d675384bc94d300cc01784d494cf106403246e592aa02c44dc461f95fa34b40f78cf2835b187c0d681f10dc906b60d68ce68a073e242814147828e2a4455c815d1581178e2b185e294cb159c52ec56f0bb119061098ded00fa00c43204a59a24e140a525c06b1495177632d85dd0c55226e44d80b11109293e259860e8a17383c2854a4b959a1b6c5b28aca944f)) (q (ReplayFast.packedGroup 6 0x1f1c097885b020e393c790898103622b8a083ca39020e326a097c12904ae088c36585410a76157c257867b191a27d40958399115e0ab40978a250392420c416883f0daa20320e4ca0510d207244a5412f87720d7c09786410301095e09489f50a76095c64686cb0abe15041438de5053a289413f82b6853b03e45a09068850f04a4646825702560a7461b830b0252095c14e82cd191a27d414382b6853b0b340948c8d04ae27d471d829f10de283c151829c859b04a4646825702560b3461b8a2106170f44834837503620aec7d242cd9c76288213fc2cd04fe281a166c12b024620fc15e833f0e72202a15bca2d10de283c14e82a90c350a762b5895a850f0e8c143829c853f28844db829d13fe206c18582a912b10a7615b8b50850f27fc13fc81b0ff60c2a12bc1290a760d7c365855f0a8209fc07c82571c7641a426a818303623d7a13fc1290d96150c29d835f02560a1c6f2904f15d60aec13f8f0b03060604004800b1e4615cc24f4287825214ec1af8fe9053a0aec510886106962eea13fc35f13ea14ec13f829f050e0de40c642b790da1e8c3748720853f0d7c1dc827f04ea09ec7128e231f8e1a0435d832f02fa060407a807c853b22bc1e985ab012e003c5c54287a09e1d9403e80eb030509fe1dc81d31dde354a115c3811f5e0b347128c98844714e462b412993ce04a4826812a83930a8c2b54129825228a41c5812b039208c413f81230f76447c115892b121a0cfc14e82230e8e255c337896301f214d426b854120cd08ae5148129045509fe13f8287053e280c52d8985053a0c2a14fd0bb12a10a1e1c587b5140509fe12e894904570e2c14341c9825228a40958841057a0cfc0e4822b10422174091880f02421ce4439836d0d060a5c3a4422b82560974838880f0e7221ca0e4c841073a0cfc15e812b10e22174091880f056e048443983c11bca208414f85eb0de63324115866f0e7a21ac10686f90e4e03e429a87ab061e0d4c26b80af03920ffc25d85e704fd04a61af812b025228a41c584dd109e407c8748a510f760e341cf8963101233cc1a583cb12ae1cf429a80f3077a1e64662901709be1a0c66190d51c9d0e7e3dd901f06be0e7c38c873d14be29b41a581b50a6a0ef42298cc4873f1eec4c4438d8256213c52887bb025228a480f90e9071621cc410834b052e0f2c435873d0a6a1e641c6901684470e2c11183ca85ab107c2d98614856f203c40d8840850f1ed4505412b825637fc4ca8249849237fc09584dd0a7627d414389df072638ac7998ff7203a3fac1b380eb0762399c05e82b710760b5475e8fef095e19ca16ac91f01621c044f442878492323414382b71bfe04ac16a83ad123d0b566ff89ce856f09244fa8dff025627aa143cdff025620ea124c12b0443279c0ddc01710c9066652b85eb1305065e79381a106ea3822095c197191a26d4095822110ca0a440cc824914d904ae0cb812b0dce297a095c197109e0924095907d07761824704412ba0fa3dbc1af812b1bca0f4c25e8ab100a206ec0c0869b0a7a1a9c25985dd047632fa124c1970aa60f0c2fa906914bd08860cb8561145106661858a0a832f065c11081991d7a1b2c2a0853b0abe12bc33d89448443065c4a84199832e06641e38249044227d471d90fd056e0a1c48d830b1226095c48a428781f2062404a89f51c760e2c1438e5d179e1cf439f879905aa243c8088910850f204c4088713100908861c5912f1232203c4b082911c7641a448680950bd6088438b4249832e245c0cc819712ae27d4671873d0f32256c8088958832f189429a81970d1e09220cbc6250a6a06641e3838b049227d471d8287056e31841d083cf0e7a1be42298827032d09264da86250a6a06641cf82490d1f3af4365855f0a8212bc33d42498c4a06641cf8e3b078e0adc14380f9031202541c5824913ea14d4347425781f2062429a82568d1f0e846308bcf079e1cf439f845305aa20921cfc38b073e219212bc35f04ad18960cc88610c4a26c4124c53b07420f1c0588291049202541e987e08c4b26d40cc886107160e7e1a5839e81ef0e2c15e80f70f550e36341838c849302c41488ced0d1d066616784dd03320924312839321960c4c7da853b1fd640741b386510da1189612481990a763af4365855f0a8212bc33d8a24871b41a41e880f901de1d94097817b00aa2d1a124ca290726432c7f586251fc20a043a7895710d626ec50880b104910c6605889b484af03bc3d3817c84930eac1c58121057a1a243d590350df61bfc37e86d90e3e1ca412b8318833323dc0cc87a10e8906664d088f70332092486589590f420c4c1c986cb06ce3fdc4e9839b12a62554808879d1afa0e3448547a19c56025c6f28f3301d60e4c29d8feb06ce3fa411d8fb50eb60604817801c8493066447b89f5126e1f9c4984199849223dc05883ab103a0e4c86583130a761b2c1b389d31f6a02f40cc87a1141a0af43d586fb2056262a3d0ca630e0318345e341999e6603ac715831321960eac0588de5012e3fa43ad8181022a066438087a114c24044531481d849223dc4fa8a2b135e28b2124c2491056432c419424991ee0e2c12483931c560c4c04a8fb5108e21a459a881d041e3a943898842908f379442c424991ee09243f3884691ef08c442590cb10d50e7e148839f1ef608f244ac1b512e5) (ReplayFast.packedGroup 6 0x31ca049cdff0125047e203811f0809182603c808100ae11d22ffc2c107621f5a2fdc38f16ed17d60da89888bdb160c02c8f3c8bd322544e5457b921a04bc46c456187f211ea264c091099114d61568e348a5315ec45f451f8a3e14d42948561164917867258e4c8bbf101c20285970489106620c8441086a308a2d5c119023624a2205c40b124e28022cec4c90ab515ee08681468af3348c3af803d1be50f2e1e588cf0c6218d46ed45739a3e443a18ac31517310a2e660884b051620d227bc4f70c4d0b461688a8d175607945d142d185a22a140f38a8285a307fc168456b8ad6342c0f28cd08ad707fc0f98cae8ad3178424e45618a6a10d459d453d987e44cc6ad8ae68a6b147c294844b08662c9a294c44f089a215a28fcd3521f6114421d8da489ef3bcc03f8fa2848309041c0446188c23c8227acc97158e05545fb44bb97ee325c0ab8c7087af0f5c6b985691ac912a64508ec3113d114e64984531b62138c616445389be138461943d186ea44f2183c3d10bda13d437043019f3a0c042c98306883330bc616842b184d102e4938117128d056e0af8bf282a32a440a8814d02b62fca0a8cac102a22a6a1e8c5ed07a2110c2158b2687a32c6421b8d848797377c6ee863b1b8d0f1620f8fdf0b721c221d6c4b90982043a1d4c67f1be50e7e68188d0873b14ec35f42f987620d741c782c10e060be47c0438d9eae06b21c4c9b5055e213a1b7c3b3071e0b0433482fa86db3ed41ad837710f10dae74c8b6500390d4e2b185fe867f343460784e51a490c3e72384a88507046408d892c845b12bc32e419b8712083c14181b50e2a08b2097c4f7067e0ed4187808f0042409c87b861303363ccc06e836b06a60e4c887812f00be38ac1d490930af20bb45ea433f811e00844ef836d067e23121b6d02713be282a19fc08f02360cfc66d830f1c563ab402d89bd13be337c0358a9e86d7277c19f872b04610c3e1878f4286a7409c047802107262f4470d8e0919b50cfe4ef8864861f0abc4ef884e861716342c9865c860f00f42054303996607ac56a42cd88de00cc20442b782ba0fd214fcc9309c2321214ec39919de0f4c0c5879f012e1a3405d8f26852b0a5414e829f03ce30742708d66853f33fc2708c0a853b35c40f38d00852b33147a58cc2851f014488d428795921f4464d42859466428212fc88f11ba09ea119c54d06423db41f341d986a20d2441e407f80fe14dc1f9407f84661a5c2e785d504ae07643df85d704ae1a5c03f82850d2e20fc0e5825f057209fc67d428584ae20ba13fc28f0516213212fc6970dc600ac5db83b70722181c3548285011d01fe30082b500fe20bc41f81cb19ee0a3c14188228467097c34b85d504ae1efc2eb827f046642d41e186a904c60ae44d08a23052a072c5e642338466175412b87bf135908ce13f86970b9e175412b81d90bae08cc12b81cb017a33a45d642338f7e08cc4a142859fee22fc181811b06921b4a119c27f0d2e173c2ea825703b2175c0588295017a0a145db808f0f561bfc37e871f0e5208ca142c0b1052a0ae42ef427f8f7e1a5c4fe425f8baa095c2eb825f1366175412b85d7078e43c212fc6970b9e175412b81d90bae0f1c15c82a90a6e355c75d847308ba2c0c52387b11a8e1aa40228d5c84af095c12ec3c11f59095e12f9060849731645708b58847b0dd47b1422f8a6a43ba111c9730d12263210bc05d02390726010812d9fda023a07cc021011e14ac82c8021011e14ac52f80f90c4212e41e8906920ca29441618377007202640e48d15024e015c09686a50af50726827817b03120264093412f8eca006c3f5818c825b03e425c90690a3e29a42fd876102fa04c43b2412b89263e7a094cbc913de04a451a84431b2504a62278cf4819f2bd469580cf16d1048e8728978820f096c4258821050a20d207ac021011e3fb40498fef109d024e010808f0a564164010808f012603d412e82130b5637941cc83d10a56041c34c886b046223bc1568bdd0496025c09185e9096604a468a80b90ce904a620c80750fc9048e010808f024e1d8439d81810966108c1b9887f17760c1c50e41078042023c0498de507320f4408387f101d605c44358231031a0ab425e85290246293a083c021011e16ac29587610e1e14ac093801b0e7615ec0c0841d084503d62d583990d3a32b4117409387320f440498c8d14bd024e010808f0a564164010808f01261a7434a83c5025223bc34c85ab1bca0e641e8852b017a1c3c09380f50d520c942ce83990042023c007866b042e18ac32984b30eb6299a07ac021011e049c05e8181220e21fc4358cc101ea041a094c021011e3794295905922d1024e010808f025a02f4010808f1fae0084047812d0b561c3c093857b0a5641bc1cc818b0126015c0c0833d07a221ac66080f5145d048e098805d0af5041e4d1893513e602c45ca40f586d6254439e86f9020d024e07a80eb0125041e11e89b4804337fc095904d025214ec0108bef020e04a40108de50256048c4fa89cf1076247c4b889eb13b626fc39e836f1391008609489f50a76041c0978021191a20ec48f89eb1936114c39e871912dd0086094812b19de041c48f83d3012e16ac45789f513c226fc4e383b903a608bc010868305020412097c9cf020f04ac82681290a76137412b82230d96157c2a084af0cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x4e616b884f06c21a54654813910ca06642a7861920ce0dc413e80bd0ee60dd41ef84150d1a38fc7208ae516f510560c588fe87bf24ac0e088ac86c321942a786950a56213c8338371097e02f43b986cf0ba21ad45c78b8103e644941ef8a8084c7228c2d4889283333f5c0dd413f9db612e42814139976e28a2089c5d708e63aec53540ab882a138426f8c14810f14bc2aa8f9880ff304420a84e31a89011e12681a70939007e00f81db0a6e011c03f847b068e12ac2fe407f81ba109c03086bd06ce0d741b1836f027e319c08640478d7e0d9c1ae836306de02aa00fc5370bae01fc0ed8c43010e044c80e84670d4645547f586a90afa076c29480470b02098c864803b1c4204e40cc801e808f1a8c35481db092a0d848ad83b3008e02f45718858892b1aa42be81db092914a60ed8b97092b00ec00e41138baa1aa43518c430a6e0dbc24a869d0656044c3a5858118ce14a2089c3b101ba04241c78deb05f6044c876449586de14dc05585810286275c74a846712bd0dbe0978fd7204e050a043c537010e0d9c1ae83630d5e02ac0978fd7092902ae08689dd19cd021e0ed85d70a6e1ae417b85e51c42021c74180831f2e0072043cc430bca0ecc8118e21015614dc35c81db0b9e175c06e836f010e42a4571880086df17941d99023092a180473e85e50766408c24a8601021a14dc35c82f706de3b62300ce9508ba0bd224ac74b092917962e791350a6e1ae417b826d83b60072043cfeb05ee0ecc710904b1fee180404383791f9a19dc2a185e504da007224ac0dd0286409c3818108860b26fc047406d80da0002148c8bf052212bc4638fd71c5622fc14884951bca22442f5812f110a1884182808f0286048461a42918abe406c3108c65060a38ac7998035025e0c4c04781431d7614bc4428001060a048468b8cb709e61a9c20482908c43409c455461d8cae0f2c43344ff89f213fc18b45f98b82018c2a48e30819f1ef445a40cd819e033453b45a1860e3eac32d4573854615ca2c2c299054625d22b9c2a7051a26920a0c0530d0a1e6c0a0451f9c9e3edc0c084d88a3b060c0a388be88ff05ec28e447d9af235ac31c8d2e88f32c3c08c8796825304a423f800088e311e42388d2a88f318fc31b8d6c88e318d469843e98ea23e4c2438e5a879f00044a78c7e82bb05740af8bd71f622b221e6ce2f1e0609d2066c0d3019a2daa1d1c75d049901c60388000868f11f428f8000823b018408e432d8d820002183c479060e000214ec3e90001073600080810659066e47081b51eae09548838663197102fe432806707120eac25182812171009e23880ec800323b400088550462009c05f8f3301d238ac04a80011bca25fc4ec839307ee3f844d589f706820af40cd4001804e02fc1898f33204e37944fb8fd7011e29140108689195232dc000855f0d561a9c04090db1d8d04e61a9868b0d4100060138313204e02fc7eb812f148a27dc0478689195232dc1c98de51c563ccc25784950a2e04e40e683b307ba408c0008fe706c640dc013802101020e4c729802882731b3464f893f0bd6242205fc027027202fc5208e2b1e6600d415881b100fa04bc49d913b204e3f5c4fb808f0292008409088bf0ed6214a05fc12f12760a741c98139204204bc05e80bf10a50a7609c8393204226a20bacb830ae62fa209cca4302722902013c027143504e60138a1b02ea18b409c83b3068d05d631681391fd20a741c98f33204605d41a38fd5221e30dc3a6852f1fe50d1e4d38a3b0c1a18b48a1429d804e286209cc54b096a1572013c027148a29044fa83471171009e4298139004e0a7486287a30dd21c644be429d8c3a290414e893a82730e8c49d8853148223b407c8683079a276c39e88b90df218ac09c81150d8e28f21e6c02712f90e8e30e8a41053b290c60d8a36804f23b46f2829d004e27521c3c7af01270da455c4027878e23b404988bf070e214c013873d0e861e6437883a313ee16147e8808f127229041e38093117e33bc1e98845012a1e7c79380af1f650e8e1e388ed0126020445f885306a201ac1ac8b10804f0f1c4768093117e0e1c1d183cf004e1884422422d8bf208b214ec29d01f223b214ec383053a23b42d0893b070629041e68a3c8b43214c30e88bd117e220c3dd85a111310a76520829d011e1df44fb87df11d90a761678a410c4a0a7447646258e6e23b21e6c3a3079a1cf43cc834d0ef243143128a308c3b214c47680f90c3a379431683c7057602043d888b88c3b23b4428863b0746290407c88bf0e5e1cf437c8799127218740ca90c5022a1a0c3638a388c772144152862d14820f1c47680f9117e02040358ab70c630ae467782ba8c571bac51f4625822a1a0c363808e8c4338144fb461d86a2023c1d790b70df21cf4885461b883e15bc2b686128c2b2bc42718a9e8c27393c006800f16b914760a888be88330d244e143c98a86156a170c351069e2742148c419185e30942178c2a83830a8c14888c1069a0e0c170808f038223e452f80f314a10e8673c8a0a8523005c4f3831907420a441e4873d0df243d2148c2911369070600b89e7148201b40a580170a3a020455b82ad20e62acc0e08f5d0b1e06fc2b190ab0d811476140861d07420f3439e8a5f0df21e6428e8a5514d90d1e34b89f7068e4024291852f011e0e1c338893d16de) (q (ReplayFast.packedGroup 6 0x21941578c1b095e1574432901d101621942a488310ff20204431811900e203ac0a1883f0692072c5578aa1064a2a7a075d0271001037e304812881af029475e8864814b04b404584af01ae157408b80a50162022c157854b0a9226e41b5808e81af029406f812d0116306c1578caa814b04b4045804f025a058406f80b7011612bc60d82b1055e063c0cd83b110ee0b041c7835504c2029407d80d702f227e42fd82fb09a2126a052c16105620abc1cf80a501d5066e0c7812d011e058406f808b18360abc0a188750611063e096808f022e04640458c1b055e0c24096816101be022c2578c1b05620abc0bc855f1e6a02f424d8f0d16b505e63a580a50fb50586096808b009e023c289811781be04b40458c1b055e058444d806b022e013c0478ebd0102409c1b785ab1535058606f812d0116306c15882af022e0a4418984f7009e023c0b090230762050c0cd8179031e24ba0bcc1791215066e489818f823606ca0bcc92902361a2418a4161825a022c08b8313016e306c0b08363124505861ae808b01be045c148812d183602dc027808f00d612bc2af81430a6e1aac1b18081155e247208bc12d0116306c46a40fb82861d2c754864c81d70e3c06f812d011612bc60d82b1055e0ec416082f904c2233424e40df825a198404540d79eba126405fc247093502de096808b095e02dc15882cf205a240a05bc2b1016e409c46c40b7825a022c027808f095e407460d82b1055e02dc4b2890511120d0c36a88d9062625b205bc12d0116013c04784af203a306c158890b016e0d3c1a0888a816f02c41d580b711160464035818f1fa6236205bc2bd0511022e15883890116083c05b81910af502de1c4808b041e02dc11082cf025a0ac415780fb121a02c427b8b7e811702dc0458221025a0ac415780df01ae02fc15782b1025a0884167808b01be035c07d80b70712235c05880bd16fd037e05b808b04420b3c09682b1055e037c05f80eb01f740b47ab81bf095a18a40378773151d03ae15883890442022c05b82cf055e0d9c07d80eb03360ab207dd10703ae017c0bc822f030103ae41b8972817f0e24124808f059e3ccc075859102620e4c867836712a203ec2958b3101622e9c05f8057174230fc2198b9e81bf022c864822107160e24158811712e6037c1d282bd0e660c4208bc12f016e08841c58389055e0a0433188e7074a0af41a08f2520561c34388871b04122e440608b9881bf1a0c11190b51321035e157836c816f0ac42fa822081170ef479982b1077a0e4c11082cf025a433c0978389055e03a40458893110e02c406b80df0bae03cc0e780b71739037e0da8389041e0e2c19e82df06ba22b206bc389077a04bc0458887016208841588893036a0e4c16790cf055e020403780bd1505022e15883bd0726088416790cf02c2073c04580d700de0f6c1d881cd06862ae206bc06f01d20e4c16790cf022d022e1de812f04420b3c1578161016e1a340e782b1072604b486783890a6a0d5c1ea8e2b1c3616447578951095a02c45408b7b01be1c1c0aa85ef01162e3406b8de28a6b0d3c110435786ae02c45c24161877a04b4079816086af24841ab41cd859e17a41a781cc82c301bc04080e905620ef41c98221059e433c0978389055e045c1a78534822f04bc1678389067a0d744a883ab0162058408b85e9156514d65678cf3016202f454443bd877a08840da82b111b10ef611082cf025a0ac41de902d188d0ef611082cf025a0ac4256808100de2acc1de88fe825b04b445f854f05620abc47a812f1c5602f44a180b10a6904b6528854f11ea0924096454f855e26b229ac14b00d63b24540436b8dd61bf437a81190322052c15882af1d7a0204036844b153605940a1874b067a2e5c0df836b1d8d144e010829102323af41b780810a0701b454d44f7855e02f2211c6170ca9009e1dc802683e707cc54d42ad803a3f147634177855a08f429a417187223ed20b6c57d08fa05b40bb835f0a0600cc0b884090ace158c4fa842320b21a84289417188fa05b40bb817114ea3c8404784f7169d140e0bb857d0a9e140a2bec17708fa153c0b8814b0abe327464d8bd708d20fd463f454f88fa05dc2a784730abd153e23e816d02ee1aa42ad8549176a144a294c39521a5144e5a7808e8a233c8427dc4fb190a324c2168c7a8a07326c63f8445193913ee27d8439088a31d227dcc83085e31e227bc6a5048912fe64984e317e9129e13c8906849f0e5412744a59a76350c2168d4e892b34e421c8d3684ab15cc12a882a853f0a7c5fa447d81f223e2214c4290b9111c62148512882710a420944478852129a000c447000111462e38000889311240004445888a0002037c06f000101a60348000889f1294000444388860002220c44100011136226800088971444000443d887a000221dc43b000110e621c8000886f10dc0004435886a0002219c433000110c62188000885f10bc000442d885a0002215c42b0001103e2078000887f11440004415889e00021efc44b00010f36238847c878b392c1e643a7825e25421cfc3550bfd08ce32384f681ef0e9c07b4103820608ca1b8c213186d0d867cf839e84ff04e41e24255851a09fa124c2550491039627d80e4859b163416642d7831200bc6fe427d8b1a342209ccfd70271066621f8000827304e443289870461) (ReplayFast.packedGroup 6 0x622206c54d1e4e0684028837514290ffe07c88c484ab09541528866878b1534097836905da2b34359855a878710ec21c842d156e318c79c8c5a877b191425a425d8b5e17647e3802304b90ede29b86be8757113c52942a3854636421d4c63319490e9669e8d47085a355a157c2af158231fc2188c82855f0abc000843b18e90e7e0488089093d0e2e1c58d8b162a10ec6c0438b871600042188da287172c8c2168b2e846708cc6a0425d8e12097477942178cb6085c18342ef9a123ad42b182ef001a393209fc755027d0e2655d844115850db654b843515250dae1b6836b08861104586436d9abe2c242248d6a86d72c1420a8d6086c7110c63d4361985e110c613435780c23aa40a343558a6e11da130c2610a6e12843b681290d1613aa130c4a109360d4c3458481083e09842ba42ff8d660bfa1a4cc05155607946064343868610ac21b8b2086872cb42218d88868336546c3843b16390c967ed86b5048a32dc6844311958a31f42188c8686172b2463f843119150c264c08f2685df15941ff84848493092455f42bd857a2b02173cac305ce2b02175c5870a021c12153c2a705d631ec2158c8485d7110421a8c7485bf3a0435b42c5814a3faa05bc0b71fc90ac669e8d4708622c0a153cc8118ee10bc64742a3967210c46d442a1889e1fe2145c8c5052221f2130c589060d095e10983b91c0a2dd2085c8bf1bca21f2056c8c9015a231409c808f0d2e050c5fd8725110902b646488c51dfa231409c88bf07861a5c2a980ad090e2f02056c8c507863eb40858257004604e405688bf0f7e3adc125c081065908ce57e84311a7108b621d842d15ed08762528495085e11146a0421186ea1e3a09dc0cf096503ee07d9073187103ee7ab8b02819f12c42568a50819b0a642bd40c383822542053c13b09ce11b42cc40a1819e1ef43fb82a11119024e151829912ee0a8c130809319de23a2049c2a30465013e3548b4e8083013c02083090126029c16f88b301421dc455c804f0082030c03588be818712b411840a1814e2df416f88b3009e01041408003018602841258473214631bc0fc8c3a814322cc5aa80a1006a147445f88ff0ea6146c5e840c380060e6404e8a150495029e04982df1166013c0208b85018e030c55c8b5908e600b46378f5503da312a027c2df014e22cc0278093170a032c635404f814e024c16f80cd16aa029c459804e819b0b7c05388b316fa0a2c14080fb0ee2024c06640fb9166001400190a904220da477240d3939a1aa47818346814f3aec020404f809e31aa049c27f0125013e05384a30562010454c80d3156a013a053c0d31572010429b8310809f034c55c4041809e01041518a20809f0b7c027822d012706ec1b4404f862a0b7c02088bf00da0a9c049852f062a013c15882df008222fc03682a7050219fc05380cd16161bb4225821d011d029e297804f00820bbc053901b011d029e16f8041117e01b418a80fa809f0c5416f8041117e01b4116804f058a14bc1b482ef014e023c07dc44b050232c420687631cd61aa407d40a78a5e0bbc33f8281075212e410e895f0af209f41758dfb014e1612162c2a3144908b616f8041117e01b41538315157107367eb8bd0809f12cc020c2a7062a0b7c020806f0376024a020c1cd062a0a0425782b100823eac02787b680830a0418a8041120e12bc158830b054e059c18a82b10ade446414082df06d20b1433c822d060e3d74151829914962232116c6b30d523dc43364041862a12bc15882a705be0a040208369009e08b466a816798d231ac21b8ab880830a0425780410c0e08b42d7831505620b7c02785f7011e059c1518325009e023c225806d062a12bc15882a706820d0c08d828d13310d0e55086b315510c96139842282cf0a8c453828d112e29340b388b70d9a2202153c2df05020c4419282a306920d0c45382a7051a0a6445a8897111a12bc0278a4d02ce010404788b7183e2202185c659199e0c2a1a7c08f08962b021a4c2df117e0d0e151834913e10d060278c1b21110c96151831789523b0c20c430b8b42196c185888e862b0b7c040431184fe22ca184c4b103990bee53d83df14f90be65b88a79087e2dca173c44515750b7e82482a301f223a2167cb4316960af621c8b2c85630a0430742af957a10b455d428982da00b434f427fa09209861518a28848f091c1b382470502020a010c021011d0926647844918ed091e29d80f9054623aa119c28d1341083e646820e82230b9c088422f854e0a3414c896a841f0a047f5820f1981088e55e84df1581083e10782811fd60732110c2a3054e0a644bd41cd85460732107c4db08fa0a0410781d78546075a107c53b0abe2fbc75e83bf20f23f8c10983c51f960d8447884fa8413082463d84311909082621e844918e9075e14c8976839b0a9c51541bf837e39145e241cb9d2a3dc42a483171a0506fe6a3843b160506d60da8afb087634fa0dac433089a2be20d7c0dd159a017c191909d2072190c00d8219035d06ce0448e9d08da02ea0cdc5491cb5063e2958bf882c3000c204412d98e22b1c0a98bf6822f1ab42e940fb889619f2075c52f0a6e403a06bc6030b49029605282af106203ac06b80a510ca0abc43486e304661924432802b076e1a5c13f901d0c2220fc04087f9068e01c435586c881d7029442c80d7014a))) (q (ReplayFast.packedGroup 6 0xa3443240bb932e267409c80f7011d023647c80e700ff23e404683c710ca03e403f80b1017501fe0c88865002e03e403f80cf094604ec05e8de5170e2e0c0698e771cae124c56e408d91f20234514407f80fe23e205dc89d0382268a03fc07f0167379409d407f819e01fc05d88f901ce26d44628865019e128c05940e790ca0a0477a825a81a725a4059889281770fbc47c9065004102ce03685da81573f1473280031d320d6405540af837e32f2055c2c10c9616d411e9135066a06f2053cdff01e9024e00488f880ff024c432813900fe09fc462853f013f01b48ae407f827201fc04f853e80ff04e4053809f00fe219446281c11299029e049886500fe029c80f80bd0ee62ebc0458a28814f28bc0498139011e01fc0528951141604846098feb0285024e09c80931196027e01088f88127112c537408d814a3bd203fc47d0f65016e052808280b31e2c175400980b206ec0044051815601fa004c05900120144067884e80a3016443280f9010201bc5644009814e00246f28bd500b203e4028808110ca01bc8398ab280a3002402c80f900b604bc1b483bb00a203547698605011a06240c5809f06ee04d416981510a821aac073833b15621d92046c00900b203e402d812f06d20eec02880d51da62194046819d16b6027c757408d8012016407c805b025e0da41dd805101aa3b4c302813d011a0ff472f8135058e3dbc049834701a6077c19d4093858e1aac358884f06760b2c13585cc811b002402c80f900b604bc1b483bb00a2035409e8de517aa213c10b82b304d600a2028c05910ca05140c481db00a23bda02dc0091bca2f54097805910ca024c07c808d057618b405382e1015e175c0798ec70f5a073c0c4876500ae016a057c865010201bc55c40a780b20ffa046cc5918720b84131812280b730ec6358c6918de15fc2d1843508521ddc39a844680b3072468880091bca029c873812f00b2062c70d818d013227ec48382b307ce0dec206854d1cea12ac257854707e6016c793887b0f0e0fb42b3856f21da3f9c2ec81ae80b700246f2840d00b2386c0c6809903160f9c05383e107e604bc4fd890705660dec3d7805b0119029e0048de500b2062c70d818d0a9a029c73a87850b3a043a053c0091d4601640c58e1b031a02644fd80a71e4e02ec297868c814f14bc7574059801215341ba8d510342016409b8d1080b315341ba81a1072e3acc0048de5025e062406e81031a2212ac257818500b2001430280b301220e7c20c89071cb60d4c74b821c80b300241cb818906ea15340d080dd0206354475980bb1a2212bc2558de517aa0de4206854d1aa21784196825d04ee16d474b822713160c441d482b0801303e402c8009037502361e2811714e1002602c8f4f01e21f141cb818d117e04bc20680a702ca023467784bd012e002479380af208e061c62c8ab702a605d2004c40d025e002402f815f030f01040ec8aca82bf103462c8ab7044a057c036853707e102360b280a7081a01647a781010f8a0e5c0c688bf025e0d440cb80a90b32316455b808d02be13b20b2c0590f8a3444053840d072e06340b281971fae16620b2cf4f05da0b94178810101e2439c1cb854d0aa237a41808165085e12d20b2cebd1fae192c2f8832d0c2615bc20f40a7881a01640c283f3014e34443598ebd1fae061c19684210611029e02c8397031a3d3c078812f02021f140c280a7056608ec20682ac81b301b455c40d58bae213a02cc8bf025e016406c809314a20354036816506d23af40c28c5902be14dc6304185825e18c20b2c8bf01b2016452880d500da103409780930fbe3af423640d5881a15340978093012a07341dd87af0fbe1ea419081a106ee06141f98039015e045428780d50dde1bd40b2833d070d07361b48163157105165aa802d1eb2067206cc0d900b222fc09788650a9a10340a28005013a00e401a910f032e0ba41bb81cd04123af4688855b08421acc196420990ca051c1048387828e04f43bd812f0a6e4114688832d1efe2adc0ac8bce8413219462c8209157107360e68864828b219420680d900b222fc09787a906d208940d881971d56051475987591d5e062a112c865025e33bc0ec82ad0476316206cc8bf01b208944324351920e3aac50f42258a9a121206cc8bf025e219420680d907321f7c1c3816386a20c5a06cc865081a153402c812f1d8a06c448381971566287c1df837120be10bc55d82810bc20cb455e842b157e0ef413b8e6b03ea2ae202cc12f14a20f4c2a6840d032e2f544cf805901b2058c48380b307ca12545398ab3044a207a24ac8bf090b10bc038416381b229440c4818d06ea0f4c0cb80dd02061034097816305d212540c4818d06ea037408184850932316a174c2bb05d112662428c5f019e00042188c6108423172242c189031a0dd406e810307e608266888651019e1084104416387a604bc55b82bb07e6125455f8651019e108419640d994a206241e981970a9a267c057811501d2103445f812f012611b424283f30a1e058c37b86f101b212562518d10890b3af4036446d85761e020edc19d0312076c5ad442f8a6e156a0cbc54d032d04de2a6809f0eca122c3d480dd026e1dec5e044239a522bd421e8d2e883306341ba854d133e06241f384c91bf90876689821c8207397c2668102881b103402981db0efe) (q (ReplayFast.packedGroup 6 0x45e2578010822712ac008410f8abe0042083c55d0021040e2ad801081f7155c00840f78a76004206ec5bb117615a42ba40d99d2a004206ac52f002103362d7830e818f151400840c38186031c59b84411691031e22484431b81030e6cc8b1f082a363a053c435087a2cda04ec08100cb14dc008406383ae1fcc14b87f680bf0e640c580110732029c02f8a1500c6027410980c303ba031c29b80650d661e2c19640c7802233bc0538ea9011e38bc5a740c3814e017c1cc8fd50426030c07a83b9018d030e0088399014e017c50a8063013a084c061853700ca1e2c0668ee10b6a0cb2066c3b90732017c10980c78e0e1c72061c01119de018c053805f1d520e64047809d042638bc1eb85bf06523b8202fcde5014e22fc00880a70fe21a347ea809d03a60da402a805f0a5e01aa031c3990316004404e80a70186000c031805f0d1a0eb428c84fc81871c7404e800f098203740618ee10d3a00442a485230a0d030e00885490b7e1704286409d802200dc2a4809d0ab500de6f2801119de00dc05381431faa031c04e80c3117e033400880a7117e33bc01b81431faa023c04e80c302360464492891d069a1f4a066c0f301ea2a82063c0a71faa00dc1b4409d8022030c01b8fd5014e0e646778de5031a062c04e852f1d5e0da40088523011e14dc45f80f501b2201c5f54065802214dc297839900ca00f4051885e8187004405383990186020429681cf0315030e01b80a70732030c06380cd0502285402b80d481eb058c25440d7820a22c206ac0a71faa00dc1b4808f1bca22fc06a8b4f0d06035c074cc6d17d6138463440d7862e04143e740d5a0120042066c0110732063404e8de5006e029c1098cef0102035c5aa83c104f23af47118fcf0389031e00880370186029c2a487f1005e0eb428285070dae30647e140c38022029c1cc8cef14261dd201bc399006e062a04bc3ab10b10196008852f0a6e2efa01dc47b053900de06180a70732095c1e98011006e031c297803b1f9a157c2a08f8d09a61a8c1368336806f0044063852f0076084c1dc83991cc6029c35e86bf0d36300426888e301be0cac1e9809701460bcc01b88bf1fd2019436b806a80cb0a3c03280cd220100ee01d82f70d7d01ae079806a819b3be404780a70732285402b80d5019a2ffc60281f117f903560ab8294819b0a540fe81e31819031e00880a70732095c109831d07720e0418d86c7011e14bc38380c7196a45543578f790052015c5a740c7814e0e6412b8ba91bca084c1dc83991cc63f541c0831d0636031c06688a90b263c4c78e824307a50336008821307320c742978ba90bfa094400886b51f1a157a063c0110d8e023c29785fd0732158c20388f30bc6434c179841b169d030e04e83d2802300444324099846602641168d368127030c61c80930ae1030e0f0820103d10266119822d00022be2049c1e303f62b7a048cc4918b207bc55b408b836a2bf421b8d40806b2bec6a4843f036a2ed46a5401191f200d409780910ee602f4118808b0c5a3ef404980111706183c18a8113220e2e3c0f68b8081270e9c01a4091806a0fdc1184067887e350a01aca2908fa024c11880c31189005e01a8067002e451201ac0f7006a1524290855a806b03dc29b80c701ee38ac04882350556019c1488f33006a0c4c0528017072604bc04c83d50e9a13c4383810f019a0c6c0a140cd8abe0c4c0978b0f0c4e3ccc27a846922aa409c33340c781ee019c1488fd706de197c0474091a04e024204cc627017a2c3c25d80dd02822b1a048c0f70a6e029415a83b301ee3ccc715803506260e4c8118aeb1d5644ec0d883710e9a08aa035ca9b15a61f4a033c1c901ed005e07a8017004201ac4624017802e149c037401780d6005c07a806701d2231200bc0f514a203d41c9812f1e6602640638e3f00c2005c048806700de03542b0401781ea005a063c09901ea03340dd80c6819b03d407988c4818f02641c98e1b1e6638ac6f280f5025e03dc03780cd12ba1a340d988cb00ce0fc40aa80c6819b035409c80f70d4a142442780cd082e40842ee40f7814a213a04cce2b01320e4c70d806717b503d603581c90521031e5bd80c717d103ce03387d302a6056a074c02106b604ca066c84f0022033c4438921019a01b486f40919c563ccc70d809901ba3abc00d81310041022604880890ed9039e21f83df15f5034e57f8d4b089a353a05dcfb51e62234a05bc43f0002366a059c44d08660664589408d86860a8a03fc011095e23d40678011095e0b1445f808d00da029403f819107263ccc1fb808307ba03a405e833d076202cc0c886e5016242044cd4095864a4552046c011095e2162008c07f14da0044432827f0322128c04687cb0ee611ac47c408d812a38ac47c4011814a3ef40dd807f027621940528191019e128c82088c500da0e8437d80b7011a08341098773217202ec008828d133902ee1468996816f262446288650532033c432806d0376029407d408da00a23e203fc07f149a11f403f8a4d011a21943628a29038202b2046ca4d07ee23e203fc07f095e216403f869700fe12bc04681c9117e064405e854b1fae3f34047814302321fbc5bd40b381022a02046c07f095e23d203fc07f11f202340598106811b04ec046807f050223e41c99005041a219418c801701a6265c05b80ba81a7) (ReplayFast.packedGroup 6 0x20409b828b029e0ccc35380e50a8e04fc24381de829f082c1c8812d01ee016c041820101aa01940a78595194624042f588d8829f04b409780f701aa019404081b7029e07c2105c12d025e03dc1ed8fe1076a050a0f8c0650659056609780f70b022e5c0a1412d81ee0a2c03280d5025a0ecc81183db01020e3c13f412d80ca016c25a80f7051603540ac812d039e15dc09e8693208604347748ef31f4e0e441648e8b05c6127a096c12f00ca009402d80f7025a0a2a0acc02500b603dc097828b00ca00ac096c0810c4e04b423c8503166904fe16481b7065904d65548aa3088a2aaa00dc481090615d420e801a816304d409d813e80ff0564058807f15da05d410580b103e232ac01088da83e31de44ca90e711b501fe0ac81db01aa0594087807f02e20a2c0f88c9a82e33fac12381710569091e5b388270c4e082c6528b0f0c1a26fc4cd420b8416218a0f8c82703e22d9c1238b35161e183446d8393002e05d41828fe51335091e8a181f18a1e043c0f880cf00fe112c4a6819b011d05663f7894c829b0534123414f8e96050c19783390d6d05360a78a49029a056421b8c16831f2aac21a8aa6829f091c0c78a49029e2aac21a8aa4848f0a5c12e8be1086e2f8a098c2471e1a098c09880d5055b0c8c7c980288263091c78680d51f263b1a06dc8bf012e036c55f40eb826203aa151c5470f0e039435b425d852e097420a8bde853b0aec65382b8814f029c6e08b49086e36c2131c12f03b2098c12380d501ee2f443ee4263848e035401c8f9f0812159c1f6812f091e046c07b8142848f06dc153423b84c60d8422484151849081e124841506c507a6052865a83a310dc21e8c2e83530744045c08b035210dc5a541d19b8636a421e8b38835310d4045418f96122c1c21a8b0c82631d2c08fc11b020d036e5e9815918d5012609b8f8f007a133c249848708ca151c2b3804901c204c42624085918e091c4334069826e101420180050ace15945ab8fc0809300f40708dfd1d41010e0c7829d1c8a31f408f8d190352010c0f5806916a6081c6ac8f931912300c0248fd917ca2de420f8fb713023adc7ef859f18622f0c11d8ca1061a036c04281d0823f31f406c8c7d1a9a04ec151811f000a000c72688190ac6100c26581e8853b063c58d8b450b1a16cc06c90ab080d03662c68bb51caa000c204819b090e03620c7c18f16360a7459e83df16660ab46508013037216f47ef82a31c9a000c08f41b9890e06e2156c29d167a0f7c59985c51c8a0ab409d83e916a50ab60478fb709c62ab214ec12f0539063e63e8071031d0a8e17786de831f10fc2e2818f05461e2c68342a3887e10540c78dbb02760fa40ff8cd8831f10540c7828d053a04d47c981ff187d0a7606a81619c9e107c2b18160831f22fc099818e851b04dc243828d0a8e13a414cce4f083e003c4b3429786da2a52053c0a7165610546d34295852a2cac21c8b48852b10ec21f8db085230a3c6e0843f166d0a3e1ef844d1691097621e84351529022e6d98415165900d6045803480cf019c12e428d826e131a13fc10d0591019e13f843b00cd09fe57c843915fd078e5da82ae816f0b9c05b8dcf0892365a000c001068210b40f1426d9586324c21d8c848487090c47e4263954e2a8c2208aaa80bb057c0d0805d13020efc78484ee84bb353c57e843d1a81096e3a58e8484a30af421f843d1905091612280d91a99091673884030fb210142b190ab068d02ce1c580b30716091458b842b16490036128810f001616d42d785b10ada158c2b782b9057605d408181c5011e15045a7800d055e096c131816b0d5e135a006c00d02da37c41368c991149078e2188b3e800300046d6400b84ba09441b3800b0b6205d42da85af036a384c12c8171011e09b40be82f703c509b60298aef00f9078e1eb8b4d03c60cfa12ec25d055d00061a0800116510976128836704ba098e00582619e46060a12ec03302da1a7c791800a84b7084c7c685b50b5e332c88a8f93000a000c1e8912884b30ad436183b31c290946328810e848b0e2c21b84431b05090e30688da847734645e182591bb108d66298c510c5e315204dcf5d1f3a026c78741d18dba1c2c0e8400d800a003403e42339a522be40f78cf084630e147ff422d977a10fc54542278b16008c35c40898b2e089a008c089002108ae12e8010812b02540084227873a0042112c261002108761db8010842f0d5400840eb81d600420e5c1cb0021083682c801080e701cc008419b83360042104c5f90021007e00f801084030dbc0084047808e0042043c087002107ee5f7801083e30f24008411f823e00420f6c559002107a62bc801083c33b3c00841df8bbe00420edcfdb0021076679a801083a73fb400841cf862600420e6c7bf0021072677e8010838b323400841c19c7a00420decc19002106ee7958010836b0fcc008402b805600420d9c2f5002106c61228010835f2bac00841a7943e00420cec75f0021009601280108333069c0084197a2aa00420c8d01d0021061e8608010830b3f2c00841759fae00420b2cfc90021058e7f1801082bf3c9c008415b9d6600420aacea30021051675e801082833aec008413d8dc6004209dc549002104de2aa8010826b146400841338a620042098c525002104be2918010824714e400841218a96004208dc54d0021)))) (q (q (ReplayFast.packedGroup 6 0x2e6635814500c902b60d780a881571f2465440a9829602043e9406d80da2792053c019016d027600c8102810f001408b88bf019e02040388ac880fb04a4122834680d315cc1d181d680b7165c7bc903f1eb612746694005828a00640ba808f004a01a408b805b1e6e00147388185000602e4328864b0ea23e3412680071e7209f42c68175176a01f4043814906be060a043c17f0d52014203ec6510c8a0274043807d102e241a03ec691120e0ee412f405b804a01a404e807d00b6009403486450c9605d4010811701520a140538025022e2162053c20f03ae384c0bb405b8152016c18a807d82ea00940348bb50ca2045c055405b814e02a402d8175004a01a45da8651022e212403e80ab9a8e0f0c630407d80b605d40b6802500d22ed4328864b120e093411e80ab06e600c4127807d06fe014c0748331068a20fa054c17503c601a2053c175004a01a45da8021022e0a14157409d8ca23faa02dc16d00b501a60ba809d00d2029635e86bf1fbe098401d4069813a01a405b409599ae04d421f834880d30d7c04e8175004a023c08b8d4d014a01a404a840480d31ad43a88003007a0774053856b00d1029e1b28cd715b210e421d8a9715aa0b740d889e2814b35343a886a50b2e1cb4203818515de114c5a680a5087a10e433e40a588a602940ff8b24814b0a5421f84e3154902760b68025022e1afc04e8033200502760ba8510812f113414783df09c62aaa046c2f90fda0afc11684e301822a9a03dc53d00f60b42045c18300661a7a043c5b5094d01ee06280c905f5019604b84a302810166251810e809307b401040398542231a012c10f00330194012804900321acc76e8038804b006435980651dba009402c808a80d329fc568402581aa019400c86b300923b747c986ab025e30fc02c80a7011e04c401284e5164607fc6d2405d83ee2bec0ff8d4a807309241038388804b009401c404980321acc032812f01ee035409b80491d6e186c08b8069194601744638ca50c5e327202ec06500321acc02481b701aa04bc2308e4f0006107c2b18409010e04dc047805d00f5021e5fa8bed08922a6a03dc119129901a606a812f00ca04dc024861b053212242a3404b8fe202a40c44049809200643558ca9025e036c047404980321acc032812f01ee035404e832d009204dc5e8804a8093035403280190d660274156832c8033019407b8019010e092c0348049025e0194046848b00f6023c07b80d50f1611840db8e4f13023f7c26c833719520b2457180a4811b021c03481370032019409780d50a8e0a641e7407b811a012403480870032019409780f701aa01ec245818d072e0b54056832c811b021c00c8065025e03547a782d5079d01ee03481370a8e021c09780d500f5021e097808680d3019400c812f00d22ed404e808c815b1a340b94069803201940708307036e08ec0348065025e006407080f7015a1b14183878b1fbe030c19b88c281c30064032812f08c20a9a034c36b02a60e2455f404980d204dc0248065025e035430d4069823e03840348065025e012407b88bf1fbe1e2c19b840a81c301940db804880d304bc034808780ca2ed4024406980920064032812f01aa01a411d81370c3501ee04380e120760b7a034c049025e1182024c065003202741854039831e2a92012c1d1185a1054615401980b2019409780f701aa00e4024808f003201a403d80250d4e32a406dc72317f501ee45f87d90591009601c8137025e03542438547004a001c262903b0cca1ada012c039026e121c2a3811701aa03dc0978065003201a4024802508120ce42b386b7098a1a0c007807b059202b408588b101420412034c1370e96012e20484050ace121c6144019807204dc032812f01aa00641dd81a1009601a424382a2809704dc03280d51ce2163408b84870a8e29741f64019807204dc032812f01ee035400c80db2229006607b8065007204dc072804901aa04ac0c48ccb00b23e4c012812f01d60064002800317a2012a00cc03900ca04bc07b80d508120ce420286b7090e32dc3c985830bda0062075c1a302be056c0d3837b07a22f441338907056603d421140e5806605ba06dcbd1033e06841df86288073047c01c40a5815a1a243fa403981aa01940528039222a016407b80da807300e401e8188814b016403280d51f26009407b80a503b2039435686a7059a44547388edf05fe059c01c80f5020e12742a08bb90b95039607b805900ca036e04081a8814b03540528039006642a45ad8802814b04bc047805900ca035488a8409201e07247118c9d191632441e5840f0821016609780d500ca0582012c065025e0354075816100b2027406d80e500ca009411d405981d604bc0328bb4804b020c052809d01b6009407280f7025e0a2c032808f00b20a0c403806d089e2ce202cc065025e03ac06a805905a903ae04e80e500ca023404e80db01ee0a2c0758edf059103ae03280d51f26027406d80e501ee04bc145814d007a3c8c20486b701d6409c0e78cb681d70434748838f228d027607b809c81b703dc032808101ee08040728065025e03540ec805b02b2043406d81070236050c7f0839102f20894075849c81cb03dc032805b010604b4040815904160e4415a80e5034e3e5c3ea40e5825e04b407b81430e96082c1ba8377040203540ac810d00ca) (q (ReplayFast.packedGroup 6 0x4413c821104ea03341bd8838802300446f84095800a08ac13c8277077e384a049c02b00a6006400180250226024c0068e968127044c00c8093036a384a049c005022608ac00582bb0176006414e828907a1022e57c84df160100ae0158024811309e41dc827706fe0864708860a810b002c00281d700f500ae0298003022600641578019000a044c3aa80850a12023c2c685d90b6a32ec0d584df005502160898019010a0d7c357816b03a606d40d88aef2229021608980050b1a17642da8019001a024a029c019000602140298347092600ea029c0850032002c002802d02da02ec04480530512044c0aa898f188e0b6c02c82b9057608fc3d280e31ca606b2042c003010a05b40d6808b0006044c00c847507f602140b6800501ba025402c821f012e029c0fa8ce1014a2d8a053c00516da0f34052c0d110cd025e00282030c7e07e443380d116c1025604580030226006423a83fb010a01d44f6800b000a074c047816d05720aec132826904d61e940218c470b7e025c0fe809507ad025e0e9808f0032114c04ac0e3048206ea045c003010a02ec0b68019011613ea042c019000a0d1c089808510ce01bc167408580320d1c0898451193901ee14d886680c7219c1528848808715d42f980b48037120405f8de2800702dc001400f8aea2f2c0e140038036003c00190f3014d006e00780031c8a00640ba8f211fbe3edc047809519ae02942718445087e2c7a007c1751769000e06c84591c8a000c007828d19ae006c7ef8fb7011e029421f861503ce14cc56d401b851a0832007c003090e06642cd803f1752070c0cd8fb701aa116405c82870215000e001800f0036166c7c98f5b01aa06ea00dc4591c8a010c00d8fb7036e0782021cfdf09e6078200dc53d0032335c0f0801a801f006422c8e45207e14f43b38cd7001e072c4c08fdf00f6025c431400f89fe3eda001c4591c8a000c248848d0ece164c074800f007e070c7c985f301aa066c2de80e10186034c7db808f012e0392007ce4508b22b3429e80cf0db61cc40688867000a07a4603801900c6034c0388ad4800711647228003001e195c1e5861d00de28240218acd010a1b6c0698ad48087391422c8a71007e3e4c7ca8c0301aa3f640708fdf1f6e006e04b808e801f003c22c8e4514e2021c7c8801b033200fc0e18f9518061d7406a823d09ae3f642a089811f6e023c54381a516ce09c4225817b1955006e0078f91090e021c22c83ef00863914566824d0e6208a400d83eb04f204ec72d8547081213e425b90a880372b3411788670b4e2052007ce4508b2158c2cd85971cfe0a4c00781b9051a1ad2007cacd0a7a032c30e40039c8a116475b8fab02762a1c00185650b362b34007853d019e032c0628866801f3adc2dc80870272188a001cf150006003c75b813b0812006c72d40e98b262502073c57304a9039668781eb1411034e06180e107be081450440c38186034a070cae90186353a067c53d159a1b6c31f8302810b2b344338a4b0109031600c8186816711dc05940c381ce2bf420a8d48816f044c01240598032016406780bb0032030c062816d0032033c05d80c3029602dc69640c3818611a462f40c38032318406781d31e42030a067c0cf03a6023a067c0cf02da02ec00c808b019e137423180190749033e23980248193311465440bb82d2022205bcd271a5e0fd45ec40a599ae0d242718b491a3a0794672404f8112001400c818102f6013c0528451180605d404780b70d523b8c5a740b780521e2c14f404f816e02ec0b28089003206041af808f0192013c08740c9803200a43b18be7053e07fc56440bb8032076c044817b01fa06041af8365000a3e2c17b8ba91fce3fd43f2819d1c4632dc717808f0d0e08d465484bf09c607ca05bc019041a022400c818106be0d940bd808f004243bc0128113009e02dc01482f71f3a1ad4719803a816f07743b18b4e809f006422e804e814b022400c818106ca05ec05b82af0d5e074c3c480f9032e43ba044c08903a60094089845f08e605b4091808f053e03a4064821d05ee07f45f340898032074c0478f210067326c64584e117f500ae1ec8dae801700640c881d30042002c08988f48017002c01581d3014a3c8427d80a5001605b4044402b8176074c052800b1e4213ec0da80a51fd600cc798800b005605b40028e13019e0aac07085b704b1033e0528e1303a63c84002817117122e3c21c8b8c8177002c06780a503a600ac0b681c51c26094c0818b9701ca15042858a6901de02ec029816907c613543c18efe81cb0df41bc8ff681c302940b686bc80173fac052816d03a6118c113800b1ec1033e00284b480573fac052816d027a00ac82d90430f1a27141c8838c814b0d9c06780e103a60292067c367019d0386070800506ce3fac11381830302007c00685d881c3038422e819081c316cc0e984251929036e12188fa819f060c00f8180819311fc0b6817c818b31845e78c63056e316a05cc0b902660d9478c85ad1bf211a407d40c398ba10e463140c184a209b205cc5ad026603fc1b2808a8157021c08740a9810e0092026c7d30152052c760802f009a137407486d7015501365f5810f08e6117c6378c69009a168c20987570ed211c2055cbeb01d2138c77d821b015502b63d6810880e702b43e980a90172117c0748073011d) (ReplayFast.packedGroup 6 0x8e00380190276008c018868d1c6238cc00e8e4e8063001c009801902761fc40c4803102a23c8477d821b08be1e52018c007003204ec7db802d835e00da011c0070026006409d810d003601842138fb71c6200762e786b48037006409d800d82a23b04790845f0019001e003813b011e00640194007803204ec08d85410e96050c003801d214e0c9c19180110f82006a00ac13b0236150426a814708d2096a003c0070276046c3a58e7d0062050c0098019002a051c8538327064600b200ac13b02360042003c13b0236004400a80310276046c0a1874b000e009400c81130046453435a83270d7d001e00a8031028a046c09d81430e96085c0898eb9006e1fc400391031d5e039c15c90a7012100de09d811b173500c609d811b0e96006412d82af003244540604015802a000400ec013003200d200ac11b027600642a0801d1f620b0c00a401d823604ec0a180190a82004c00e84d70032062c0c48147038e0c9c191801a803b00642a090bd0276046c0a1874b220600c43f2801c806b04ec08d8c9b02ba31ca018c0190a8242f4193802d8fca006e09d808f1952088c00d84df189e0794620401b987a079462640158276046c3a58fb1042a00540254013804a021c090810b0142004c341801a802722fc012813b0226021c009810b0142006404782bb0191004e00080190276004c5da86bc8047119c73840118f5a0852006c14100030034008800100320302008c1750046021c20f80110969008e0ba8001005a00c40028019083e0044011403180320004016812902ea00c401a808f1f6e3adc4c08fdf0076125c0548039006d00ee00c8653118e00e46de87e90522138c21f8c2e806f02343fc4035803200b40ba808f089601b456040318032000403e802d82ea3c82011c4b500f9000600c80ab14ca0064000916c802315bc000400f88be043a006c16d01010026005828a800f0e6412b87f08007001c01682d6800300640d7800110020034000887d00de00640078175069d000600c803f0062003c0018035000200ec24884930012066400882b9057614a402f4011801200d400780190006000401d84870926124401f803100ce01a4023807a801300d400780190006000401d84870926124401f80310022100487f806700d208e4433824d0535000601a8009003200fc018800f001a000c3aa822b000202c40478011006e16d401180e700a202640a1874b0926121c2618239015d008e13c808908b6008c028401185720aec870805e800300fc018863d007e08ac0078755006a002400c8031001a000c000808f006e16d4008805101ce09e48549115055d00de2ec858d055d000601f822b001e1d5401a8009003200c400680030276142400885d9212e16346518a5900020264319886701460882008c2af0b6a158c1158199222a32f48548ed9037e00440734035801200fc0188019001e000c05983470b1a1d542ec8037222a00f40c982bb06a6010401a4037801e00640018347007e02cc2c685d90b6a002401880b1006a0ae415d90e1006d00d6007801900060d1c01f80b30b1a17642da822b0eaa00c401a80230112039a020c1b3018e33f4806403f803207ea018c0b702ea003414580710032003c1a7402b80ba30fa00dc0d71191003e006800f0049004613c83b903a9003e0898080801b000c00c8011001a044c007847500361f8a007c019001a044c00880030b3600fc5d48f5d00821e440078043008a0d1c0b680bb00ea1d6c3e682fd005600c45d885b704f2016c2a181c080633d745d483950056380c005800503a6023c024803104de394c2e1402b8016001415c802a809300640058005004e049415c80e700a10116008859b1eba003400781130b9e010a007c00d039a011400c800d0226000c008859b1eb6002c00280e700b20d1c01f8627001d01160088f5d046e166c7ad8041175200640068113001600140018027008a193c6f687c304f6179c0118048808b00445d48f5d004e166c7ad8019001a044c0058005000601140188346808b0f040088ba91eba009c0208791007e00640068113001600140a5800308de008c0248f69024e09e4047851706ca187c119808b008a34cc0f78cf8809306f40478a2700a1010600683f900223d745d4803f0b360064089815500063a3405e821300820d1c029809b1c220124139800f8b9e003a024c04900320d94088817e80a7003400c811300223d740208003068e173c2f94041803200340898155017a00447ae8ba91d1a03b4005800500ea263c728849d207e00c602c80238082018a006c011000600346638023061500ae0738058801b00440068023975202e47c9400d802200640028003004600c4015803b0b1e39bc2ec800d04f100ae00c802a8063000c0088019000a08ac01d802b806205b405d869e8047006400580050572039c02c809880230064002800300a600ac0e9816d0176023c04980550b6a3d440088f310bb2425c0168e4300461dbc03b82d913c501de0058ca909be278c512834b18d100460158053012614540b180551ea216d405d800b000a044c03b8011010a0aec2f987a521c63412042c02b00a6024c28a816300aa3d440088077022616d469083b90176016404282130be61e443d2827b21c620a2049c02b00a60064005800501260164073808504260254089846f02aa))) (q (q (ReplayFast.packedGroup 4 0x8488482310706009c46f40078276000401088e8800704ec0008021000a23ea000c13b0236150400c80070412000c006800f0002051400880130286116c0308ceb023a429c754831f174a0b0c14e8ba908aa01940154013800e003c008801300320a1a008c00108be0092007c00d0006001c00c813b0a82003c790821b08be29a406f400f800e004c00c813b02360d5c00c806a801b000c0038013003204ec2a085b31df62ed422b8e3109a60184357806a8007001c009813b0236000c79f874b005e006a001c003001a003c0038013003204ec00881470a3e13647188e330b9e1aea008c11b0006003400780070026006409d8001214e006c26c8e311c660072007c0070412004c00c813b02363d3c08080f119d63cfc035800105da009422e8028801b000c05480070412004c00c813b023600347a780f105e233ac0358f211df6086c22f80570f920f8419b806508162fc2006c003000e004c00c813b023600343a590a71cfa00440a3400d803200340a882f100d5003600c813b001d000e0038013003204ec001810d00460032007c00f1e41008e08d8023000e082400c813b0e9601847db8e310b9e043c22f8f790051000e009801900621fc40c48003028e054401680008007001c02b800300f100c6011800702761a34718856f0f71) (ReplayFast.packedGroup 3 0x3b04079810d071e40c41cd83b3129a01fc85c4003804a04dc09d80010016046c1ae81430006117c019400382360004005813b0286009409b828700110006001813b0002008408d88d4800704ec0008021000a23ec0068007000604ec0008021135e236a006c0070242000c000800510ce2cd40078740800f048408d8003104e04ec0008021000a189c05e80db1725000e09d80010042048447e813b00020084002808f075e000c4248867137e001c39e8b5f11b21ffc01387210ff9001e0018001000a219c1d780108007000c00382a90276023c4df83af00020084472800d0e7a004637c8195001f0454027400d8276)) (q (ReplayFast.packedGroup 2 0x2fec0ab835d0099000e00180010012046c4038bfa8007009409b80010012002c001844b013d000e01281370002002400585410006020c00b8005000e3b04079807315ae11a45348f410159001e09b80010012002c00f8014800b00040128003026e002401a8001004a020c00b8281026e128c004800b0236) (ReplayFast.packedGroup 1 0x27409d808f004a04dc08d8001001604ec001814300120d7401a40038032326c00180010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23003 : (runProg 6 (evenMask 217) (s23003,get4 s23003 0) p23003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h64 h72 h80 h84 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s23003 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4760 u14 14) u39 39) u72 72) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1006 20),(R Z5674 u38 38),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1756,Z7311,Z1756,Z1756⟩,(R Z2784 u126 126)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4926,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1201,(R (R Z6733 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u109 Z1905 109),(R (R Z7453 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z502,(R (R Z5174 u14 14) u42 42),Z502,Z502⟩,⟨Z1358,Z6827,Z1358,Z1358⟩,⟨Z2235,Z7581,Z2235,Z2235⟩,Z3465⟩,⟨⟨(R Z616 u80 80),Z5472,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7069 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2527 49),Z7733,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4808 u48 48) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,(R (R Z5718 u38 38) u42 42),Z1101,Z1101⟩,⟨(R Z1813 u103 103),(R (R Z7352 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2831⟩,⟨⟨Z292,(R (R Z4983 u39 39) u103 103),Z292,Z292⟩,⟨Z1217,Z6768,Z1217,Z1217⟩,⟨(R Z1976 u110 110),(R (R Z7481 u16 16) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3051⟩,⟨⟨Z531,(R Z5242 u48 48),Z531,Z531⟩,⟨Z1393,(R (R Z6847 u64 64) u128 128),Z1393,Z1393⟩,⟨Z2273,(R (R Z7626 u64 64) u128 128),Z2273,Z2273⟩,Z3563⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5534 u39 39) u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),Z7088,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R (R Z7767 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3885⟩⟩,⟨⟨⟨Z88,(R (R Z4844 u48 48) u72 72),Z88,Z88⟩,⟨Z1136,(R (R (R Z5763 u39 39) u48 48) u103 103),Z1136,Z1136⟩,⟨Z1830,(R (R Z7404 u16 16) u80 80),Z1830,Z1830⟩,(R Z2866 u64 64)⟩,⟨⟨Z354,(R (R Z5024 u38 38) u48 48),Z354,Z354⟩,⟨(R u93 Z1281 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z7511 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u62 (R u46 Z3175 46) 62)⟩,⟨⟨Z560,Z5276,Z560,Z560⟩,⟨(R u20 Z1415 20),Z6867,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2318 109),Z7653,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3616⟩,⟨⟨(R Z931 u84 84),(R Z5580 u48 48),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z7157 u64 64) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),Z7806,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4234 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4876 u39 39) u42 42) u72 72) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1172,(R (R (R Z5819 u39 39) u42 42) u103 103),Z1172,Z1172⟩,⟨Z1853,(R (R Z7427 u16 16) u80 80),Z1853,Z1853⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z441 65),(R (R Z5122 u14 14) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z6807,Z1329,Z1329⟩,⟨Z2198,Z7553,Z2198,Z2198⟩,Z3328⟩,⟨⟨(R Z586 u16 16),(R Z5303 u48 48),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,Z6948,Z1451,Z1451⟩,⟨(R u49 Z2505 49),Z7691,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨(R u20 Z990 20),(R Z5624 u38 38),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z7259,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u113 Z2719 113),(R (R Z4604 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4773 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1010 20),(R (R Z5681 u39 39) u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1762,(R (R Z7319 u64 64) u128 128),Z1762,Z1762⟩,Z2789⟩,⟨⟨(R u65 Z221 65),Z4952,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1205,Z6737,Z1205,Z1205⟩,⟨Z1953,(R (R Z7459 u16 16) u80 80),Z1953,Z1953⟩,Z3018⟩,⟨⟨Z506,Z5212,Z506,Z506⟩,⟨Z1369,Z6831,Z1369,Z1369⟩,⟨Z2239,(R (R Z7596 u64 64) u128 128),Z2239,Z2239⟩,Z3498⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z5483 u39 39) u48 48) u103 103),(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,⟨(R u29 Z1505 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4814 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R (R Z5727 u39 39) u48 48) u103 103),Z1111,Z1111⟩,⟨Z1818,(R (R Z7361 u64 64) u128 128),Z1818,Z1818⟩,(R Z2838 u103 103)⟩,⟨⟨(R Z296 u72 72),Z4992,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1221,Z6772,Z1221,Z1221⟩,⟨(R (R (R Z2054 u38 38) u39 39) u48 48),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R (R (R Z2054 u38 38) u39 39) u48 48),(R (R (R Z2054 u38 38) u39 39) u48 48)⟩,(R u124 Z3087 124)⟩,⟨⟨Z543,(R (R Z5250 u39 39) u103 103),Z543,Z543⟩,⟨Z1401,Z6852,Z1401,Z1401⟩,⟨Z2277,Z7634,Z2277,Z2277⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5543 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z7096,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),(R (R Z7775 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4851 u39 39) u72 72) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1142,(R Z5773 u42 42),Z1142,Z1142⟩,⟨Z1834,(R (R Z7411 u16 16) u80 80),Z1834,Z1834⟩,Z2876⟩,⟨⟨Z360,(R (R Z5035 u39 39) u103 103),Z360,Z360⟩,⟨(R u93 Z1293 93),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2166,Z7517,Z2166,Z2166⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z564,(R (R Z5280 u38 38) u48 48),Z564,Z564⟩,⟨(R u20 Z1421 20),Z6872,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2409 109),Z7660,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩,⟨⟨Z936,(R (R Z5590 u39 39) u103 103),Z936,Z936⟩,⟨(R Z1627 u16 16),(R (R Z7173 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2649 u60 60),(R (R Z7816 u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(R (R Z4439 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1179,(R (R Z5827 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1857,(R (R Z7435 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2933 113)⟩,⟨⟨Z459,(R (R (R Z5140 u14 14) u39 39) u103 103),Z459,Z459⟩,⟨Z1343,Z6811,Z1343,Z1343⟩,⟨Z2217,(R (R Z7560 u64 64) u128 128),Z2217,Z2217⟩,Z3339⟩,⟨⟨Z593,(R Z5426 u48 48),Z593,Z593⟩,⟨(R Z1460 u84 84),Z6971,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2509 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3729⟩,⟨⟨(R u20 Z994 20),(R (R Z5628 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7295 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u62 Z2736 62),(R (R (R Z4631 u39 39) u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4780 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R (R Z5688 u42 42) u48 48),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),Z7334,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2805⟩,⟨⟨(R u65 Z233 65),(R (R Z4958 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1209,(R (R Z6749 u16 16) u80 80),Z1209,Z1209⟩,⟨Z1962,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z1962,Z1962⟩,(R u124 Z3029 124)⟩,⟨⟨Z510,Z5221,Z510,Z510⟩,⟨Z1382,(R (R Z6838 u64 64) u128 128),Z1382,Z1382⟩,⟨Z2251,(R (R Z7611 u64 64) u128 128),Z2251,Z2251⟩,Z3527⟩,⟨⟨Z724,(R Z5502 u48 48),Z724,Z724⟩,⟨(R u93 Z1528 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,(R Z5734 u42 42),Z1119,Z1119⟩,⟨Z1822,Z7383,Z1822,Z1822⟩,Z2843⟩,⟨⟨Z308,(R (R Z5004 u39 39) u103 103),Z308,Z308⟩,⟨Z1242,(R (R Z6778 u64 64) u128 128),Z1242,Z1242⟩,⟨Z2073,Z7494,Z2073,Z2073⟩,(R u124 Z3094 124)⟩,⟨⟨Z547,(R Z5259 u38 38),Z547,Z547⟩,⟨Z1407,Z6857,Z1407,Z1407⟩,⟨Z2281,Z7639,Z2281,Z2281⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5559 u39 39) u42 42) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z7112,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),Z7785,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R (R Z4159 u14 14) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4859 u38 38) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103),Z1146,Z1146⟩,⟨Z1838,(R (R Z7417 u16 16) u80 80),Z1838,Z1838⟩,Z2885⟩,⟨⟨Z369,(R Z5047 u48 48),Z369,Z369⟩,⟨Z1309,Z6797,Z1309,Z1309⟩,⟨Z2182,Z7533,Z2182,Z2182⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z569,(R (R (R Z5287 u39 39) u48 48) u103 103),Z569,Z569⟩,⟨(R u20 Z1430 20),(R (R Z6882 u64 64) u128 128),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2421 109),Z7668,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3639⟩,⟨⟨Z962,(R Z5603 u48 48),Z962,Z962⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7191 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u124 Z2665 124),Z7823,(R u124 Z2665 124),(R u124 Z2665 124)⟩,(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4894 u48 48) u72 72),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1184,(R (R Z5843 u42 42) u48 48),Z1184,Z1184⟩,⟨Z1862,(R (R Z7440 u16 16) u80 80),Z1862,Z1862⟩,(R u62 Z2953 62)⟩,⟨⟨Z491,(R (R Z5152 u14 14) u48 48),Z491,Z491⟩,⟨Z1349,Z6816,Z1349,Z1349⟩,⟨Z2222,Z7569,Z2222,Z2222⟩,Z3395⟩,⟨⟨Z605,(R (R Z5435 u39 39) u103 103),Z605,Z605⟩,⟨(R u29 Z1477 29),Z7009,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),Z7712,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3771⟩,⟨⟨(R u20 Z998 20),(R (R Z5655 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z7299 u16 16) u80 80),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2764,(R Z4674 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4803 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R Z5708 u38 38),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z7345,Z1800,Z1800⟩,Z2818⟩,⟨⟨Z282,Z4969,Z282,Z282⟩,⟨(R u20 Z1213 20),(R (R Z6763 u64 64) u128 128),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z1971 u110 110),(R (R Z7472 u16 16) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u124 Z3033 124)⟩,⟨⟨Z519,(R Z5230 u48 48),Z519,Z519⟩,⟨Z1386,Z6842,Z1386,Z1386⟩,⟨Z2269,Z7618,Z2269,Z2269⟩,Z3536⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5521,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1534 93),Z7082,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),Z7757,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4826 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,(R (R Z5754 u38 38) u42 42),Z1132,Z1132⟩,⟨Z1826,(R (R Z7399 u16 16) u80 80),Z1826,Z1826⟩,Z2850⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5013 u39 39) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z6782 u16 16) u80 80),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z555,(R Z5268 u38 38),Z555,Z555⟩,⟨Z1411,(R (R Z6862 u64 64) u128 128),Z1411,Z1411⟩,⟨Z2286,Z7645,Z2286,Z2286⟩,Z3596⟩,⟨⟨Z908,(R (R Z5565 u39 39) u103 103),Z908,Z908⟩,⟨(R u93 Z1590 93),(R (R Z7136 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),Z7797,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4868 u38 38) u39 39) u72 72) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5802 u38 38) u48 48),Z1167,Z1167⟩,⟨Z1848,(R (R Z7423 u16 16) u80 80),Z1848,Z1848⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5094 u14 14) u39 39) u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,Z6803,Z1321,Z1321⟩,⟨(R Z2187 u110 110),Z7547,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3317⟩,⟨⟨Z579,(R Z5294 u42 42),Z579,Z579⟩,⟨(R u124 Z1443 124),(R (R Z6935 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7673,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3656⟩,⟨⟨(R Z984 u84 84),(R Z5612 u48 48),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1654 u128 128),Z7227,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2677 u84 84),Z7833,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z4587⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4909 u14 14),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1197,Z6723,Z1197,Z1197⟩,⟨Z1867,(R (R Z7446 u16 16) u80 80),Z1867,Z1867⟩,(R u124 Z2976 124)⟩,⟨⟨Z498,(R (R (R (R Z5167 u14 14) u39 39) u48 48) u103 103),Z498,Z498⟩,⟨Z1354,Z6820,Z1354,Z1354⟩,⟨Z2230,Z7576,Z2230,Z2230⟩,Z3460⟩,⟨⟨(R Z612 u80 80),(R Z5459 u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z7022,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),Z7719,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3814⟩,⟨⟨(R u20 Z1002 20),Z5666,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1749,(R (R Z7305 u16 16) u80 80),Z1749,Z1749⟩,Z2776,(R (R (R Z4743 u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4761 u14 14) u42 42) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1007 20),(R (R Z5675 u38 38) u48 48),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1759,Z7313,Z1759,Z1759⟩,(R Z2785 u126 126)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4927,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z1202 20),Z6734,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1906 109),(R (R Z7454 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2999⟩,⟨⟨Z503,(R (R Z5183 u14 14) u48 48),Z503,Z503⟩,⟨Z1359,(R (R Z6828 u64 64) u128 128),Z1359,Z1359⟩,⟨Z2236,Z7582,Z2236,Z2236⟩,Z3488⟩,⟨⟨(R Z617 u80 80),(R (R Z5474 u38 38) u42 42),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z7734,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4809 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,(R Z5721 u38 38),Z1102,Z1102⟩,⟨(R Z1814 u103 103),Z7353,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2834 u103 103)⟩,⟨⟨Z293,(R Z4986 u48 48),Z293,Z293⟩,⟨(R u20 Z1218 20),Z6769,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2030,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z2030,Z2030⟩,(R u124 Z3080 124)⟩,⟨⟨Z539,Z5246,Z539,Z539⟩,⟨Z1394,Z6848,Z1394,Z1394⟩,⟨(R u124 Z2274 124),(R (R Z7631 u64 64) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3564⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5537 u48 48),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1557 29),Z7089,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z7769,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4845 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R (R Z5764 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1831,(R (R Z7405 u16 16) u80 80),Z1831,Z1831⟩,Z2870⟩,⟨⟨Z356,(R (R Z5030 u39 39) u103 103),Z356,Z356⟩,⟨(R u93 Z1286 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z7513,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z561,(R (R (R Z5277 u38 38) u39 39) u103 103),Z561,Z561⟩,⟨Z1416,(R (R Z6868 u64 64) u128 128),Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z7654,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3617⟩,⟨⟨(R Z932 u84 84),Z5587,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1595 93),Z7158,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2626,(R (R Z7807 u64 64) u128 128),Z2626,Z2626⟩,(R Z4236 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1173,(R (R (R Z5822 u39 39) u42 42) u103 103),Z1173,Z1173⟩,⟨Z1854,(R (R Z7428 u16 16) u80 80),Z1854,Z1854⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z446 65),(R Z5123 u14 14),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z6808,Z1335,Z1335⟩,⟨Z2199,Z7554,Z2199,Z2199⟩,Z3333⟩,⟨⟨(R Z587 u16 16),(R Z5306 u48 48),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1452 124),Z6953,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2506 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩,⟨⟨(R u20 Z991 20),(R (R (R Z5625 u39 39) u42 42) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7266,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2720 113),(R (R (R Z4623 u39 39) u42 42) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1014 20),(R (R (R Z5682 u39 39) u48 48) u103 103),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1763,Z7321,Z1763,Z1763⟩,Z2792⟩,⟨⟨(R u65 Z226 65),Z4954,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1206 20),Z6740,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1954,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z1954,Z1954⟩,(R Z3023 u60 60)⟩,⟨⟨Z507,(R (R Z5214 u39 39) u103 103),Z507,Z507⟩,⟨Z1370,Z6832,Z1370,Z1370⟩,⟨Z2240,Z7599,Z2240,Z2240⟩,Z3500⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R (R Z5484 u39 39) u103 103),(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2550 113),Z7741,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4815 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5728 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1819,Z7362,Z1819,Z1819⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z297 u72 72),(R (R Z4994 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1229,Z6773,Z1229,Z1229⟩,⟨Z2067,Z7489,Z2067,Z2067⟩,(R u124 Z3088 124)⟩,⟨⟨Z544,(R Z5253 u48 48),Z544,Z544⟩,⟨Z1402,Z6854,Z1402,Z1402⟩,⟨(R u124 Z2278 124),Z7635,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5546 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z7101,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),Z7776,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4102 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4854 u48 48) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1143,Z5775,Z1143,Z1143⟩,⟨Z1835,(R (R Z7412 u16 16) u80 80),Z1835,Z1835⟩,Z2878⟩,⟨⟨Z363,(R (R Z5037 u42 42) u48 48),Z363,Z363⟩,⟨(R u93 Z1299 93),Z6793,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,(R (R Z7521 u64 64) u128 128),Z2170,Z2170⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z565,(R Z5284 u38 38),Z565,Z565⟩,⟨(R u20 Z1424 20),(R (R Z6873 u64 64) u128 128),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2411 109),Z7661,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3632⟩,⟨⟨(R u20 Z941 20),(R Z5593 u48 48),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1628 u64 64),Z7180,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u124 Z2659 124),Z7818,(R u124 Z2659 124),(R u124 Z2659 124)⟩,(R (R Z4483 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4884 u42 42) u48 48) u72 72),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1180,(R (R (R Z5828 u39 39) u48 48) u103 103),Z1180,Z1180⟩,⟨Z1858,(R (R Z7436 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2934 113)⟩,⟨⟨Z486,(R (R Z5143 u14 14) u48 48),Z486,Z486⟩,⟨Z1345,Z6812,Z1345,Z1345⟩,⟨Z2218,(R (R Z7563 u64 64) u128 128),Z2218,Z2218⟩,Z3359⟩,⟨⟨Z594,Z5427,Z594,Z594⟩,⟨(R u29 Z1468 29),Z6984,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2510 113),Z7706,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩,⟨⟨(R u20 Z995 20),(R (R Z5631 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7296 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u62 Z2749 62),(R (R (R Z4632 u39 39) u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4783 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R Z5689 u42 42),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z7336,Z1789,Z1789⟩,(R Z2808 u39 39)⟩,⟨⟨(R Z244 u77 77),(R Z4961 u48 48),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1210,Z6755,Z1210,Z1210⟩,⟨Z1963,(R (R Z7468 u16 16) u80 80),Z1963,Z1963⟩,(R u124 Z3030 124)⟩,⟨⟨Z511,Z5223,Z511,Z511⟩,⟨Z1383,Z6839,Z1383,Z1383⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z7612,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,Z3528⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5505,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),Z7748,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4819 u42 42) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5739,Z1122,Z1122⟩,⟨Z1823,Z7386,Z1823,Z1823⟩,Z2844⟩,⟨⟨Z340,(R Z5007 u48 48),Z340,Z340⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z6779 u16 16) u80 80),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7495,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u124 Z3098 124)⟩,⟨⟨Z548,(R (R Z5260 u39 39) u103 103),Z548,Z548⟩,⟨Z1408,Z6858,Z1408,Z1408⟩,⟨(R u124 Z2282 124),Z7641,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3591⟩,⟨⟨Z883,(R (R Z5560 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1581 93),Z7114,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4163 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,(R (R (R Z5792 u38 38) u39 39) u103 103),Z1147,Z1147⟩,⟨Z1841,(R (R Z7418 u16 16) u80 80),Z1841,Z1841⟩,(R Z2887 u128 128)⟩,⟨⟨Z372,(R Z5050 u48 48),Z372,Z372⟩,⟨Z1311,Z6799,Z1311,Z1311⟩,⟨(R Z2183 u110 110),Z7537,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z573,(R (R Z5288 u39 39) u103 103),Z573,Z573⟩,⟨(R Z1436 u60 60),(R (R Z6886 u16 16) u80 80),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2424 109),Z7669,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3641⟩,⟨⟨Z979,Z5604,Z979,Z979⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7194 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2666,(R (R Z7826 u64 64) u128 128),Z2666,Z2666⟩,(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨Z163,(R (R Z4897 u48 48) u72 72),Z163,Z163⟩,⟨Z1194,(R (R Z6716 u16 16) u80 80),Z1194,Z1194⟩,⟨Z1863,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z1863,Z1863⟩,(R u62 Z2964 62)⟩,⟨⟨Z492,(R Z5153 u14 14),Z492,Z492⟩,⟨Z1350,(R (R Z6817 u64 64) u128 128),Z1350,Z1350⟩,⟨Z2223,Z7571,Z2223,Z2223⟩,Z3397⟩,⟨⟨Z606,(R Z5449 u48 48),Z606,Z606⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7010,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2515 113),Z7716,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3793⟩,⟨⟨(R u20 Z999 20),(R Z5658 u48 48),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1735 u38 38),(R (R Z7300 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2770,(R Z4736 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4804 u38 38) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1801,Z7346,Z1801,Z1801⟩,Z2820⟩,⟨⟨Z283,(R (R Z4971 u39 39) u103 103),Z283,Z283⟩,⟨(R u20 Z1214 20),(R (R Z6764 u16 16) u80 80),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1972 u110 110),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u124 Z3034 124)⟩,⟨⟨Z522,Z5234,Z522,Z522⟩,⟨Z1389,Z6843,Z1389,Z1389⟩,⟨Z2270,Z7620,Z2270,Z2270⟩,Z3538⟩,⟨⟨Z768,(R (R Z5524 u39 39) u103 103),Z768,Z768⟩,⟨Z1553,Z7083,Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R Z5760 u38 38),Z1133,Z1133⟩,⟨Z1827,(R (R Z7400 u16 16) u80 80),Z1827,Z1827⟩,Z2852⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5016 u48 48),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z6783 u16 16) u80 80),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),Z7501,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3102 124)⟩,⟨⟨Z556,(R (R Z5269 u39 39) u103 103),Z556,Z556⟩,⟨Z1412,Z6863,Z1412,Z1412⟩,⟨(R u124 Z2287 124),Z7646,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3613⟩,⟨⟨Z926,(R (R Z5567 u42 42) u48 48),Z926,Z926⟩,⟨(R u93 Z1591 93),Z7145,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),Z7798,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4869 u38 38) u42 42) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1169,(R (R Z5810 u38 38) u48 48),Z1169,Z1169⟩,⟨Z1849,(R (R Z7424 u16 16) u80 80),Z1849,Z1849⟩,(R Z2891 u128 128)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5107 u14 14) u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z6804,Z1322,Z1322⟩,⟨(R Z2188 u110 110),Z7550,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3318⟩,⟨⟨Z580,(R Z5297 u42 42),Z580,Z580⟩,⟨Z1445,(R (R Z6938 u16 16) u80 80),Z1445,Z1445⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R Z7681 u64 64) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,Z3689⟩,⟨⟨(R Z985 u84 84),Z5613,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7240,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2682 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R (R Z4591 u38 38) u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4911 u14 14),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1198,Z6724,Z1198,Z1198⟩,⟨Z1868,(R (R Z7447 u16 16) u80 80),Z1868,Z1868⟩,(R u124 Z2986 124)⟩,⟨⟨Z499,(R (R (R Z5168 u14 14) u39 39) u103 103),Z499,Z499⟩,⟨Z1355,Z6821,Z1355,Z1355⟩,⟨Z2231,(R (R Z7577 u64 64) u128 128),Z2231,Z2231⟩,Z3462⟩,⟨⟨(R Z613 u80 80),Z5460,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3816⟩,⟨⟨(R u20 Z1003 20),Z5671,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1750,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z1750,Z1750⟩,Z2779,(R Z4747 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4769 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1008 20),(R Z5679 u38 38),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1760,Z7314,Z1760,Z1760⟩,(R Z2786 u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4929 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,Z6735,Z1203,Z1203⟩,⟨(R Z1920 u103 103),(R (R Z7455 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3012⟩,⟨⟨Z504,Z5208,Z504,Z504⟩,⟨Z1360,Z6829,Z1360,Z1360⟩,⟨Z2237,Z7583,Z2237,Z2237⟩,Z3495⟩,⟨⟨Z714,(R (R Z5476 u38 38) u48 48),Z714,Z714⟩,⟨(R u29 Z1502 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),Z7735,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4812 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R (R (R Z5725 u39 39) u42 42) u103 103),Z1107,Z1107⟩,⟨Z1815,Z7354,Z1815,Z1815⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z294 u72 72),Z4987,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1219 20),Z6770,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2049,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z2049,Z2049⟩,(R u124 Z3082 124)⟩,⟨⟨Z541,Z5247,Z541,Z541⟩,⟨Z1395,Z6849,Z1395,Z1395⟩,⟨Z2275,(R (R Z7632 u64 64) u128 128),Z2275,Z2275⟩,Z3566⟩,⟨⟨(R Z776 u77 77),Z5538,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1564 29),(R (R Z7094 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z7770,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4849 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,(R (R Z5767 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1832,(R (R Z7406 u16 16) u80 80),Z1832,Z1832⟩,Z2872⟩,⟨⟨Z357,(R (R (R Z5031 u39 39) u48 48) u103 103),Z357,Z357⟩,⟨(R u93 Z1287 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z7515,Z2133,Z2133⟩,Z3211⟩,⟨⟨Z562,(R (R Z5278 u38 38) u42 42),Z562,Z562⟩,⟨(R u20 Z1418 20),Z6869,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2322 109),Z7658,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3618⟩,⟨⟨(R Z933 u84 84),Z5588,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1604,(R (R Z7162 u64 64) u128 128),Z1604,Z1604⟩,⟨Z2628,(R (R Z7811 u64 64) u128 128),Z2628,Z2628⟩,(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z4878 u39 39) u48 48) u72 72) u103 103),Z139,Z139⟩,⟨Z1175,(R (R (R Z5823 u39 39) u48 48) u103 103),Z1175,Z1175⟩,⟨Z1855,(R (R Z7429 u16 16) u80 80),Z1855,Z1855⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5130 u14 14) u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z6809,Z1336,Z1336⟩,⟨Z2209,Z7555,Z2209,Z2209⟩,Z3335⟩,⟨⟨(R Z590 u16 16),Z5419,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1455 124),(R (R Z6958 u64 64) u128 128),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2507 113),Z7698,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3724⟩,⟨⟨(R u20 Z992 20),(R (R Z5626 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2731 u125 125),(R (R Z4625 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4777 u42 42) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5683 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1765,Z7326,Z1765,Z1765⟩,Z2796⟩,⟨⟨(R u65 Z227 65),Z4955,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1207 20),Z6742,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1956,(R (R Z7461 u16 16) u80 80),Z1956,Z1956⟩,(R u124 Z3026 124)⟩,⟨⟨Z508,(R Z5217 u48 48),Z508,Z508⟩,⟨Z1380,Z6833,Z1380,Z1380⟩,⟨Z2241,(R (R Z7604 u64 64) u128 128),Z2241,Z2241⟩,Z3508⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R Z5494 u48 48),(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7075 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2551 113),Z7742,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4816 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,(R (R Z5731 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1820,Z7364,Z1820,Z1820⟩,Z2840⟩,⟨⟨(R Z299 u72 72),(R Z4997 u48 48),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1231,Z6774,Z1231,Z1231⟩,⟨Z2068,Z7490,Z2068,Z2068⟩,(R u124 Z3092 124)⟩,⟨⟨Z545,Z5254,Z545,Z545⟩,⟨Z1404,(R (R Z6855 u64 64) u128 128),Z1404,Z1404⟩,⟨Z2279,Z7636,Z2279,Z2279⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5551 u38 38) u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z7106 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),Z7778,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4104 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4855 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1144,Z5778,Z1144,Z1144⟩,⟨Z1836,(R (R Z7414 u16 16) u80 80),Z1836,Z1836⟩,Z2879⟩,⟨⟨Z365,(R Z5038 u42 42),Z365,Z365⟩,⟨Z1304,Z6794,Z1304,Z1304⟩,⟨Z2171,(R (R Z7530 u64 64) u128 128),Z2171,Z2171⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z567,(R (R (R Z5285 u39 39) u42 42) u103 103),Z567,Z567⟩,⟨Z1425,(R (R Z6877 u64 64) u128 128),Z1425,Z1425⟩,⟨(R u109 Z2412 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨(R u20 Z943 20),Z5597,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2660,Z7819,Z2660,Z2660⟩,(R Z4496 u48 48)⟩⟩,⟨⟨⟨Z159,(R (R Z4885 u42 42) u72 72),Z159,Z159⟩,⟨Z1181,(R (R (R Z5831 u39 39) u48 48) u103 103),Z1181,Z1181⟩,⟨Z1859,(R (R Z7437 u16 16) u80 80),Z1859,Z1859⟩,(R Z2942 u125 125)⟩,⟨⟨Z488,(R (R (R Z5149 u14 14) u39 39) u103 103),Z488,Z488⟩,⟨Z1347,Z6813,Z1347,Z1347⟩,⟨Z2219,(R (R Z7565 u64 64) u128 128),Z2219,Z2219⟩,Z3392⟩,⟨⟨Z599,Z5430,Z599,Z599⟩,⟨(R u29 Z1473 29),Z6986,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),Z7708,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩,⟨⟨(R u20 Z996 20),(R Z5634 u42 42),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7297 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2757 u38 38),(R (R Z4635 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4799 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z5698 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1791 u39 39),Z7341,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2815⟩,⟨⟨Z247,Z4962,Z247,Z247⟩,⟨Z1211,Z6756,Z1211,Z1211⟩,⟨Z1966,(R (R Z7469 u16 16) u80 80),Z1966,Z1966⟩,(R u124 Z3031 124)⟩,⟨⟨Z512,(R Z5226 u38 38),Z512,Z512⟩,⟨Z1384,Z6840,Z1384,Z1384⟩,⟨(R (R Z2267 u48 48) u60 60),Z7613,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3530⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5513 u39 39) u103 103),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1531 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z7750,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4821 u48 48) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R Z5743 u48 48),Z1124,Z1124⟩,⟨Z1824,(R (R Z7391 u64 64) u128 128),Z1824,Z1824⟩,Z2846⟩,⟨⟨Z343,Z5008,Z343,Z343⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z6780 u16 16) u80 80),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z7496,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z550,(R Z5263 u48 48),Z550,Z550⟩,⟨Z1409,Z6859,Z1409,Z1409⟩,⟨(R u124 Z2284 124),(R (R Z7642 u64 64) u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3593⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5561 u39 39) u48 48) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1582 93),Z7122,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4863 u48 48) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R (R Z5797 u38 38) u42 42) u48 48),Z1148,Z1148⟩,⟨Z1845,(R (R Z7419 u16 16) u80 80),Z1845,Z1845⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5065 u14 14) u39 39) u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1315,Z6800,Z1315,Z1315⟩,⟨(R Z2184 u110 110),(R (R Z7538 u64 64) u128 128),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z574,(R (R Z5291 u39 39) u103 103),Z574,Z574⟩,⟨Z1440,(R (R Z6932 u16 16) u80 80),Z1440,Z1440⟩,⟨Z2466,Z7671,Z2466,Z2466⟩,Z3642⟩,⟨⟨Z980,(R Z5608 u38 38),Z980,Z980⟩,⟨Z1637,(R (R Z7195 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u124 Z2668 124),(R (R Z7829 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4571 u48 48)⟩⟩,⟨⟨⟨Z176,(R Z4904 u14 14),Z176,Z176⟩,⟨Z1195,Z6718,Z1195,Z1195⟩,⟨Z1865,(R (R Z7444 u16 16) u80 80),Z1865,Z1865⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨Z496,(R (R (R (R Z5157 u14 14) u38 38) u39 39) u103 103),Z496,Z496⟩,⟨Z1351,Z6818,Z1351,Z1351⟩,⟨Z2224,Z7572,Z2224,Z2224⟩,Z3434⟩,⟨⟨Z607,(R Z5455 u38 38),Z607,Z607⟩,⟨(R u93 Z1484 93),Z7014,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩,⟨⟨(R u20 Z1000 20),Z5659,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1736 u42 42),(R (R Z7301 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2772,(R Z4739 u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4805 u39 39) u72 72) u103 103),Z35,Z35⟩,⟨Z1091,(R Z5712 u48 48),Z1091,Z1091⟩,⟨Z1811,Z7347,Z1811,Z1811⟩,Z2822⟩,⟨⟨Z290,(R Z4974 u48 48),Z290,Z290⟩,⟨Z1215,Z6765,Z1215,Z1215⟩,⟨(R Z1974 u110 110),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u124 Z3035 124)⟩,⟨⟨Z525,Z5235,Z525,Z525⟩,⟨Z1390,Z6844,Z1390,Z1390⟩,⟨(R u124 Z2271 124),Z7621,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3539⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5527 u48 48),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z7084,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,(R (R Z7762 u64 64) u128 128),Z2574,Z2574⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4838 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,(R (R (R Z5761 u39 39) u42 42) u103 103),Z1134,Z1134⟩,⟨Z1828,(R (R Z7402 u16 16) u80 80),Z1828,Z1828⟩,Z2853⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5017,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z7505,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z557,(R Z5270 u42 42),Z557,Z557⟩,⟨Z1413,Z6864,Z1413,Z1413⟩,⟨(R u124 Z2288 124),(R (R Z7651 u64 64) u128 128),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3614⟩,⟨⟨Z927,(R Z5572 u48 48),Z927,Z927⟩,⟨(R u93 Z1592 93),Z7146,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),Z7799,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4227 u42 42)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4871 u38 38) u48 48) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1170,(R (R (R Z5817 u39 39) u42 42) u103 103),Z1170,Z1170⟩,⟨Z1850,(R (R Z7425 u16 16) u80 80),Z1850,Z1850⟩,(R Z2892 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z5110 u14 14) u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z6805 u64 64) u128 128),Z1327,Z1327⟩,⟨Z2189,(R (R Z7551 u64 64) u128 128),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z581,(R Z5298 u48 48),Z581,Z581⟩,⟨(R u124 Z1446 124),(R (R Z6941 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R Z7687 u64 64) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z3691⟩,⟨⟨(R Z986 u84 84),Z5616,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7247 u64 64) u128 128),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2708 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R (R Z4592 u38 38) u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4913 u14 14) u39 39) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1199,Z6725,Z1199,Z1199⟩,⟨Z1869,(R (R Z7448 u16 16) u80 80),Z1869,Z1869⟩,(R u124 Z2987 124)⟩,⟨⟨Z500,(R (R (R Z5171 u14 14) u39 39) u103 103),Z500,Z500⟩,⟨Z1356,Z6822,Z1356,Z1356⟩,⟨Z2232,Z7578,Z2232,Z2232⟩,Z3463⟩,⟨⟨(R Z614 u80 80),(R (R Z5465 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z7057,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3818⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z5672 u38 38) u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1751,Z7307,Z1751,Z1751⟩,(R Z2781 u126 126),(R (R Z4755 u14 14) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4772 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1009 20),(R (R (R Z5680 u39 39) u42 42) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1761,Z7318,Z1761,Z1761⟩,Z2787⟩,⟨⟨(R u1 Z206 1),(R Z4932 u48 48),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1204,Z6736,Z1204,Z1204⟩,⟨Z1951,(R (R Z7456 u16 16) u80 80),Z1951,Z1951⟩,Z3017⟩,⟨⟨Z505,Z5211,Z505,Z505⟩,⟨Z1368,Z6830,Z1368,Z1368⟩,⟨Z2238,(R (R Z7587 u64 64) u128 128),Z2238,Z2238⟩,Z3496⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5482 u39 39) u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7072 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2532 49),Z7737,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4813 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z5726 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z1817 u103 103),Z7356,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z295 u72 72),Z4991,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u20 Z1220 20),Z6771,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R (R (R Z2051 u38 38) u39 39) u48 48),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R (R (R Z2051 u38 38) u39 39) u48 48),(R (R (R Z2051 u38 38) u39 39) u48 48)⟩,(R u124 Z3086 124)⟩,⟨⟨Z542,(R Z5249 u38 38),Z542,Z542⟩,⟨Z1396,Z6850,Z1396,Z1396⟩,⟨(R u124 Z2276 124),Z7633,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5542 u38 38),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z7095,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),Z7774,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4850 u38 38) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R Z5770 u42 42),Z1140,Z1140⟩,⟨Z1833,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z1833,Z1833⟩,Z2873⟩,⟨⟨Z359,(R (R Z5032 u39 39) u103 103),Z359,Z359⟩,⟨(R u93 Z1292 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,Z7516,Z2164,Z2164⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z563,(R Z5279 u38 38),Z563,Z563⟩,⟨Z1419,Z6871,Z1419,Z1419⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R Z7659 u64 64) u128 128),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z934,(R Z5589 u38 38),Z934,Z934⟩,⟨Z1606,(R (R Z7169 u64 64) u128 128),Z1606,Z1606⟩,⟨(R u20 Z2647 20),(R (R Z7814 u64 64) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩,(R (R Z4391 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4879 u39 39) u72 72) u103 103),Z141,Z141⟩,⟨Z1177,(R (R Z5824 u39 39) u103 103),Z1177,Z1177⟩,⟨Z1856,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),Z1856,Z1856⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z455 u77 77),(R (R Z5133 u14 14) u48 48),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1341,Z6810,Z1341,Z1341⟩,⟨(R (R Z2211 u41 41) u47 47),(R (R Z7556 u64 64) u128 128),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,Z3337⟩,⟨⟨(R Z591 u16 16),Z5420,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1458 124),Z6965,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2508 113),Z7699,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3726⟩,⟨⟨(R u20 Z993 20),(R (R (R Z5627 u39 39) u48 48) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7293 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2734,(R (R Z4627 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4779 u48 48) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1774,(R (R Z7331 u64 64) u128 128),Z1774,Z1774⟩,Z2802⟩,⟨⟨(R u65 Z232 65),Z4956,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1208 20),(R (R Z6747 u64 64) u128 128),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1957,(R (R Z7462 u16 16) u80 80),Z1957,Z1957⟩,(R u124 Z3028 124)⟩,⟨⟨Z509,Z5218,Z509,Z509⟩,⟨Z1381,Z6834,Z1381,Z1381⟩,⟨Z2242,Z7606,Z2242,Z2242⟩,Z3512⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R Z5499 u48 48),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u93 Z1527 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z7746,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4817 u38 38) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,(R (R Z5733 u42 42) u48 48),Z1117,Z1117⟩,⟨Z1821,Z7371,Z1821,Z1821⟩,Z2841⟩,⟨⟨Z300,Z4998,Z300,Z300⟩,⟨Z1236,Z6777,Z1236,Z1236⟩,⟨Z2070,Z7492,Z2070,Z2070⟩,(R u124 Z3093 124)⟩,⟨⟨Z546,Z5257,Z546,Z546⟩,⟨Z1406,Z6856,Z1406,Z1406⟩,⟨(R u124 Z2280 124),Z7637,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5554 u38 38) u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z7111,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4123 u14 14)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4858 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1145,(R (R (R Z5790 u38 38) u39 39) u103 103),Z1145,Z1145⟩,⟨Z1837,(R (R Z7416 u16 16) u80 80),Z1837,Z1837⟩,Z2882⟩,⟨⟨Z366,(R Z5042 u48 48),Z366,Z366⟩,⟨Z1307,Z6795,Z1307,Z1307⟩,⟨Z2177,Z7532,Z2177,Z2177⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z568,(R (R Z5286 u39 39) u103 103),Z568,Z568⟩,⟨(R u20 Z1427 20),(R (R Z6880 u64 64) u128 128),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2420 109),Z7667,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3637⟩,⟨⟨(R u20 Z945 20),(R (R Z5600 u39 39) u103 103),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7190 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u124 Z2662 124),(R (R Z7822 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R (R Z4523 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4888 u42 42) u72 72),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1183,(R (R Z5838 u42 42) u48 48),Z1183,Z1183⟩,⟨Z1860,(R (R Z7438 u16 16) u80 80),Z1860,Z1860⟩,Z2946⟩,⟨⟨Z489,(R (R Z5150 u14 14) u42 42),Z489,Z489⟩,⟨Z1348,Z6815,Z1348,Z1348⟩,⟨Z2220,Z7567,Z2220,Z2220⟩,Z3394⟩,⟨⟨Z600,(R Z5434 u38 38),Z600,Z600⟩,⟨(R u29 Z1474 29),(R (R Z7000 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3765⟩,⟨⟨(R u20 Z997 20),Z5642,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1712,(R (R Z7298 u16 16) u80 80),Z1712,Z1712⟩,Z2763,(R (R Z4647 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4802 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z5701 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z7344,Z1799,Z1799⟩,Z2817⟩,⟨⟨Z281,Z4968,Z281,Z281⟩,⟨(R u20 Z1212 20),Z6758,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1969,(R (R Z7470 u16 16) u80 80),Z1969,Z1969⟩,(R u124 Z3032 124)⟩,⟨⟨Z518,(R (R Z5227 u39 39) u103 103),Z518,Z518⟩,⟨Z1385,Z6841,Z1385,Z1385⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R Z7617 u64 64) u128 128),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3531⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5516 u48 48),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4822 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R (R (R Z5753 u38 38) u39 39) u103 103),Z1127,Z1127⟩,⟨Z1825,(R (R Z7398 u16 16) u80 80),Z1825,Z1825⟩,Z2847⟩,⟨⟨(R Z347 u72 72),Z5011,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z6781 u16 16) u80 80),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2081 u72 72) u103 103),Z7498,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z551,Z5267,Z551,Z551⟩,⟨Z1410,Z6861,Z1410,Z1410⟩,⟨(R u124 Z2285 124),Z7643,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3595⟩,⟨⟨(R u20 Z897 20),(R (R Z5562 u39 39) u103 103),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1583 93),(R (R Z7127 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4867 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R (R Z5798 u38 38) u42 42),Z1161,Z1161⟩,⟨Z1847,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z1847,Z1847⟩,Z2889⟩,⟨⟨(R Z377 u16 16),(R (R Z5068 u14 14) u48 48),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1316,Z6801,Z1316,Z1316⟩,⟨(R Z2185 u110 110),Z7546,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3263 u125 125)⟩,⟨⟨Z575,(R (R Z5293 u42 42) u48 48),Z575,Z575⟩,⟨Z1442,(R (R Z6934 u16 16) u80 80),Z1442,Z1442⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z7672 u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3647⟩,⟨⟨(R Z983 u84 84),(R (R Z5609 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 Z2671 124),(R (R Z7831 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z4585⟩⟩,⟨⟨⟨Z182,(R Z4908 u14 14),Z182,Z182⟩,⟨Z1196,Z6720,Z1196,Z1196⟩,⟨Z1866,(R (R Z7445 u16 16) u80 80),Z1866,Z1866⟩,(R u124 Z2975 124)⟩,⟨⟨Z497,(R (R (R Z5166 u14 14) u39 39) u103 103),Z497,Z497⟩,⟨Z1353,Z6819,Z1353,Z1353⟩,⟨Z2229,Z7573,Z2229,Z2229⟩,Z3436⟩,⟨⟨Z611,(R (R Z5456 u39 39) u103 103),Z611,Z611⟩,⟨(R u93 Z1485 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z7718,Z2522,Z2522⟩,Z3795⟩,⟨⟨(R u20 Z1001 20),(R (R Z5664 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7303 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2773,(R Z4740 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4806 u42 42) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z5713,Z1095,Z1095⟩,⟨(R Z1812 u103 103),Z7349,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2828⟩,⟨⟨Z291,Z4980,Z291,Z291⟩,⟨Z1216,Z6766,Z1216,Z1216⟩,⟨(R Z1975 u110 110),(R (R Z7479 u16 16) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3044⟩,⟨⟨Z530,(R (R Z5239 u39 39) u103 103),Z530,Z530⟩,⟨Z1392,Z6846,Z1392,Z1392⟩,⟨Z2272,(R (R Z7622 u64 64) u128 128),Z2272,Z2272⟩,Z3540⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5532,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z7086,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R (R Z7765 u64 64) u128 128),Z2575,Z2575⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,(R (R Z5762 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1829,(R (R Z7403 u16 16) u80 80),Z1829,Z1829⟩,Z2859⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z5021 u38 38) u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z7506,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z559,Z5273,Z559,Z559⟩,⟨Z1414,Z6865,Z1414,Z1414⟩,⟨Z2290,Z7652,Z2290,Z2290⟩,Z3615⟩,⟨⟨(R Z930 u84 84),(R Z5577 u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),Z7150,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4872 u38 38) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103),Z1171,Z1171⟩,⟨Z1851,(R (R Z7426 u16 16) u80 80),Z1851,Z1851⟩,Z2893⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5119 u14 14) u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z6806,Z1328,Z1328⟩,⟨Z2197,Z7552,Z2197,Z2197⟩,Z3320⟩,⟨⟨Z585,Z5302,Z585,Z585⟩,⟨(R u124 Z1449 124),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R Z2487 u80 80) u110 110) u128 128),Z7689,(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128)⟩,Z3694⟩,⟨⟨Z988,(R Z5621 u38 38),Z988,Z988⟩,⟨(R (R Z1657 u80 80) u128 128),Z7257,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2714 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4602 u38 38) u48 48)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4916 u14 14) u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1200,(R (R Z6730 u64 64) u128 128),Z1200,Z1200⟩,⟨Z1870,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z1870,Z1870⟩,(R u124 Z2988 124)⟩,⟨⟨Z501,(R (R (R Z5173 u14 14) u42 42) u48 48),Z501,Z501⟩,⟨Z1357,Z6823,Z1357,Z1357⟩,⟨Z2233,Z7579,Z2233,Z2233⟩,Z3464⟩,⟨⟨Z615,(R Z5468 u48 48),Z615,Z615⟩,⟨(R u93 Z1493 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3823⟩,⟨⟨(R u20 Z1005 20),(R (R Z5673 u38 38) u42 42),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1755,Z7309,Z1755,Z1755⟩,(R Z2782 u126 126),(R (R Z4756 u14 14) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23003 ok23003)
