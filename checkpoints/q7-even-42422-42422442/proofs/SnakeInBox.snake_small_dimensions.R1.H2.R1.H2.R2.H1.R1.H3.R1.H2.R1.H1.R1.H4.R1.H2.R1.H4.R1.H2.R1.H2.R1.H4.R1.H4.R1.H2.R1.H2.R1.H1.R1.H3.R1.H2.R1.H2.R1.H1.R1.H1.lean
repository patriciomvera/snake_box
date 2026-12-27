import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29011 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506491) (lf 90119) (lf 90119)) (node (lf 7046897703) (lf 8855355975473992138780) (lf 7046897703) (lf 7046897703)) (node (lf 1613893) (lf 747682760227078164) (lf 1613893) (lf 1613893)) (node (lf 7584161865) (lf 91269397528596) (lf 7584161865) (lf 7584161865))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 7896125292435443646508) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551710789) (lf 1062940781927301158) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946225) (lf 114360215797796) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 112161729380396) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 8855355995265201438784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 16846028880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 8781713125362212110384) (lf 17114783987) (lf 17114783987))) (node (node (lf 253979) (lf 139652204838996) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 891797947497889800) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 8707691939896383438856) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 16509829238) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 95668115193886) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276696404100) (lf 747682760361295894) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941613) (lf 90170020102166) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 3244417) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703087) (lf 9371765740242601426990) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 11812429872) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 70926083956785) (lf 8707655927592038826022) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 47832447049751) (lf 131953073193006) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 112163608428616) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 1062977065811017832) (lf 778315) (lf 778315)) (node (lf 16510779624) (lf 134152767569976) (lf 16510779624) (lf 16510779624))) (node (node (lf 1302559) (lf 95667712540696) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 698139315498287116) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 9127854088) (lf 1892581) (lf 1892581)) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3473755) (lf 4764803079) (lf 4764803079)) (node (lf 97318390292645) (lf 7822338308443889827870) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 747687708499165220) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091565) (lf 1062931984022339606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 86871887822876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 16845832248) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 8560226090190170095654) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 9298239989218691383372) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 78074452492296) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658288700) (lf 13154385988) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092317) (lf 6346391615862070296604) (lf 6510092317) (lf 6510092317)) (node (lf 8523358271) (lf 1044920335097200652) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 747674512547692556) (lf 15906709733) (lf 15906709733)) (lf 3244321))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 90170356400164) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735787) (lf 792723702961012772) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9371846809433940754486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1130533261996294212) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662517) (lf 8707746005082144538672) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825410069) (lf 139651399532616) (lf 3825410069) (lf 3825410069)) (node (lf 864792845495992472) (lf 9372081028500401651824) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 7231871349203642138632) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678910) (lf 8781695128555888640080) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10847144912193109417990) (lf 9371720694350722990108) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325151) (lf 882790748645785614) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 7305649321597894688782) (lf 7986864231) (lf 7986864231)) (lf 3506479)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 7046832165) (lf 138548935098396) (lf 7046832165) (lf 7046832165)) (node (lf 11953940565911115726917) (lf 882790749048438804) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15638257865) (lf 101165002326036) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 116559775957036) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1098969578946330662) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084202577) (lf 134151425392676) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136348821) (lf 131952938975276) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 15570526312) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114783959) (lf 7305793459875714990136) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269907) (lf 138554572243056) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 10402988040) (lf 2056347) (lf 2056347)) (node (lf 12987084341976450695248) (lf 8707745983091911983112) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 1071986462277091436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 9371729702649489375262) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 47833655336967) (lf 828747553654112278) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129722466349) (lf 747680010105831446) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095354028164) (lf 95667712540696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446957) (lf 9371846805035894243374) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898083468) (lf 1130533260654116912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 7674674288259443916838) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615582834835) (lf 105565196386356) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 131954818023496) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1130537662458789992) (lf 1810635) (lf 1810635)) (node (lf 16510681272) (lf 8781695115361749106744) (lf 16510681272) (lf 16510681272))) (node (node (lf 999886538786652302) (lf 8855256894083166552088) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980123837) (lf 747682759690207244) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887)) (lf 3211535))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 9371864810638310735902) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 1130500274499485732) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 7231871364596804927524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95668115988614) (lf 100066027552796) (lf 95668115988614) (lf 95668115988614)) (node (lf 12148170899) (lf 9371864822732938641460) (lf 12148170899) (lf 12148170899)) (node (lf 131955422757064) (lf 1130533261190987832) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880275) (lf 134151559610406) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 109964048269376) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 139652339056726) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 82472499068936) (lf 6510321693) (lf 6510321693)) (node (lf 139104664395965) (lf 8707800060372300988486) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 8855148809891132719132) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 1071941932861472780) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 8707691942095406694412) (lf 16443613413) (lf 16443613413)) (lf 3309861))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 9297969755648862617644) (lf 61026049777679) (lf 61026049777679)) (node (lf 936859236700815496) (lf 828753599156125734) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203907735727) (lf 8707691955289546227748) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 112160789856286) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 8855392018564662329398) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 107762542444612) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547861) (lf 8560226095687728234544) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 131955086458956) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 1130484879457419272) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 8707610875103090622472) (lf 16980353181) (lf 16980353181)) (node (lf 70927023841393) (lf 1071971069114302544) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 126456052433063) (lf 7379508363183486566428) (lf 126456052433063) (lf 126456052433063)) (node (lf 4362543153) (lf 16845488142) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 107761669537806) (lf 16040927463) (lf 16040927463)) (lf 3391797)))) (node (node (node (node (lf 80273610948740) (lf 3195205) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825606665) (lf 6420241643651337650206) (lf 3825606665) (lf 3825606665)) (node (lf 11953940565911115702276) (lf 16845537300) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1080992019110461640) (lf 127553281785876) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 138550008840236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 91269868027942) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695761) (lf 9003056033251550101540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 100067235512366) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 139650862661696) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 15973179502) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 108863999754296) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 7526974227183351070744) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575917) (lf 1062934733338279944) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 114358336749576) (lf 123709958095056) (lf 123709958095056)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 7896026205547059920926) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023044231) (lf 1130512368188047382) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873069) (lf 8707691947592964833302) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707908) (lf 112160387203096) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849709) (lf 8855256909476329340980) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 1107982275759226928) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 8781478932684030279718) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1130537662727225452) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 891820486949388356) (lf 2072827) (lf 2072827))) (node (node (lf 2080612377) (lf 7822320290746845429784) (lf 2080612377) (lf 2080612377)) (node (lf 12684992669) (lf 828747552983023628) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 6789140486433576091660) (lf 7315726437) (lf 7315726437)) (lf 3490073))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 138549069316126) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 882795697320525860) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368015970476) (lf 8707610890496253411364) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 82814444134824463330082835) (lf 1277980) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1089971177462849682) (lf 8855392017465150701620) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5839167571) (lf 101165472677944) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 9003056034351061729318) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 139654083887216) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 6789140484234552836104) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 135253218738246) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125906229502117) (lf 6715389547731715719196) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 698140415144149006) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 114358605185036) (lf 16443547813) (lf 16443547813)) (lf 3424553))) (node (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 7822284272944942678060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249731208) (lf 891803996086911014) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9372026984762366017710) (lf 7305793448880598712356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235091) (lf 131951999451166) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 9372026953419035902006) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319253) (lf 1130531063107223622) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 127555160834096) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 1753174) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 747682759421771784) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 7231916385199915925512) (lf 6510338079) (lf 6510338079)) (node (lf 70927023743041) (lf 135255500439656) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3288653861) (lf 9371756723147742019612) (lf 3288653861) (lf 3288653861)) (node (lf 96718788228421268288241712) (lf 1071941932995690510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577847527) (lf 6789077440436839301140) (lf 16577847527) (lf 16577847527)) (lf 3359031)))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388130586632) (lf 8855211861385427648542) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 117111747289221) (lf 1071941933398343700) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726059) (lf 9933160468) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121271134789636) (lf 3441023) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288719405) (lf 9372080991117006307372) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 1130511270421233712) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722499121) (lf 7231916401692590342182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 1425454) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9371954901322555981888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108003719927611542) (lf 16510050422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896681) (lf 936849886153408568) (lf 16577896681) (lf 16577896681))) (node (node (lf 990878240020267148) (lf 86871619387416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 1130537656016338952) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 129751499767816) (lf 876645) (lf 876645)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 7527136360068471586846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575462789254) (lf 1130531059885998102) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091621) (lf 130851950936086) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1215997189164187654) (lf 123155503644696) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 131953275027628) (lf 9298023803242437673012) (lf 131953275027628) (lf 131953275027628)) (node (lf 1513271053890756684) (lf 891813891691561016) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132506789224625) (lf 108862791794726) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615985488019) (lf 109963377180726) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 8265096220299510841420) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 129755526299716) (lf 2072701) (lf 2072701))) (node (node (lf 6509813785) (lf 138548666662936) (lf 6509813785) (lf 6509813785)) (node (lf 1564735) (lf 1130512367516958732) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 738667313292935180) (lf 7315693637) (lf 7315693637)) (lf 3522845))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 9371900839435329765406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 1044925283906158628) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574767) (lf 96768029491236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 9372080995515052818484) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 101166881374256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910025) (lf 112163608428616) (lf 1677910025) (lf 1677910025)) (node (lf 106115288703129) (lf 9372081013107238862932) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 9002749773083725561864) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186634616894) (lf 129756331606096) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125356406513796) (lf 7822194192156302082076) (lf 125356406513796) (lf 125356406513796)) (node (lf 12819292319) (lf 792718756098211854) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 9396289548) (lf 7449944167) (lf 7449944167)) (lf 3457325))) (node (node (node (lf 1138699) (lf 3228023) (lf 1138699) (lf 1138699)) (node (lf 131403519221931) (lf 109962706092076) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 11141341222) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 108862657576996) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657349) (lf 98967589650476) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996881045) (lf 9371846814931498893376) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 1130538759688732742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390102) (lf 135251742343216) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101165338640520) (lf 2080894) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564843) (lf 828747552714588168) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 792708309798223880) (lf 15101321431) (lf 15101321431)) (node (lf 70926889394241) (lf 135255768875116) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3825606695) (lf 7527172387765978988572) (lf 3825606695) (lf 3825606695)) (node (lf 106115624304824) (lf 85221681659918) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 6789140490831622602772) (lf 16577781927) (lf 16577781927)) (lf 3359035))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3522875) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046750217) (lf 9298077833243826683932) (lf 7046750217) (lf 7046750217)) (node (lf 46734412161093) (lf 1130494775867523092) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 747678910594203668) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 8265060173910305767468) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 1130533259983028262) (lf 59928820162629) (lf 59928820162629)) (node (lf 70926084202601) (lf 127554355527716) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136316053) (lf 1409068) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 9298077853035035983936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1044949473161969744) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 9003074054247129382960) (lf 16577880279) (lf 16577880279))) (node (node (lf 221203) (lf 131956428636256) (lf 221203) (lf 221203)) (node (lf 2056371) (lf 1130512367248523272) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 8781478916191355863048) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 8264925058224903012382) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964839556) (lf 1130494776001740822) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 68727060930667) (lf 738672810851074070) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093893) (lf 85772107743256) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446959) (lf 8855301942174068244526) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707800064226900869260) (lf 16845766704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111225898279995991998988336) (lf 792724802472640550) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84022336846697872777953286) (lf 138550143057966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 8855355999663247949896) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 1130533264412213352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306679992) (lf 135252279214136) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2080563215) (lf 7379508360984463310872) (lf 2080563215) (lf 2080563215)) (node (lf 12953559221) (lf 1130484879725854732) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3490139) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292621) (lf 7896125284738862252062) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 747687706351681572) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 1107967980296126486) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86871016292486) (lf 94568469331996) (lf 86871016292486) (lf 86871016292486)) (node (lf 3691421747) (lf 8265060178308352278580) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 1044936279022436408) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 131953610063926) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655833) (lf 9372026965513663807564) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 6789068426640514777096) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 8707908145663846449220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092313) (lf 6715326497336932417564) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 1130531059214909452) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 96766418878476) (lf 16443580645) (lf 16443580645)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 7527082324569524437036) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 792724804284579878) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192090799) (lf 7305739405685070168100) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190509587) (lf 100066161770526) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025196665124454420) (lf 8855355989767643299894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 1071964473856475204) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 108863462883376) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 1671244) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 108862054031430) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 7674593206973476683784) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443547838) (lf 1044949471350030416) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 1130512367651176462) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449927751) (lf 90169483231246) (lf 7449927751) (lf 7449927751)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 3825508361) (lf 139648446742556) (lf 3825508361) (lf 3825508361)) (node (lf 11953868503918762827780) (lf 891797948303196180) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16175145189) (lf 107762072190996) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 1130537658029604902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 70926084202545) (lf 135250937036836) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117110136283269) (lf 138550008840236) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 123158187999296) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 16846225512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783927) (lf 7674728341350577111096) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 139654083887216) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 16845438984) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 882780302345797640) (lf 123709958095056) (lf 123709958095056)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 7527082316872943042590) (lf 1417261) (lf 1417261)) (node (lf 1468229558448218118) (lf 1130504671606538262) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 68726792233005) (lf 96767089967126) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 98966247473176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583834161) (lf 117659421818926) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 1071953478740197424) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 101166210285606) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118207768879251) (lf 112162266251316) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 8855392028460266979400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1108013062084804712) (lf 2056413) (lf 2056413)) (node (lf 16376463544) (lf 1044936277210497080) (lf 16376463544) (lf 16376463544))) (node (node (lf 999903581552459926) (lf 105563317338136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 1130494775330652172) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891)) (lf 3244303))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 116558836432926) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 828752495148040219) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167116) (lf 7305658340891777351716) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783713206178758790) (lf 105563585773596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 116560312827956) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430988) (lf 1071957876786708536) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880243) (lf 135251071254566) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 112163071557696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543129) (lf 131956428636256) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 8781325793804024987656) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 127556637229126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3557138469) (lf 9297870667660967264284) (lf 3557138469) (lf 3557138469)) (node (lf 8523341871) (lf 1130537656284774412) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 828739305840508940) (lf 15906676933) (lf 15906676933)) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3309935) (lf 110511187370119) (lf 110511187370119)) (node (lf 91276186993368266130636814) (lf 7379562415175108132908) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 1130504672680280102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773485231) (lf 8781478931584518651940) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 1294366) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 9371909859828724056118) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 13288824902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 8707800048277673082928) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 138552156323916) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 698140414741495816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 9002758780282980319240) (lf 1826911) (lf 1826911)) (node (lf 70927023841377) (lf 1098992666878574672) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 126455515504774) (lf 7527082315773431414812) (lf 126455515504774) (lf 126455515504774)) (node (lf 70922862534705) (lf 1044920335231418382) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577798375) (lf 108861181181966) (lf 16577798375) (lf 16577798375)) (lf 3424565)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 7046897713) (lf 7084324430306089467934) (lf 7046897713) (lf 7046897713)) (node (lf 117111747322053) (lf 1044920335634071572) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 129752305074196) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959783715618958) (lf 8265096202707324796972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 828759098861748272) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695729) (lf 1044925282094219300) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230218758660702340) (lf 105564793733166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 8855392024062220468288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 16846274670) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 8560181064089500958776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663780156267462668) (lf 85772107743256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1130533257969762312) (lf 4362575901) (lf 4362575901)) (node (lf 15101313232) (lf 8560226073697495678984) (lf 15101313232) (lf 15101313232)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 8264961087021922041886) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200129735) (lf 10403102742) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104127639757) (lf 8781478923887937257494) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 1245208) (lf 1171471) (lf 1171471)) (node (lf 132504104607919) (lf 7527136372163099492404) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 96767426166832) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 828753599491670054) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615582834823) (lf 138550545711156) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 131955086458956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1099009161364930670) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 114362363281476) (lf 2089211) (lf 2089211))) (node (node (lf 4362330141) (lf 112160387203096) (lf 4362330141) (lf 4362330141)) (node (lf 16980091053) (lf 1130504670935449612) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 7305649320498383061004) (lf 7852597349) (lf 7852597349)) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 891802896575283236) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298226494919463764140) (lf 9002758795676143108132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8855446060660679245876) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 891820488761327684) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415253) (lf 1044926381605847078) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910037) (lf 131954281152576) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719513) (lf 139654889193596) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 90169080578056) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 13288603718) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 98967590576260) (lf 7084324429206577840156) (lf 98967590576260) (lf 98967590576260)) (node (lf 12953575583) (lf 738675560569667598) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 8707800028486463782924) (lf 15369543845) (lf 15369543845)) (lf 3375405))) (node (node (node (lf 900803497552822404) (lf 3277173) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122137102) (lf 8855301941074556616748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7181279307) (lf 1130512369261789222) (lf 7181279307) (lf 7181279307)) (node (lf 1080995317913796782) (lf 107763145932836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 9372080996614564446262) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1130533262130511942) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 129754184122416) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84122707067016) (lf 1835104) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548443) (lf 1130494775062216712) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 96766150443016) (lf 8523604055) (lf 8523604055)) (node (lf 70927023611969) (lf 15570305128) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 3825524773) (lf 7527091322972686172188) (lf 3825524773) (lf 3825524773)) (node (lf 106115557171377) (lf 1130534357884059662) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 82473304375316) (lf 16040911047) (lf 16040911047)) (lf 3408183)))) (node (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 9297933719155262193694) (lf 1400875) (lf 1400875)) (node (lf 1026937276964864197) (lf 81372451397652) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040943819) (lf 8707908119275567382548) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 3473791) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622125) (lf 7084369475098456277038) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 891809493645049904) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926084153425) (lf 7305703377987562766374) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 30238650343447) (lf 116559910174766) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 9298239982621621616704) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 16846340214) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896633) (lf 127555697705016) (lf 16577896633) (lf 16577896633))) (node (node (lf 990895282651873428) (lf 8855148807692109463576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 1107970729612066824) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 130851011411976) (lf 942181) (lf 942181)) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 105563719991326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200121478) (lf 1071941933532561430) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057823949) (lf 135249997512726) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1215997190170861574) (lf 131951596797976) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080969475564880044) (lf 7527172400960118521908) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271053890756680) (lf 1130512370469748792) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1085498367919587536) (lf 8560181054193896308774) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118208171532435) (lf 112162400469046) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 9298113888429124780108) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 76974940848136) (lf 1728667) (lf 1728667)) (node (lf 70926889558125) (lf 130855037943876) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6510092319) (lf 139648178307096) (lf 6510092319) (lf 6510092319)) (node (lf 4362592311) (lf 936833944040112140) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 7231871351402665394188) (lf 7852564549) (lf 7852564549)) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 9298239963929923944478) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 1062939682415673380) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584177088541573222) (lf 8560081973902582349860) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14161207443) (lf 139648446742556) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 105565330604086) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 16845930564) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101521842143284) (lf 8560118009296671146032) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3825410071) (lf 1638472) (lf 3825410071) (lf 3825410071)) (node (lf 12953526453) (lf 9298240000213807661152) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 738665114269679624) (lf 16980386013) (lf 16980386013)) (node (lf 115457138711704186097745982) (lf 134154378182736) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1026919682631049348) (lf 7895981168451274506268) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325175) (lf 1130500273023090702) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 8707908114877520871436) (lf 7986815079) (lf 7986815079)) (lf 3506477))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 8855337969871575646252) (lf 105015240155303) (lf 105015240155303)) (node (lf 128656552321162) (lf 16845684774) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129856946281) (lf 8560181053094384680996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 100067101294636) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 108862054072390) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386258998) (lf 11812208688) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 101165338624136) (lf 123159530176596) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564827) (lf 1130504670667014152) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 7231952413996934955016) (lf 17114603743) (lf 17114603743)) (node (lf 70926084087873) (lf 15838740588) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 3288653833) (lf 7822320292945868685340) (lf 3288653833) (lf 3288653833)) (node (lf 106115624304816) (lf 698140415546802196) (lf 106115624304816) (lf 106115624304816)) (node (lf 15503777959) (lf 7305649324896429572116) (lf 15503777959) (lf 15503777959)) (lf 3391803))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 3825606693) (lf 116558702215196) (lf 3825606693) (lf 3825606693)) (node (lf 55531042086981) (lf 792718756500865044) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145191) (lf 8707655917696434176020) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 8855355984270085161004) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1071947981182058534) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 129753378816036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 116559775957036) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 9371864829330008408128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1071971070926241872) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1062946277673500720) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286299) (lf 138553498501216) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 936833943771676680) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 828737106817253384) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1062977063999078504) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 8855220868584682405918) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 792718756635082774) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 6789149499130388987926) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 86871619387416) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477613) (lf 109962840309806) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 1044931880975925296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225898279995991730552880) (lf 7231952430489609371686) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84023517546404981246148614) (lf 139649654702126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 9371864833728054919240) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1071984265065775208) (lf 1827037) (lf 1827037)) (node (lf 16510779576) (lf 12349079608) (lf 16510779576) (lf 16510779576))) (node (node (lf 86441664369572064459407374) (lf 98966247473176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 698140415009931276) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 9003056017858387312648) (lf 1990885) (lf 1990885)) (lf 3260685))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 8855355976573503766558) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874311) (lf 1130494776941264932) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590605) (lf 6494001601647080685604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95667109314694) (lf 95667980976156) (lf 95667109314694) (lf 95667109314694)) (node (lf 11289920813158069854226) (lf 8855355988668131672116) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1080987069898653896) (lf 1130531062167699512) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662547) (lf 129753513033766) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 138550679928886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 9372081008709192351820) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 81372987424776) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 1044942874280263748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297071879068287000) (lf 7526983236581629083676) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4228309023) (lf 1062934733606715404) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 8707655913298387664908) (lf 15638241477) (lf 15638241477)) (lf 3178789))) (node (node (node (lf 4899020805) (lf 3342701) (lf 4899020805) (lf 4899020805)) (node (lf 61026184060967) (lf 8264952087519248678956) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 1130500274633703462) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203907735783) (lf 101166076067876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 116560447045686) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1130534361507938372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 891809491833110576) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410057) (lf 116561923440716) (lf 3825410057) (lf 3825410057)) (node (lf 499755) (lf 698134917183275016) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 91268592222216) (lf 16980353229) (lf 16980353229)) (node (lf 1148555359906676926) (lf 8781713142954398154832) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005875364007) (lf 8855220867485170778140) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 936833944174329870) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 8707655914397899292686) (lf 7986798663) (lf 7986798663)) (lf 3162419)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 7046897701) (lf 8855392004271011168284) (lf 7046897701) (lf 7046897701)) (node (lf 11953940561512800755716) (lf 1130512368053829652) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241481) (lf 108861583835156) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 1107976778201088038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856716849) (lf 11006902308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 139649520484396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 131954281152576) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 15838961772) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 107764488110136) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1044920334828765192) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 108860778528776) (lf 123709958095056) (lf 123709958095056)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3293521) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858438) (lf 882790749182656534) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 110016382146554406048989228) (lf 8707655918795945803798) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828892453707914) (lf 100065759117336) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11216124835161333678124) (lf 131953073193006) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750395977) (lf 1130534360165761072) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074449) (lf 8560118003799113007142) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421443301511) (lf 1474612) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 9298239987019668127816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 138004279591016) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 1062950675720011832) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459918) (lf 8855301930079440338968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 792718755963994124) (lf 12685058205) (lf 12685058205)) (node (lf 133056612319460) (lf 82472767504396) (lf 133056612319460) (lf 133056612319460)) (lf 3391763))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 117658348077086) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 828752501791981604) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167084) (lf 91270471270436) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430984) (lf 1130534360702631992) (lf 131956429430984) (lf 131956429430984)) (node (lf 16309182643) (lf 11141120038) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 1572928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 6125057697579801018376) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 129755660517446) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10773348927599370608644) (lf 9371657643955939688476) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8523341855) (lf 1107970729880502284) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 107761535320076) (lf 15906676901) (lf 15906676901)) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122169894) (lf 7527136367765052981292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044945627757707400) (lf 882796796832153638) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 9076626836764408348708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321931657363) (lf 116558836432926) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 8855446061760190873654) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 16845946950) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443416757) (lf 8781587024572645507120) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715094462601) (lf 139651667968076) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 738675560167014408) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 747672313524437000) (lf 6510338135) (lf 6510338135)) (node (lf 70927023841345) (lf 129757942218856) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 126456052375686) (lf 98966515908636) (lf 126456052375686) (lf 126456052375686)) (node (lf 8657575993) (lf 1130531059349127182) (lf 8657575993) (lf 8657575993)) (node (lf 15638257863) (lf 127552879132686) (lf 15638257863) (lf 15638257863)) (lf 3473717)))) (node (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 7527046288075924013086) (lf 7046832137) (lf 7046832137)) (node (lf 112713432342661) (lf 1062934734143586324) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449976939) (lf 130851816718356) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 8855392013067104190508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1130504673351368752) (lf 121510062301381) (lf 121510062301381)) (node (lf 70926084186193) (lf 1062939680603734052) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957683957892) (lf 109962840309806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 8855446067257749012544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 16375832692) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 114361557975096) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 103914386137229) (lf 7084261376612771282968) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 1071941932593037320) (lf 8389140541) (lf 8389140541)) (node (lf 15101296848) (lf 8707800026287440527368) (lf 15101296848) (lf 15101296848)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 8855256897381701435422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117661167575174) (lf 16845553686) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104127639725) (lf 114359276273686) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 116558433779736) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132504104607917) (lf 7822284277342989189172) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513262256791060552) (lf 138000521494576) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507057856689) (lf 107763280150566) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118207768879239) (lf 139650057355316) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 138552156323916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1108016360619688046) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 8707800059272789360708) (lf 2056435) (lf 2056435))) (node (node (lf 6509813789) (lf 9371864807339775852568) (lf 6509813789) (lf 6509813789)) (node (lf 16980091037) (lf 882790748511567884) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 90169349013516) (lf 7047258181) (lf 7047258181)) (lf 3440925))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 8265096195010743402526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 1130512369127571492) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007367613317292) (lf 747687706687225892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 9298239976024551850036) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 1130512371275055172) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1107976776389148710) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 138551351017536) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 8855401042256591503444) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 8560027915313891016712) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 1044943973791891526) (lf 2089087) (lf 2089087))) (node (node (lf 125356406571173) (lf 7527046286976412385308) (lf 125356406571173) (lf 125356406571173)) (node (lf 17114341567) (lf 747682759824424974) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041038983332) (lf 127552744914956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391789))) (node (node (node (lf 109961364447366) (lf 3309941) (lf 109961364447366) (lf 109961364447366)) (node (lf 97318524510375) (lf 9298023798844391161900) (lf 97318524510375) (lf 97318524510375)) (node (lf 5167996939) (lf 936839992360697894) (lf 5167996939) (lf 5167996939)) (node (lf 1144046262788374702) (lf 8560172045895129923620) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670547) (lf 139648580960286) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 109964048269376) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1130534361642156102) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 130853695766576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101165338640532) (lf 1966192) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 792718755695558664) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 8560081958509419560968) (lf 6376054815) (lf 6376054815)) (node (lf 70926889525345) (lf 130857722298476) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 2617548809) (lf 105563585773596) (lf 2617548809) (lf 2617548809)) (node (lf 869299194305118384) (lf 1098963530759962638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 9002686729286012026900) (lf 16040911015) (lf 16040911015)) (lf 3424567)))) (node (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 6715398556030482104350) (lf 3154485291) (lf 3154485291)) (node (lf 954875284611965060) (lf 738675561106538518) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040943787) (lf 1062930884510711828) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 62125695688749) (lf 100067235512366) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 1130512369932877872) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084153393) (lf 96768163708966) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 47830836387863) (lf 117659421818926) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 9372026958916594040896) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1269888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 129754720993336) (lf 16577798329) (lf 16577798329))) (node (node (lf 990895282651873420) (lf 9371657641756916432920) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 85221279006728) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 134149546344456) (lf 942183) (lf 942183)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 109961766567966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 1098963531296833558) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 10067378198) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911371) (lf 138548666662936) (lf 96217938911371) (lf 96217938911371)) (node (lf 131954281685166) (lf 7822320306140008218676) (lf 131954281685166) (lf 131954281685166)) (node (lf 123709085556937) (lf 936849887965347896) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587504) (lf 891803994274971686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 100615985488007) (lf 1490998) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 9371900864724097204300) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 8707493781512778776584) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419804) (lf 134153572876356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362313753) (lf 9372026936926361485336) (lf 4362313753) (lf 4362313753)) (node (lf 4362592303) (lf 10403020812) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 7305658327697637818380) (lf 7852564517) (lf 7852564517)) (lf 3440927))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 9372026940224896368670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1071946881670430756) (lf 128106595147913) (lf 128106595147913)) (node (lf 110621361578709332567834670) (lf 8707655926492527198244) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161436819) (lf 94568603549726) (lf 14161436819) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 8265006136212335362102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089988771796639890) (lf 1044942876092203076) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980549875) (lf 8707691961886615994416) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301641) (lf 131954818023496) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 9372026976508780085344) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 6494001586253917896712) (lf 15101304989) (lf 15101304989)) (node (lf 115457101795695841518534718) (lf 13959692368) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 828747553117241358) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1062926486464200716) (lf 7047274567) (lf 7047274567)) (lf 3359023))) (node (node (node (lf 2885787659) (lf 3309943) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 112161729380396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1044926383417786406) (lf 1679437) (lf 1679437)) (node (lf 70926084202605) (lf 8781541981979301953572) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525703317) (lf 105564659515436) (lf 117108525703317) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 7822338327135587500096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 138001997889606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086115580952630) (lf 8707908134668730171440) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 882790748243132424) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 101164197019656) (lf 15101321375) (lf 15101321375)) (node (lf 14167680482238421270592) (lf 15972958318) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 7046832167) (lf 8855337961075482624028) (lf 7046832167) (lf 7046832167)) (node (lf 106115624272048) (lf 738671705165357076) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870068535266164902) (lf 90169885884436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440955))))) (node (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 131951865233436) (lf 3288637449) (lf 3288637449)) (node (lf 46734412128261) (lf 828747553519894548) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789404873) (lf 8781442893991406600212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 9371864818334892130348) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 1130534359494672422) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913457) (lf 130852890460196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 123156845821996) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 116561118134336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1130537660848177232) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 1071953476928258096) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 139653010145376) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 1130517864806744072) (lf 2056363) (lf 2056363)) (node (lf 8657838161) (lf 107761266884616) (lf 8657838161) (lf 8657838161)) (node (lf 3227907) (lf 1071984263253835880) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 9297942726354516951070) (lf 15772016811) (lf 15772016811)) (node (lf 56630687899719) (lf 1130500273559961622) (lf 56630687899719) (lf 56630687899719)) (node (lf 68727060930605) (lf 7674593214670058078230) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 94568200896536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583703085) (lf 8855337970971087274030) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 1130531061630828592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111225898279994892218925104) (lf 7305739406784581795878) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643)) (node (lf 135256306679992) (lf 8707908139066776682552) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 855771350710796430) (lf 8855247886883911794712) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 738675560435449868) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 1044909888931430408) (lf 1925351) (lf 1925351)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125901) (lf 9298077834343338311710) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 792723704772952100) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 6789149506826970382372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95668115988618) (lf 98966515908636) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282405043) (lf 9298077846437966217268) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 1062950677531951160) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 130853024677926) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 139650191573046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 138552693194836) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 6789077433839769534472) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527037) (lf 114362497499206) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297089473536032792) (lf 86871887822876) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523341879) (lf 1130533258238197772) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 8781442889593360089100) (lf 15638241445) (lf 15638241445)) (lf 3260709))) (node (node (node (lf 4899151881) (lf 3162479) (lf 4899151881) (lf 4899151881)) (node (lf 61026184060943) (lf 8855247897879028072492) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 828753601303609382) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192058031) (lf 8560118002699601379364) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 109961766567966) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 131953610063926) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 1130537660042870852) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549813) (lf 114361021104176) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428896601853558792) (lf 123158993305676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 1130480481410842632) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 8560036922513145774088) (lf 14832738461) (lf 14832738461)) (node (lf 9408965512754617893054) (lf 1062963869859545168) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100067236438150) (lf 7084360458003596869660) (lf 100067236438150) (lf 100067236438150)) (node (lf 4362575921) (lf 10403037198) (lf 4362575921) (lf 4362575921)) (node (lf 6912794663) (lf 101164599672846) (lf 6912794663) (lf 6912794663)) (lf 3375413)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 7046733833) (lf 9298239962830412316700) (lf 7046733833) (lf 7046733833)) (node (lf 11953940565910847266820) (lf 10403086356) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16175145161) (lf 114359142055956) (lf 16175145161) (lf 16175145161))) (node (node (lf 24740957888523) (lf 3506557) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781442908838841073806) (lf 131952938975276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 1130538757541249062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 70926084186217) (lf 8707908128071660404772) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822122132367603810436) (lf 98967723868206) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508503) (lf 138551351017536) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 16846258284) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 882806690624864312) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946329101) (lf 7379400274593406222360) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 1130531058946473992) (lf 4362575925) (lf 4362575925)) (node (lf 15101313244) (lf 891787501600555016) (lf 15101313244) (lf 15101313244)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 7527091324072197799966) (lf 59926672416805) (lf 59926672416805)) (node (lf 127007083520135) (lf 891797948437413910) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091627) (lf 101165136543766) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046286980775231620) (lf 105563317338136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 138550143057966) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 1098975076504469552) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074417) (lf 8707691956389057855526) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985504407) (lf 116560312827956) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 9372026963314640552008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1130534364192292972) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 108864805060676) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 9371810764144247308312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 1130500272888872972) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069)) (lf 3162391))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 131951999451166) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 828752499644497956) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855504637150434525356) (lf 8560036937906308562980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 112160655638556) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 8265096207105371308084) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898653896) (lf 1107986673805738040) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056519836713138) (lf 8707908129171172032550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 116561118134336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 138554572243056) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 6493992579054663139336) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 130855172161606) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99517413499013) (lf 6420241642551826022428) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 1130538755796418572) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 108861046964236) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 83572078723204) (lf 3408241) (lf 83572078723204) (lf 83572078723204)) (node (lf 91277957880799342247591950) (lf 105564659515436) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747592) (lf 1130511269750145062) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1144046262788374758) (lf 828752499980042276) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516071190675) (lf 123155906297886) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 9298167919530025418806) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 1044943975603830854) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 936845488106897456) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094446217) (lf 1736788) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 1130493675550572552) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 6789194527430081380360) (lf 8523620447) (lf 8523620447)) (node (lf 70927023743073) (lf 130857453863016) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1035927981531652230) (lf 8855247889082935050268) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8657575985) (lf 1130533258372415502) (lf 8657575985) (lf 8657575985)) (node (lf 15638257831) (lf 8707908115977032499214) (lf 15638257831) (lf 15638257831)) (lf 3506485)))) (node (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 7046897673) (lf 8264916051025648255006) (lf 7046897673) (lf 7046897673)) (node (lf 125908377247941) (lf 1130533258775068692) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 9372026947921477763116) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 882802294390292528) (lf 130306155323589) (lf 130306155323589)) (node (lf 70926084186161) (lf 6789194543922755797030) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230220957885309060) (lf 112161863598126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 9298167925027583557696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 16846323828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372058511608756486326) (lf 8560226100085774745656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 846763051944411276) (lf 7526983234382605828120) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 1130534357481406472) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 127552476479496) (lf 843877) (lf 843877)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 9371765731446508404766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126457260597382) (lf 1044920335768289302) (lf 126457260597382) (lf 126457260597382)) (node (lf 130307900154029) (lf 127553416003606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1215988393071165446) (lf 117657945423896) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 105564995961004) (lf 8855301945472603127860) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513271052884082760) (lf 882806692436803640) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057660081) (lf 8707745999584586399782) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782161559) (lf 105565330604086) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 139651667968076) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 134150821511284) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 127556503011396) (lf 2056427) (lf 2056427))) (node (node (lf 4362330137) (lf 131951596797976) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808193998979228) (lf 891797947766325260) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852630117) (lf 8707601870102859120652) (lf 7852630117) (lf 7852630117)) (lf 3490077))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 8855392005370522796062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 11007123492) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 6789194542823244169252) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 131951865233436) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 9372026952319524274228) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 936856485035114564) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781667380) (lf 7231952435987167510576) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 31337759301653) (lf 139650862661696) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 9372026969911710318676) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 8707601867903835865096) (lf 15101305045) (lf 15101305045)) (node (lf 70927023792239) (lf 127557308317776) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 125355869642884) (lf 94568469331996) (lf 125355869642884) (lf 125355869642884)) (node (lf 12819292335) (lf 1130494775464869902) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 129751768203276) (lf 1892455) (lf 1892455)) (lf 3440941))) (node (node (node (lf 109961364447364) (lf 3211639) (lf 109961364447364) (lf 109961364447364)) (node (lf 97318524510351) (lf 7527172396562072010796) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 1130517866820010022) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788341934) (lf 8707745998485074772004) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136283283) (lf 95669054717996) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 8855337980866691924032) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 1130537660177088582) (lf 134704470204565) (lf 134704470204565)) (node (lf 65427854778423) (lf 134152230699056) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 828746454143238280) (lf 2064508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 1130500272620437512) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 8707655911099364409352) (lf 8523603999) (lf 8523603999)) (node (lf 70926889525313) (lf 134156257230956) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 7046750245) (lf 9298023790048298139676) (lf 7046750245) (lf 7046750245)) (node (lf 869299194305118384) (lf 1107970730014720014) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781959) (lf 6125057704176870785044) (lf 16577781959) (lf 16577781959)) (lf 3506487)))) (node (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 7527055295275178770462) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878649892996) (lf 747680004065943574) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9224444023324234301610) (lf 1071938083765469204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477615) (lf 7896026214343152943150) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 936845489918836784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 8560081975002093977638) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 123156980039726) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 9372081002112122585152) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 2056320) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 130854232637496) (lf 16443580601) (lf 16443580601))) (node (node (lf 8117414155484147122316) (lf 8855211858086892765208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 698136016963354636) (lf 8389107757) (lf 8389107757)) (node (lf 1594336947366314084) (lf 135249057988616) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 112160789856286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 85222218530838) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091597) (lf 8707908120375079010326) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938911367) (lf 139648178307096) (lf 96217938911367) (lf 96217938911367)) (node (lf 131954281685164) (lf 8855337974269622157364) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178579145) (lf 12349300792) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 114360350015526) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118208171532423) (lf 116560447045686) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 9371909871923351961676) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 5534662808028219293704) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658419772) (lf 135253084520516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509797401) (lf 9372080980121890029592) (lf 6509797401) (lf 6509797401)) (node (lf 4362592287) (lf 16845471756) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549)) (lf 3490079))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 1107975678689460260) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503521126143666995246) (lf 8781442902787499622436) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 95668115193886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 8855301946572114755638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1130531062973005892) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 107763951239216) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677893641) (lf 138551887888456) (lf 1677893641) (lf 1677893641)) (node (lf 12953526425) (lf 9372081019704308629600) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 6789149491433807593480) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443678942) (lf 8707908152260916215888) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3691372583) (lf 9297933718055750565916) (lf 3691372583) (lf 3691372583)) (node (lf 17114325167) (lf 1130504671069667342) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 6125057700878335901710) (lf 7047274535) (lf 7047274535)) (lf 3457327))) (node (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221927) (lf 7822338316140471222316) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 1130531060959739942) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946257) (lf 891802894763343908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 109962706092076) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 8265060184905422045248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 13959913552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213249465437307715638) (lf 1044931879163985968) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 237595) (lf 138552693194836) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 1130511267736879112) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 8560117987306438590472) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 16375611508) (lf 3162371) (lf 3162371))) (node (node (lf 3825524745) (lf 112160655638556) (lf 3825524745) (lf 3825524745)) (node (lf 106115490054320) (lf 738675560972320788) (lf 106115490054320) (lf 106115490054320)) (node (lf 1908841) (lf 738671711339446292) (lf 1908841) (lf 1908841)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p29011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13fe27f85270a0542fe013806ea17b009c03950bb804e01c285cc7110a3142de21590b5817242ce3d5881aa163158c0cc50af8b4619ca856c37f05151ebe1e7832b06de0fd2178c8810f5d0b9e17882e7071542ae30a862c8a1b14342a050a98bc610aa122c277048a021c114487d826e05e2428c66f103b1c042d6445588aa184240ac88310a2167a37fc5e50666141c40e86ff108a21f23c5c78b1029429e408806890d7207432f884510d502be00780aea14b185c32750a3863e07b2850c6170ce540260b59008a13f1aa42f48672a08f089c1c54811a08e204237ec19502291bee37e859d0df542762f79016a1370f842c181aaa133093c121838a8a37207428d8602a12f14c424f485b84a21274055451b908a216a28cc5190a5e146a84ac05f1ff9424e269851686671794283842c86630cc41bb8332a123009483547ab90f61eaa847c009000a0512846c005028d422e02c8436860f1c24385814886070c1c1b78302a113155c843c5790b193f8e02f8fe2a10b04c42c0851690ef03f42b184fc8df3167c37c8851110621da55cd08515720e7c5305085872a0e3c1c88a68a10714ac29283db0ec50536012806f001602aa0a4c14d001a0522279c70b09e5420601781d2a0ff034c086507d8986164a83dc5570b191956007809d1f59194632a85a30ca141e644687d990e21f6283bc21d04e141d62e981da89df13bc2a050738102029a838c3d70655419e0698146933b1dbc4ce4fa984e21cbc7d447d5a0ce1f52837c0d3022541b604080c481830204060506b810202aa365c6cb05a141a6299838a9dd33bac776867b1dd1419e4448896a0bb03d482e50658bf207ba247c3d1091d418e0628221010209722cac5570ab2108a2c9c5950a4a164a401c89f06d620344015061862e417e44c87f590fe1fd282ec5631f1906760c2819ca0b70204054505989aa1b3a82bc081018541561108010a0a7229445181b5117141461e883f4a09f179c21547c78f8e21ce4348872a09b00d4087504b8bea16b2824c2631231411e44187988fc721ec3f1482d908a20b2822c00d001e030a821c4e72083222c419c87f106540fe01584208d9316b439a86c90a8140f61de83f0a077151c39e50399102205a81bc52d0a7e128239fc72d0e7d40d60af815902ca37c239ec72d0e7922de45b88ad02422292819cc1302be054c5c6804f186d40c6396839b0e7d1b1639a86c4a05f16d4225840c8d8b1b142a0502d81a6043a815c1ab07c20f7406440b18b060f843b240ad815a001c058467787b219da814c55f082612827cdc3d50e661c043b14b5f873e18ac3a141ab830e06aa28fc57b1631123e10f82af0521122e245851f091d2d762a1858896b715443128f9a96331ccc1ea8764962f2d6c58c8b150ed22c5a5adcb5f16ba1db45ad4b5f8ee21ddc5af47518aca1d4208bc7310e9e1d4436185c90b5904460888009022d409e01483ff8ba20ff617a81d880ef0ffc1b683fc80eb01dc00280748f0b00d420e478380061e143c150258c3611ea7f7c05d1fdd408e39987010ec614bc36750219f2e211a7e4c2af1f913fbe2888feea03f0f7c3b3501d8b8a106a80dc5c70c2140662fd81eaa02f0c740f644f387b61d82276c4ed09e6150280ac5ef03d5404e2af84a4a0231bb4393500f8bda10e2806c2c70659402e01a8112a013034c0a547678e661d9a803c03700212fce269854090eb11543e548679102219a3c5c78b10e92fc65f98bf10a8140162e98037083d400e4228814907711643e5c5ed086d1e3e3c787ca8117062c045427b84f609d41c547bb90761eea800c2eb0ba21b1c3774fff8e6607bc2fa85f90ecd3ff62fd84369ff717e40f64ff981a605127fbc4bd0b191ede2ae87b69feb0ec40cd4107820e03d40084ff381e20404008419b8ac6066a7f8c55f09f53fbe2fb843a9fdb17ec21d4fdd830a3f727f5c8130f4721ec3d14fe987520fea7edc1851fb5217e43d885e914321ec4504fe78e621d427f2c88310213f8e2fd81ec906b225441a4fe191121f5241dc895110920e6426883a8f231e4441c4fdf907621343fb4fd3830a3f4a7eec5671fb70e9c0ce4f8f8ace3e3a7ecc7eb10fe1ed27e9c5691fa51d8639987609faf204444188569fab061c0c580c29fa70ed40ce46a390da1a8a7e8c7eb10fe222a7e7c5a90b5619ba7e6c5a10b4619ba449c793111d21b6449889510d93ede1ce8fb69f973e5c4424fc9874a0fd27e3c3591f253f161bf82949f87028c0ce4fc1843e096a7dfc37105293eae3968faa9f7b0134038800701851ece44487b29f773ec41f841ad817e06b23f4c8890fd121be268850a8d4f21bc3534fb98c4e08ea7dbc5550c4e1d0a7dac2c71f67087c1d5838a9f63221c4044faf875a03ec7c64fad833a06641d681129f5715543a0484f820605ea33bc187025e06aa33ac5cf0841032633a85a70ced031e063800b0191202e44f83f10f2b1e5440547818f02213c2cf4fa99f4a1d6a7d3c13302f13e9644d87df90e21f7a7d1c10302e91f7644a87dc9f43034c0084f9f830e06b27cec4d309f93e6e351874310df21bc443c889110d3e6644a87ba8f7f227442687be9f2f22544494f9586de0cb27c9c3a307e93e464498895100d3e3e0c280a50f6f0ec40ce47938f261eda0cdc18501fa066a7c6c18503353e2e30f83850a81) (ReplayFast.packedGroup 6 0x3a04025881b0ffa1eac40c87a1008a216c00d80790016001402781c721cd01e6420806f1b6a009c04a8dfc803710f4025881b0ffa1f043d588190f42207c022806d0036388487381a3016e01e40e3cfb9164e12d200dc151003605a47328dfd012a36d4746858707da12d40e3847d090606348978e84812b008403d84850129216e2318e728f1b124c066877f88ba39e2066cde30efe124c7408467087a00ac7268e831cf2448c022804b1036207c81c87ab10aa44d4742887b0036388487381a310b601e405b401b809e05b44208db500f602dc0d0814720ce03346fe801b0f1944de2ad874aa26b16c434886028eff39343bf8de2a2370c6c0a5477f8926115c0298e81008a21ec7418e73223621046da85bb0efe203c3d390e6a23705b40b7911b1c411dfe03d85bb003e1dfc407511b8346446a868c5f308751dfe3d3877f016e033486851338aae13ea898c5570a8144be12880aca25b0f84895c5831f3d3ee623e84830156094474240f781ee037a2ddc01f1f71103e2dd840ea2530f640d75127805644962e2841ea247177c2f38e7a8927124c03a5121874e3e3288fc3d3034d44762838e8a8927124c4ad487f8592037a249ce81092621fa88dc8eb034e06a4885836d07a614944b98f8d2231124e2498de296b72aac0908a9c947b01440384493a19e28f401284931d022d6c71081a30b8a108447581a722160db41e98973033644664a691178382234288ac02500e122264448e671c8e07f472b51138ace066251eca3d1bc537862af84fb0a6e128251ece811bc221fc2498e21034628f4593c5871d1928f6593910b14794446298858ca21f0144441510d8ffa204a43fc87f00a6403c739844b1d05442e2be81a8a1cf36d48738e209bc337844ad51098402392a43dc87b1cc9435627b8674a19f014c21a4de19bc2378a6fdc053201d378686a805100a600ac86785c50842107c2af847d221237842f486110d52129429b861b0b5a1b7c6fd84fc9bc337846fdc16f1bf5442601590cf0b8a108420f855f092638840d188eb034e06a41ee83d30a620af435a84a49bf737ec73250d78b0606ba867ce81219e014c5ad50cf9d0210d45ad4e7588f2022a62acc5318aa1502738c40d0b2e10aa249c95b009e124c8078e7d005621fc74044939d0239f4015895b009e10d473a8e7b089639c2042c085092640927e1c5f308713e567ca83f69f73121481746c38e561b0c3944e75888a10fc73a4fb78b96107a73ec04f00e137ee72c81f91c9937867dc8e4b1bc237ec6d98e7d008a3eda7dccddf1bc639346fe8db51d0e3ede03d818f0036433a7d6c57d1f3d3e2e2ae819896bf15642c84b5b9cf2111474148958a5e13f2444c8891cb607e472748898402084c722488384fe22062fa81ea90ff39e421f8e7290f739341008e8290e30c240a448698bf610e2429c72d16b521360c28fac8dff012437f484b8e6e3e2a422c39f1f712106012806e907f0134037483d8bd2435a415c72d16bd20962b38fc28e8b1cb43a2419382fe064a0d2c181034906b61ee81ac8ebb1cbc3ae47598e5e1d62406c72d1f6d1d0639687408e871cb43a1475b8e5e1d6a3dcc80d0f71208e426884a900b213441247b1909a1ec23c6c8050f191e76402879c8f1321143c4482190e2208a3f5c87f0fd51f4643f87d08fcb22243f2478791121e1a068c88901a11ffe44488208ff722543fd47f1912a1fc23e1c8690f851ff643d882a8f8321ec3e047a191061e82162c88105891dfe440877e8b3f214c2cf45239082148a3fdc83d0a451f9641f852286d71ff41b547ad8ffe0daa3c3c7fb06d50b163f282c481a31eb406840038f0e000a3bfc77f00051e263c480028f1b1e3400151078b561932858c185216142a62f98432a0b3011c854504f8e6a4162025c04b209d1d4639887509f930f447e4501780b6405a882c5ef20351ede0c287b681bf062406f46cf8e6a1b3a3afc7330ebd1d8e39987628ecb1ccc3b24197830a065a0ccc1850331067e0c2819e8c3f1cdc30f474f8e621d3a3a6c7310e991d2e398874a8353061c0d441af830e06ba0d3c187034d1d4e39887529f570e847d5483180b620c286fc5f721bd427602d909c81631ccc0584ddf808e012c6ef51038932107a880c4d30a2543fe0938010a1fb19e433750fb809e009c0b4806ea1f3013c037425f80a209f40f5425984b20dc412f50f78e221c9a87ac0530875210e33d86029003148c1b58801108543ce00780a6a1e3014c877c5f3086d43b630b864aa1d70af47d982be9f6b0f5c7da4801909a2002874c05121451f3e40287cea1cf068c03d80b6812b063c04a50e58296003c062501f8afe407a871c5f10c2e16b27fdc06f000e0312418c3291ff50c7e18f88178bf207a232ac5670ca91b1640b88810f2e01a227ac8891061036e362854101b6137206bc0d70a8113be27a84ee848b186412250e18bba10aa832c05b0652419285ec31d1fc5428e2fc90a28a1f05bc85e450d8a1e143286fc05d0a2210e286ec55f09f9436e2f690d980a610da86bc6af0c2143560158070a1a716ec27286d8a1a306840a350cf812a09a43cf80b90f4f22043d350cd8af616423fcc8950ff20daa865c3d507f509e613c838aa19342d485450c78b82185c354864ea18b16ac33950c38bda117421b50c18e220cc2281c16900e5)) (q (ReplayFast.packedGroup 6 0x1ee61ce91a70daa1ee44489230a49f15443a1524d853a4752925c3a307f1492682f875c8f7f04843ae87bf0349491e3fc87d3046d49161ad83f8a487016c0f347d7872e0b0c19d81cb05ba1f5c11f52418b9a075291fc70b0ec547d60ef87ad878a06041b587ad0fea1f7c8fa523d8fea0daa135c1df04d548ee1d391c2912748c444981928a43155c8d4448d891a14842c45239874e0fe23edc7db0f26064a91bc5d10b9a1d4a91ac3d105660fea919c21d053a08ea918c62b0aa21d12917c3b51fcd48b62a8882aa4570ed40cd47d78fd61f5a914c4c51d01489e36a9204a14b17248525225906613a2838c1e320e118f631e86310b59488e1e08758a4430d1481e4fd7879e3f5a90fc39b0daa1d0290ed19f0a15486e1d291e523a5486632c8852a1970ad486552038766480a90bc34505560fc290ac6590eb51fee29884a488ff1fec419847f09cd484e2e58420a4233eec3a0520f87e23ec43a1520da0be1d62905c10309f9481e2ae9206a41315ec2c752078f6e3e34016809b01da0042902c39b1fa21d02901c55b239d48062e7841ea3ff17d40f451fd80ae0a428fdc4d701bd47e60fa8e9ea3ef221c3a051f58626068c13551f384b647c68f18254a3df0f542bd83f90e361d8a8f5c3d523d547b6353873ca3d70e948f4c35f07f1479e1ea83a507f647967e9856904a23f9a8f1c5cd03b1478607d8300a3630e9415791b0a3bf134c28a431583be0c528eec2b523a5476e2ad91a8a3b3444425251d782060c028eac6590d4546662d29198a3a70d7c03b51d18992164a8e7c6411fcd473644788230b11472e179803303b13fe602e8ff88d471a8c3ad51c9879e0d541fa51c78afa19da8e2c2c303be1eb4136c7df04d9200e39786f50586200a8e1c3cf06aa0fe28e0c5f708651fbe1cd86d501d60b843f787eb0f26222c0c98745011a188412d4fd19fa20b828dfc4d309f146f60468192a37704247c64a0f8c56283a8dcc35b00ed46de7e58740a36b1b9c3a751b38dca1d3a401c8030eb946c61e883faa35f157489051ad8dea1d628d5c2c30ff146a62bc858ea34f0e5c2a58091234b03ac0c951a38aae163a8d0cfcd22e1467e41c889ca33b17dc86c519b9bda068c71b4fb7806a3eda8ccc5ab0c953e4e1e7834d1f25465e01981d2a32b0d5403b4db7879a06943ac81190de20cba69ecd3d1b6e082c6e451938b8e07528c8c55d1fb52a3e5478b330122281a8c7c55d0339463602e8434a3170f3c1a983f8a31305a483351878b8e461601481d69bf711746fd4fa180aa3e828c1c0d505a107be02b81eea3030f0c8bfc2710fbe1eb28bec57b0ec545ee02c90ee881f1394207488180ae22028bcc7f90fa608ea862c5a9218945de3568610a2eb00bc0eb51738ba207528b8c5e90c2111562e28454a207174c8815165806645928b7c5811f3d1b1e36382d08dfb00b437e51458ba600dc8a2516d8066174417d81d8a2d700c420e51698ba600dc21142298c3a08a28b3c27d0571440e01b84209043171422f8820a1ab00d486a48218062440a291c48d1042148a8b2c5c722c70bcc0ec516180be21d28afc05d0f95454e2f69152a2bb1ae422f8610a2b711dc30f51598bda18428abc2c7065d455635c82bea2a71164845515184820e2a8a7c01522991b162f18041002a1b14215514d80761b1482c51478ffa12da7e0c3ad032d1f0e2e881d88f4b149428b479f87563f020e2c12b01bd02d60148051228d024e2e381d68087068c03d822d003a010c0c780930f3e1e943d387c3016a0a7c0e2514b8a5e16328a4c6ed09fd451e2f785c7228b07b40f581d91f6a075a8a1c5d303b145061bc825a80071e8c001513f834623a289ec46522771ae430851398056118403851358ba6075a897c24b03ad448e027816d00dd447601481d2a21b014c22e8070a187014c86150e781f60eb42b38f8ca16b0a0c06244a98fe60c5a251c4a30a5212a2859c6430d7d07be14485f503dd220614488809c4344747104fed8b6a1dfc2dd4feb8dba16b200dc01b1bc53f5e1a983f48f1b0e2c123c2470c321e327dcc01f090a2d2e25b8829104e3f9481c8e70964f011c82c82672169216616382fc8b3317e40f544bb844e16b2249c599096d071e42b8602808b068c2838a4c8037006c42c90e9008a011c0288493087a12ec2f7909d1d1607ac7108261038e42cc199487b8a3610aa42cc01b092612ec732885910f639641f4859300ee2c2a43dce8100a20a5c43d8e8d0b261a243078b4a89773a0c022801b09263a04023843d0bba10ac40d87fd00a2216425d869f0d0a21ee72c88831d0d21665938e8089ef13dc21145998bb2209c3fe886710b2197c2cc86028f1b020c11441c780861e32022c493008a39e422e8e82808b17fc24980450802071c23347cf88fe1fea3bfcfd70c05071e00d80511fd9006e00d8de283430f4c1fd40bb8dda13e200dce4d0036071c023877f092610f42f3804b1036207c3d587cf1cb2098c05d81a1034638820d0c1a1017521c688685ba90b716e403d801f0462025c7f5840c8f8314bc27d41a1834221c40f0477f9c9a071c023801b092610f4025881b0f561dfc0b68e591c42098c3c6c1a301751dfe00d8e5903f239920e3ce4d09261dfc00d8e59019b07f474140798ace4482022ce7908ae39ca00dcde31c9a03343c68493087a) (ReplayFast.packedGroup 6 0x30bc80b9317842232e2987ccd90bde4c3c3cc8fe51a2a4c248b29315842232fa989c5ef03da062429a837b070214ec0c3871f0e3245b4197851302f6051a988c01500322ed2987c069042205646199017197d4c369738fd526194c2e985930f11fa0a744a9530f85360a8c484530b91ee4c2c490530d99420e141bd829105121acc986901525a54c3647b82a712414c2e1548912a613103c6075307840e08446265305870a0dec7ea829103d54c0e272891aa6030dcc1c09193259200cc18052f986e60e042f79193259207b4373803325eb0d4418052e78512185c35592f525f24b9a97fcceb0886336297ec017002a2e9a97dd23f0cdd4be62e0864d0bd20dcc29a837b0a5a19bc3a787190ec54b9e14492f525de32849738b8c85f700cc17d52e78c2e07ec103821118fa316466185f50b9a4b9c2d652f5a5de4bd468452f78bd219ba97ac5e90512185c355853506f64bb414486170d560dcc1c282550b9a17a442852f3812223da978c44f19b14bbe650821517112c9e03d8b26a5db1d8c33752e1806a41fa216c04108594b6e0c481850066043a96cc18903164b5e0368010a5ab311c0fb8c62a58f0c740a790bd0a25458e851851708753486020803f007a326c63190bd1849335e10b820f1926458c6234cc784d2318a592c757164932061c2837b0316061c2f485ef051a032a62dc5a70ca52f162f7861097231acc3084a7f888e256a42dc5d125890a2665092c906e60e1412d8289178a216c5c88029258e29fa60ac485120129fe0138a7f1829010e0a9804290b70a241b9838504b6216c10a8d2090b7081c62d85c703f608440ea8c81198e17bc1a881ec85134b241b9838504b614fc29692d705122ef411892d50056129c42d92d925c2335c232820919b94b6611892d890b714b401580270a7e129c5de823125b6122442d8c0ea5b700ac11892e125b6335e66b8900a5b7082466e86ad09914b561448b8899ff01ec04b4a7f830a063c4eb485b830a4b6a144c28925ae08545e085e917820dcc1c2825b03f6081c1088ba9174e2ec40f685c706a20752144d2d725920dcc1c2825b14fe33fc96a885b042a2fac968828925d707ec63e485b842a216c66e803725d3081c62c485b8886216a96ad2d5042a33ba96ac53f0a5a17cc21b843d08a6129c96a8fd504624b645f052d590b64b5267fca7f19fe121c10a8d0299ff14fc29684a504620dcc1c2825b120129fe1038a7e991333ac2238cfe94ff4ba403192cf04624b241b9838504b614fc0c4852d0a76062c80380330b8e129c10892eb258a14040fd8c6d1802322424484e514fd4bae0fd8c66a5d3084496b85e925920dcc1c2825b0312062c44081eb03da315c803919325d2198c8828351087a2f7465b885b8912216a974c373070200cc2e3919320964b9c3708300a5cf0e0429d90a3258a1b3a96bc18b030e0e141bd92d725cb030c14852e1a5c200dc0158b6ca5c32df40148c50a5bf0c7484752dd8312061c0a8816302aa313460e831d02894b5e96b92dd25be4b82971c03517fd4b865b692cf042a07ac2f78c58a5bf4b7496b92cf040e08240f585ef17194b7696b92dd174e08240f88bc1202a2ea296ec52d0a7e4b2401584a706e60e1412d92d7258e00ac96e92d918a14b76015820903e229f42448cdd202a31b296dc18f13a94b5e296853f0316062480384a7259200a41b9838504b64b5c5b281fb175207ac2f7821517814b5e11892d725b3122453e52d796fa07ec63681eb0bde4b5610a8cdca58f4b549638bc4a5ab08b41188c5aa5a74b4c133826319094b4e29f85350a5a14ec5ea826517e14b460c5818701952dd60fa8b7499af335c24384831769335e5dd848919ad4b3e96781f1040e2dc2967cc4103f62db2966d2cd041207f462052cd98b207c463e52cb84122f02964c18903160042963c22f174d4b1617a81d4a587172c2e484f8a5430ed42b492a11fce1b7495c52c18e6e186c2a051498216452295fcfd3005a4a0295ec1c10386228a09fc13b027e004217dc2fb25314aee1128290a57318e431785aca56f0f642c0814103554ad623884690bda10ea959c3d9025e069a958c581026206a2957c581026206aa1b2c3d9027a069a11fc0a3033d08e611f836504714ab646581b511c94aae2b186e525414aa62a686d50e8a4104953c4d109d14a062b49280a54b03ec181529387220a6c94952a38ad24a861da874ea53f355c74782031ca14a762e4864d253716ac377522f8ad248ba94cc5d103b54a0e2b4928285c70da4171529787be0a4e384857f0ec50a3e1498379051d42c607e90b0a4ab0eb492a482b8a8a4734415529585324a4e10e823aa50f19a4943529189123c3a947c795251b0d141f8528b826a05e2944c57b250f0f7c3b252858aba3eba941c0fb25030ed47c6527f876a3f4c24d8750a4fb0f549304c4f8ab63f9a3d6c2c303be0cec62787aca4f71b54170527980ee49de1e882b8a4eb48242c992738ab213228f7c3a90ab647bc3a752718752462a937c49b0b2549b61d491e8a4d70ea47f3526987a2499e1d391e8a4cb15e42c785270a2d1efe2bb83cd0dea1efa931c55d241149861d1835907f1497e02b81e6a4bb024411d5225a44a222a92dc65924b30f342bb875a85bf1fac16f525787aa0fe292ac0fb032d494e31286a389621a8a928c5cd03ad))) (q (q (ReplayFast.packedGroup 6 0xa03fcc75000632840c4818b03e23a0403ec029002100f601492c8800732841c2837b164e00f403e8d0500060a3463a82651231000e6508b2725de000c03f85ef260a01f6593803d170a0a2465092ef000601fc0c4818b0d5207ec1038c751d02401c0c8403d80fa00f40c4818b25fa401c988403d80fa000c0478bb7088e3284593803d08fa0a24977807f0b820dcc29680970bae178c2f28bc9179a185c35481170c95025e020842b03f6081c108881f17522e9c5d8879d22ca42740348ba102aa2e92047c07d007a11f465092ef164e000c03f8289090a023c6698447012e431c0fd8207042231b40718c50812f32849778b27000601fc01e8485011e025c03e8cd3088e0a241c2837304aa026435481fb042231b4071ccb722ca42741564099964e000c2348b28812f32843508ce8811f01f46508b27007a11f4977800300fe0a241c2818906e606140c5900704aa431c0478a8f0d1a081c62e408f83160624803853f0a6a14b429d808f040e3152047c47d218e0dec29a8765031606248038185088e023c116809118ba31845058757259e4c1c8518c5e811f183c53c407d807a32841c2818906e6062c5b2848516fa401c12a8b6d045a240a01ecb27000614fc0c4852d031600f403e8b6d200e12840474001887e007c25b8fb9105200043d08096811f2e040c58189200e2df421f8469164101f6650803d16ca000c5c092ef164e01fc1c283730a6a14ec0e4822d04aa08149678b79213a428c5b5851d1736141c545403d964e000c6448ca1164e4bbc001807f0312062c01e8bb7008207ec1038ba9174e401c0c89311176a19e45a5403d9942081c01e801519422c9c977800300fe14fc1c2818906e614d4296853b031601f412a8c55008208449679307011e4274851881f183a147462f879d0a0e01a454092dd00224b8c81b407d807a328459392ef000601fc04c818b0312401c6698b63002a05f40fd821118e232e42f781eb03da42748b2819104c20c246178c0b0cf201f204cc03d002a010407188191036207c3d087fd0f3a026403481bf0969038e01e8ca10422048c07142ad99c6302461681550d89048e0fd8c790082428c091419188d24412091c42b0bca3462071c041031606248038015196e07ec63380e30f3220a4034812310261e8c67f8bdd11020494665412382a2062c0c49007196e061c206840b0b2e137c21692db0a0a301c0a381551851038e7f28e70807b00546508b2705124bbc001807f0b8214fc0c4852d031608ac116803d0f321e5c3cd8fe520721ff4091808f200e1284863818b0312401c07181258d1a12da071cce301c6332c20792c51a65023e29f85350a5a14ec62a8c4d0082023c84e90a3183a0ccc62f412384223282047c04b188100f66508b2725de000c03f808f008200fc01e8c71185e427498b408f994208b400a8b2725de000c03f806903f608440478c7118a632e484e9165185e0554605408f99420a9c108822d164e4bbc001807f051206240c584b7104e40e421585d70bc6023c8038c5d26363132047cca125de2c9c001807f051214fc29684a1011d038e62e8ccb22ca3062047c46916461aa4688407f8a7e06240c2852d0316061c5e08b8d1a0633bc00a8447008201fc091822d18b2401c250846b19ba27e404780110066304c071879900d207ec108815102aa31f48a98cc281c73f943c180e30815048e5e08b8d1a0633bc03f8041088e005429f8189030a14b40c5820718b2401c250846b19ba27e453b80110066073c6098abb01ca03ac0348811081501fe0c4818b090a4c3466e4003a5de32840c4818b07d62e349868ca125de2c9c1f58d03000634943468b8d1782062c0c493190022004c66e844d090a081c62c8033182601fc61b803d02aa01a48a3879a80ff42f4973407d807a033c0aa80690f321e5c3cd8fe50f420bc43f1840d0816025c04c812502460ab42cd84e309c203ac03f807d032215d41df82c51001000e6508b2725de0fac5c68d031782062c0c480110a7e0614296800309423374242820718b200cc609818f119d105636e874e80070a2430b92ef07d62f040c58189263200442fd8ca1070a0dcc29685cb200e412c12a8c59045a000c3298117070214ec8074003806a304c5c68bc10026061423e8415083245ec5f58905118600ec03d8cff01c6000a1f5d319164e0a2443a83eaa01f1b7436748758b82185c82586a90bf614fc29683810a763f8c22a870509421b3c36e864a87d74c6459385350a7621d41f590bd2146145c95a900e87d7328498a83eaa63b08445d84b958422332a1f5c7cb0a7e2c9c2968875094232845b28b85172a2df434684850c1e2de41b9837b173a0fdc1f58b00a6334c645c4531b8b820e0429d86170b5a1c7c38e86cea63332840fd8c78a62731d46368c41090a08b453b52eba5de32849758b8ca61b401c97452e78422330a8a9d2df186d2c9e9778d0917124c34650915325ce4c4c2f785ed164d4c4e9868ca122a60e14973837b05220a2435985c1262607ac593c1fb175232146388b2717a94c4e22c8610a61b062c0c48373070a4c3412a900705121acc2e0843d22b24bfa8a9c373070a4c3412a82890d664b9c1bd9153087a4414987c28d25a1454e8a9818b03120dcc1c2930d04aa401c98892e719420dec968828d0bde4c4c9878041007a) (ReplayFast.packedGroup 6 0xf60228fd5008a006c01e92d90b820e141bd8071004a000c35a883d06be0a5415e403d808a00f45408c56808b006c0b6806b12b630cc00d816d00d601340288053008a00140b7852d0a76010c5559213204e13f2022c5350a7614541c2837b0702061c04b871d052a0cd46198501191a2f540228c708a0333ac29a853f0a5a14ec0c385011a6a2fc41888507034628c2280c18717ce0bc61348b5b1441006e1c2837b0a5a14ec00d82f10b2e00140268051009e0a2c6108c2517a207f40f88263186e30748b2902715162fec61e8501260630b22cbc2f11082000a178c01b0312061c22e82f1183a013c0a283550b2d0bc6178801b070a06141bd8187009a01440278bd1184207dc61b809718760a541348a21134206c44f1431d91a206c447542f180360bc448e8a7914fa0c745404a7d8a6a14ec61b81f70d42308253cc1890a6a14ec0c38145186e07dc61090a31fc6147248ec8410312061c0a38ba5030a4b240138bfb031e2342178c189030e1c741788147186511760148a7685e314d429d845d05e2144a22ec5350a76117428942f18d6a17048ac401b8036009c29a852d0b1e0bc40a98c0e85e3061c0c29052803701bc03a8535003620fc53c805300a229f408c838506f614ec0c38aab0d6a025c23182950a2a0ae463c825105e22f9448e8d0485e314fc29684a1030e2aa45f082f1173d2476134891c95572aac0c38aa917d607dc5ea4aab830e2f4c554c1a311d52a0668481f718f1006e53e8a7900de04641c2853506f614ec026805100a60a2c54080970e3a147400d8aa903e24b4c6388aa319192aa629a81190a7614741bd838505162f6464d8c63195632c41348aa38a0e2aaa540d2cd25aa329253eca790b9a409c0ec8a7703ae0bcc129800300a229f454588b31502054c602491d9166237c08e891c951f17c43394a8b8a5a14ec23184fd242529f61298003009a0dec1c2805105160bcc53e8a8b012e12da545ca7d000601444598a81a066054c0fe8c0094fb14fc29684a1193e2eb41788c9694f301d4037846500a231e453c8a771a1207f46504a7998ae07dc6844a77849a494252fc5c7227527e635c84c8932723e4048892a90eb0a5415c48718312062c02f801090530a2c82440cb84fa032a413d09d0bde14d429d805f22c50ff61fe81d910230bcc27e4801900227d44e381b7132520064008a3b036226aa400c1bd03662662065c18b030e015c06547fd91de1f8e0d888d48f4315541d087428f3732cc0fd8c908f3332ac0fd8c848f2f32942248c9a8d8b017c80c43eb80be17ec1f546a1a146145a2f3c8d1120602444b14597830a061c271c8eb09c3234425ac1b312990b160c28187129a12d416244b7a5a6246225acc9f0b0e32ca162c2c511a910b60c381850817253416288c103762352162c1c1036623ba156c2ad18c6085463e42ad83f6080c652428995522be414f8c6303be2b82092c21118cd025e2f4931a812b185c2fa837b0702170498d904b0e0a0cba03fc5c10c2101f64ad804399b234242208cea8007000c96480270052010c6508209174e2ffc1b98385000600a412a818f19420dcc0c2837b11860a941fd88ca808701f45e08003194206240c5807f1faa2fac01e8095259a31642fa82050086330c80b8c36812b304c013801080ff3f5403e8d2519420e141bd829117d6099c03e8bc1000632841c28373259200a412a8c59045a297a03ec07d00063284144838506e60dec2e086b308ca18442f485ef25920a3401492d104aa4b4c1c2837b051a297c1b9837b054e0a941fd8aa280fb0a2403f80970bea01f404a8d03058a07b204ac00300fe01f404b85f519420a240f680950b9a00a40ec821306a232f204ac07d055a328203ecca108160a2403f80030322025c2fa81ed058a220403e8189031600440148027024a16ec40987a304122f4c04a8bfe824b00a4092440b851201fc29f852d0006064425080970bea07b4162807d19ba0bc62428962858b17d430b853506f60b1203ec07f012e17d414486170a6a0dec0f6807d17820b1635492fa80fb32840018189031601f41048ba6812f0b140018ca10312062c04b8d03002200a4156c2091d01025e0018189031601f46508003058a025c0c8838506e6095429f852d094229f4092848505e1049666e820918a1025e01e82ad0322025c092844b178208b462c43eba17a458a092c191012e0494178d2cb174d0496116848518b231744388124858b01fc1c2837b0316061c2f792e503d50ab65dd822d1d01025e04b8bb480031214000412381d24aa2071c7110a2502660138174811f185c84f407f994201fc04780030322026421e92cd0a7e14d4296853b0f96038a04ccca101320e1403f8373011e0954001853f0a6a14b429d84a1259a048c22e80e381c631c2091d2cd0a7e14d4296853b0f964c4c071c1f118a902660478099194101fe0478ca101320dec1c280e3051614fc1b9808f04aa01fc0018ca10a5a0ab40c884a102460b141168c14858b31046ef8bd30bce01ec13190b6832306240c58190855b06240c5843f024606460158010824731445f08c6d045a098c52f40e3811e32840718123259905f64ac88cd012223fa091c28906e60e1404782550006170464090c70d5240dc231861081c70e141bd930e81332ea40f88ba6812f08b4628408f807a)) (q (ReplayFast.packedGroup 6 0x13da065c5b1108502de23190da812f013c06981690295025602885f9228901a6002843680c31c248e04045892e192a020c311153900e62f685c11721006e00d88ab01ce231a00dc0eb01d2228a00bc5b5081900562298013892e4012001cd0d0026005c53c82ad008200ec001805f002e29e4020803b0006006c156805700b60e1429a837b0a7600e410a8cef186e2fac00a80950522349428e8d2b04ce2a8a01cc01714f20ab4020803b0006016c01c4041808232941078c468083085497440158c2e005c1c0853b055a17d400d9017007208541038cef17d630dc62c80410b9a00ec0018bc1000a005403d904b03b20bcc17a8c130d9e033c18f826101721e0c3d44039802e006c3cb8c2519363294690820f0bba311c21585cd0076207c0018bad0f3a001400a806919ae0554602401b8036085c10a8c9280374b9c65240178b8201842f580170c2e1aa4428401780362e2404b8017172a32aa00bc01b002e00ec5c480970006011402f80cb016e00e2065d317193502de21e91050d66322201cc5e30036005c01d8b89012e032c00a8003007210ac40f879d016e01a2065d31d175902de00d8b89012e02dc65f821102ba309204bc71d00c302dc00b803b000600142e081d900362e240308cb1042207ec6678c8d012e17bc1a880ca816f006c00b803b1712000c02d8055008a025c3cc80b717b207ec5ea40b7800601541bd805b070a0a2c48c92d3198d0186619806107020dec2f783350a6a17a43b380170b8200ec001800503b2006c5c485ef008a0bd48b285e90f320e141bd828d0bda14b429d860906b613f4909879b25fe1d5c1444061802e00ec0018005012617040ec801b171214d41bd83810a76145c05b809705ea1d8c36785ad0c6201fc1a8835b01961e643cd875700c2016463c81fb0622326c2838aea80c30e141bd828d000614d4296806108b2162c25b82c481970e141bd8057052207a205bc5c1002e00ec001800503b2006c5c4838506f60e0429d832f008a015c0f482910c2e16b437086ce808b01140928c62808b07ec0ff8c92807700bc48e401794f2006c00b8c570416081c6498045007602561c2837b063e47f4851403b808a32cc655909d184a17bc2e083810a7632c4413871f0bc21d5c64d8caf0d9e141c36085bd007501162f7931a80771be430985ac802f4b3c6318b75188d004e686801314f2005c01d8c7903ea315a01dc03b008a195c00b824d14ee001435a838506f63f5443a403b802e006c38e85010e3229dc019803a808b1ad429a837b1a22185c2f492ec802f005c68885ef110609fc02d809503d1005e2e085ef08ba10f40658a79031214d41bd83810a76061c00b8a77049a00bc439800503aa07b45188351206e4c0422c87190a260cbc0a38151177a2f9c8a78cea802f29e400b871d197e082c62b401798ae0dec29a86570ece1ad42f7845d14f214ec0c3820b002e017c7f18459087621c428b813725be333c65e859719a1005e53c820b08ba10f4065801b031214d429d81870a26064400b805b213a051c5ee8cb9176205448a7401799d629e4065845d087a082c00d8cbf0e3e1bcc00b8bf717f22f445fa87570d821bfa00bc191002e10f424d905910361eac02081850a6a14b42c7804500f61f8c05b449b887a45320c8c18504a206440568031093611a2379c6f31a32170435a8a790bde0c240f4827f03da001453b86f3102a14d429d8fe300b6145422e843d019614fc1b9837b0a5a1c7438c874f0eca1c5c2d5864d04a232fc105834317a631548a78ba6902b317469a820b0e3a332a379c535061217bc0f4827f03da001453b845d087a17041bd86f10ece34442f7830903da016c01c8fe314fa1d5c3798c3f0bc21bc41878cfb0666206466885ef070214ec38f86cf18c234dc2d685bd0c26205253ec5350a7614546198ceb0a0e2d2253cc01b171121ce01b8a768077006c1b983810a020c0412691928027343400d8013171234241018c788027343453e85cd049a29e49628a77006e00cc009801b1502032c5c48c3300762f9a36cc8730db100ee01d8d0919b2303c68a92f102aa429c9844a7d80362e2453e8d089503062429a853b030e016c41892c694fb083c62b4a7980362e246848217197d00f601e8b8d16e208045bc4a31849a1ad497c86508b2f1d5c3448b508a03165c5b68b7103e62de20c8c18503161402021c19100862e323c5c78b21a51f8e0dc87e2808b05645d2403d807a01122cbc597041607fc620459798ce07d46264191832231f40fa8c588323080c1078c40808b330c1018c6680872dc40fb8b6c807b085c0ff8c7c803700f400d895b008a117402881911ffa010a22ec6b50bde01fa022cc79007a28c414b81f3008910b603592d6803700f4518845d003614d4296842d14f211942c6401b8036165a53ccc57041a3422518c01b197d165e1bd837307f1140612880a6807b006c1c2837b030e14042cb804d00a20a2c01e8c2919262f7463381a304c6237a01ec59700360e041bd850100a20cac026837307ea00f451881870346239419f88e294632f540fc8bd8923b173412981d68b2f000c01292c88a0306240c5804f000601f60128010808b328422e8c56807b30840fc81f3184a117460e401b8a6a14ec00d816d008a00f485181910a2e140496c886900f914062f7835703d9) (ReplayFast.packedGroup 6 0x1bd483086fe98534acc0978c290a0142ce2e381d884e70b3c36f904e84df09cc1b3826ea15f1c4409b90c10d8a14625fac4bf17e9429e72285372051427e2668e80a0eb03ac93d50718dd21caa836c12705a141661078f2aa0a700dc8a147b58f6a1fac16e504985664142823c04d018940de0c8838aa0670024006806ea0631ba42d6501f86763aca80cc25b04ae3ffe01787c296e3116c28a4229875e08a41fc46db87a20acc7f446d7875e49122cdc6db0b361b5a335c66b16e1319e7dc8c6701553ff62fa866e9ff70e4411d410f800a043a7f8c30100660bfa7eac291051a015c82b4fb9801600140554fb3804a28f273ec3ad1cf93bd67cf909102f539f607d8d2124a92eee2f88bbb002139c61008d6c9cb7089404e8e749c8b104c7f8413d827a41c26efc5c90c9935863028cd28e7f41e439f4d4f8b9a19323aec6f50eb92bae16386eb0dc22baa6a6c737208d34de2d3864c827304f409c80109a6b34cc02d828a9a670a4414585f503d934ae2b28c4c97e7157c5f94d2587c2300266bc005018908a666b92a2810f021c1144ccb8ad248bc6658617016108fe2b383ad047d348668a917505f934661ed923e9a2b0bf42e883009a230e7c11d90790e8934162a886250e89340e17f85cd17a533ee02a814499df183c3954271879619641384ce987a63e7a0a0c581028206ba671c20d1d3d30a6614832e99bb357c6a6820d1acd336629c852b09f5335e17b928099a717e43914c5f9082009462f4cc7998e396c8fc8d74998f331c101820f1c89334602680510515333e09990709997178405885f1022d331e6a781f71ab9330e1e983f8997f17d43384cbd8016079a65cc5310136022a65bc211042a07ec7564cb383f23582165c4d90e061b841654cb19b4e08246ad4caf858e0caa655c4031e8132960d580551f3d04161d581050142065a650c8851f2e1bfa64fd06d034d326e64b8b7b04262e3a64bcb77192a085c6534c5398a635b2614c5f91851324e44b86fe991b01348364c89a11e43e2642c2e9071532060268ffa98fb3acc6b6820b1ca905767928e3d02ba368263cc4dd258131d6027814a98e3009412a4c6da3fe205c3b04c678012052a5fdc58317f5318e02881ec98c33bd4778867b1de5317e00580a898bb1c2c2f04c598ae62a0262bc3dd1f652dd62b18b7498ab00140f34c539ab607dc6d34c51872a1d02627c6e7254531361d791b4988f190427b4c41826205d261fc6ed02060c0a144c0b10cc20a225f2c3e10b062f9261ec37904b930ee31f8750986f013402a81729867100c2454c2f8a4e14dc25347fb8a4a1fea616c37705f92fae1588bea9853015c0f54c258e6e088c1c54c218756074437582fe983b04b487f41c983921b441814bc1809a01c2052c0a51781306609391fa982b05ec609ce7d02e9303e0c482c91f652f6605f8bd8839f073c07f8302847f041411f4c0b83920bf2604c4bf2165301e0e7905a81830304002906a980b1b043c54c019f3e02045d04bff8b0619da5fdc38b1f3e2fe60438ba097ef03cc082801097eb104c2514bf1903a13fa0cac19501952fae16287070cd213cc1ef821f17592f9e23c8ba097cb3ffc02b912a97c316848574bdd80b607aa5cac5e10e162e525ecc0bd00212f56077801085970b2c367478b8f16103a5e9c2ff060200cc0eb4bd18e12407a5e6c2c900212f2637587229783159c0cf48438ace0eb4421881f1f1a06b432a80f300212eb61468bad05212eee112829497533e345d4819c976f12ec1c54bb5805e024a5d8c05721452eb602b81ec975300b40554ba7833a3e34016906a974b0e2c11185ac974306ac7cf80550189065642a886703292e7e42a903920b10b961d582e522a12e6e0188422972b160c1f085e103563e7c384805521c92e46007814a971b11c487a8466970b01440f34b818826127a5bec5e1151e02c25bcc2e507151d9e2c183e10ecd2dd6084819e96e319b42d647998ac61e625b6c22322b52dae3ec929296cb088c30f4b63805e44ba5adc3ad10852d2e312924e964f040c27f4af9882613fa575c5ad15c32aac0f2832c9577096412e821f05792aae382870f0b592aa61d68f8c8cc7198c33385ac95470f2c9264a9d88ca28f2545c0472191195600386548f2f1bb43cb4a818796485253ec56d10dd032e2ec80ca82470e6c0914a79875a4782518c3b323c924762e2915c8307036488d40d18306034237fc3c70dfd13de1d784f690eb153490f48718752495a22ac5ed08a9103e010840e90d3013c8c44851873e48c2421c56323750cce2ad920880930124199482787a63eb2412cfbb2061207e0c28824835b061c0d642ed874e066a0c8c2ed032104962e78124903b00dc89a481b8752313a40cc463224d017e02f8868902b00dc83a47ab87aa2c6487187628f530f4c957479d8afa163a3cdc19d257e02aa3cccf8d033a02040834797858e042497a46ff8ae646b237cc57b07b61d8a379c5590982162a32ec6ed09f919261d892068c6319a40584613977e2ef42a045e18b060f843b145bd8a4a14bc2cbc6ed2415140609783d9065513de373874c896f0ea424dc3d323d111763848724885719243a842c587be19a43b042ad8e0e2072144c3e10b0602c43b18665103907561f090d6832b185432e40af805a065405786fc832303543634125806a)))) (q (q (q (ReplayFast.packedGroup 6 0x13e4297858ea67b0ea43a64825871e0aa43138824a677155c7ce533986be33ba99bc007000a01b496350e38586438a99ac3dd0b0644b4999c1ab024e2f62998c6e726314cbe15483f0a1a72b7486985e0a65b18fc56e532b875230ea994c3df0ec14c4e0e58e80a5eb17b421952258a9223426bdc8750daa48923d7c3530f5d19560c2865487270e4c6bd46478766191a0d2c3c5034947161d38cc2983303c460c4797875a1e5a1c2c5570f39000e1c280030c420dcc12d4db78aee36da3f7c54d0fdd42e61e191c490070f1c4014a9b878e2a6a6afd2f51abd2a861e083bd07762a8276bcd870896365a752c39f0e813a6609b90b897e3040c3768bf1187d35ee1ce9312987f0d7461f41c581de0712659ccb31d4a07ec6bd4cb3842232ca6b8cd711d3207fc76b53278b9e108a992c56f0ae223d2833c05b20cd4c8e91688fca6430f8c1c5443980ba10e2053c00b000a029a98fc5fb0b592e6e018841e893b12745cd531d9062144a988c20f03ea3b025cfcb9f01954c3e9878d872622365a97fd2ff1b2e07f46b2531b8a6e14a427e5319875e1d4a603c37706da0bfa055c00f001202aa12bc3ab04ae301c12d53178ad21d4a98accc716f2329c5bb8c9b8406319264bcc9b192d41461d19050a6270e8453a4b75875a2dd23f1c5850fc503de26b80f69abb113c799425384a64a9264dcc9b042208546624bf797ee3e3265bccb71ab94c3e9878f3708863d2a988c4411b194c3e224844f1e5d4c3676c8d7304163962984c5cd0ca5071626d81c4a60f15142a18964a5b74b6c46e53058ad23f4c040879aa607170c2e382fea60315bc41552ff83f60854761520d8b8a108218cc3c7241a0c6297ed16905fd4bee7178f2306223aaa97cc90d124a0a6c4ab47e38fc622940df88c08fc71f8c0da88a29aff23d40dc88be9abf396474e81f51ae532de65b8d7f03fa084c6af4d7f996e359c0fc8d7e979b0eb45e68bf706014bd697a8d6503e2354a97ac20703f63932164c62b043a344207bc2c901ed4bc62e69184838b0b240e24c5b8b42316a977c5470a92151450152ed91ba0a9447249498a8e15144b548cd929207044664ba587562e925eac02d17a94af67a38f570892364274fc5cb08352e6e2e58b9a9ccf0e4c1c8839513bd391e0298d75805201c26a8c02917812de61778b7899bb35d47238d5103ee083c66e4e479aea085c1008cdc9aa335441018e469aeb35d473381f304163372733cead03ea35fa6bace671c9e07fc6aa4d6f9ade35d40fb820f1ac935d66a982031c9935be7418d9703ea3b0a457d2bd119606fc4574d5d9ade3a5c74f82171ab935be9768d75040235ba976c20303fe3b6a956d2ad038206ec46052e9922e0a6c48052d1a5aa4b4448952e791be0a7c47252e5910e48b2971c8dd0536237a96fcdc30466396296dd22d11e50c561e183149677151c2a2854316754b6696d92d8a5bb149c06f52db8372070c47252d9914a4b5e0dd88aea5ab0a7c15288f6a5a70e441ca890a9723002c5c852d1853223f2919c00d000a04520d2c57502420692818c6df20611f5691987d515012b762b08adc9cdb39ac3ab8e6ca59f061c8bf81aea14b4a8c852922ea59b3f8411b52cb903a490484084a2a58f3fcc0bd432186420682962ca8125833f2c5a5529b8b924a6c32552bb85861e1a95ad081232e065a954c56303394a9e02a8146a52717340ed517f81b20e2a84cc21d22fd332e1da8ccaa013028407c819681b30c9406c43218bc20e9c66183e10b0606ac1908ca5225a02c40c2873301b20e2c0439099032e0a4c8044cd7800e335a86dc3d521b549ee0038005018531d68198c74a4ef00a403746478c8e495e371874ca4a311b426650d38c66434a06cc0d90d95417e86491d28ebb0f1c37a875d20be0c528f2d0e522a546961cc91a4a3c34a0407691e1256546962a791a4a07b159c07c91e49017202c37f4fb1872a0ce443a8fa59f6240f2137cfa504dd475e37691d6a49f048485b524d826a01340bc40a587620292924d0571a6548fe51881a09b2707dc6c95231878e1d7290fc3a5238548562c09092a42749dc1fc520ba2e649043a65207801a044a902c4cb1d011406280827d256547f61d491c8a3f30ea487242e1871e0b828f2c0a30331478695f8bd8a37704bc0ba51b384a20aea8d6c3950e8546267e992bf0f3641ac95d517b806241aa7e8cfd10e8945d638184d90a251b262fb86c897cf14c45f3516381d24a9a3c3c21d072e1e1a0d0c3a703411d161cd8744a2bb0cf41705153a5024afc08951518e221c92215c3b3085510561d98414a29f0ecc1c5513581122bbe2af84a7226a1292143c28715dd45362e6864aa28f1b1c8a2c00f001a031289dc709212544d620984cc862f0cf418b512f805a0432895c64120321d32893c2cf065941861e3875d0dea047c830511b878e492418c50ff801e002405450f98daa153407492048ebb15cc3ae50f587362d2a879c7110e5143962b091b289e313c408850e3823e42da86dc3a507f5435e31f874aa1a7191415642df85be0daa322c5650c8943260588283225919163228feb8dc61d2a3a8c5650ea21d3c31986451fd5431e2f685ac95db0dbc1974add8dca1d2a0a0c3d902811bf601690f30df907760ee80b305150a1e56e877715d9021e14380868f5f04bc3d750b7878e) (ReplayFast.packedGroup 6 0x1f1c4c2933f0b361dc49398b588b3717142e385af0b3526a601181cc8b373a347a08f7f1e4a008c16c859a8f8f1614266459b8b361f1c0e649a7a6923682338c4b30ef63d72262c0730556026430584c5099e3bea262c71d0b82026403982ab07da131479244cf84560afa262c22b1e3a3b6434a91551e290d2e9b48073013217142e0860b0b8e183438e8719245e13dc56e86470c8a1d2c2ad8671055613144d384cf13520d141a549a9958612bc20186291e6a455477044cf89661dec2678f5c934f0aac4d38ac1159e12bc314877b1ece455478249a7868a072c7348e6f0c521dec59c44c5898a27640e08a92898b13145418a630ef60d1479244c5880613141a28a650ef63d02262c403095e131478546718ce229845388a6d08063cf478682d91ce519c63388ab515fa072c3148e848ce319c43148ab315fe072c25992288ce33ce4201935b15650d2e0e58e64815f0b1c61040738c1a256c38c871d0c1a171c30585c10b8a0264057867100e64d0a143c559235101ce4d387190e3a171c04c85eb0c1a182c2e085c5015e19c455f8073161a0a1c38582c706961bf63b68b5086970bfc1ba8373180e3a3410289ee850f0cfc26f86fd050e3dec7468ef703e6318c9a842878ef21db41438af10ab24822039c7190e3a18342e3860b0b82171404c80af0ce2269c55f8073072a0c0c07086f106964a9461f8a0d0aaa0cfc57487110e160b1c5aa8b5718421db42b98a9515c63dec9118233112e1ecc0c9434b8e321c7430685c70c1617042e28099015e19c44d38abf00e6301c19f89a90e160b1c61082ff06e60dd41a589bd133e1db415289efa1d63bea4d4c34b135101ce6038b13187e45244d6806706862b7c6ce8073009e014465749a78e32182c2e2809914e62adc53d8abf09fe0d2c4d380fd13de070499f8ad294f7182c5398099156e1c6438e860d0b8e17042e280af0ce229ec4fe8ad1067e2ac438593670eda4d0c74693491ef613940f98d9d1c324d349a84a7b8c1618345398099156e1c6438e85c70b8217140578671157e0cfc558870b150a2b5a539c7190e3a18342e3860b0b82171404c80af0ce229ec5398af7160227f416c8e8496031c742e385c10b8a1c64306860b013202bc338873b13fa0b645714af793fa0cec56f870b163a3dfc3b5933f16292b8e2e38e8c957f1c6438e85c10c1a171c30585c5013202bc4fe8670950b1db47bf4a7b8e321c7430685c70c1617042e28099015e19c45398b130daa27f47448f7703e60b5c77b9351269a385a539c7190e3a182c2e085c5013218342e380af0ce20d144fecf211e3902be91784f715ba191c3a686450e96156c0578b01156e29cc57b8b130806072c73940af950a27f455f8b2b14f62c8c1a280eb039602446fc80af1b612a165428345067e2b4c5588ae30e163d043b98ad6950b3c347328ae303962a542018a8495c72b442018ac48dfb2ba42018ae28ce3182c5a740998b82182c38c933d0dfa26242f5871d0b46183430585c101323c74792867d0d2a3c7c78a8ec9099902662f587190e3a168c30685c70c16170437e936b267a02644c284b3213e19c493a898d0ede4d047bf82d9126549d6385894506764d0449940998bd6168c30685c70c16170404c93531d9349d433740998bd61c6438e85a30c1a171c30585c10dfa4cf40f98671268a24cc04c82d91d910266418809902f119c6105820500ea22f433883430e162512939d273241119c66a98da11b324c340f9867d1aca366c13f8670a6d74cf44af53539d0a3a3433e8e86a69f4d4c0f993508dfb1c6438e85c70c1a170437e8ef700ea3c849a981f3269e4d429b4c60d12b54d966ad873b1ab14aa61d392a8a6bb14dc29484f8a6b3330c03b83a505711bf637e860b26ba0e949b2936926b225f29b4c60d00ea17142d2871d0e3217ac27f810102d244349b491df09a6149427c53598e3217049ac8f76a6d30fe48e183d50e2d4d6638c871d0b8e4d94306807526821b549ac536795ae1b545ab53658e3a171c2e0807726ba0abc1d293572386205a9b1c57923bd4d769ae87190e3a171c9a2536192ba12b44b4535d8dfa4d749ac535fa46642ea9aec60b0b82171c484935b83963a129acc60b0dfa24c29abd3571aae36040f98d68a6af4d5c10581ff1ca14d5e73481f51d5d4d56108820b1cb93dae2af84f892b312cc4ac4f199d023dac16c8f18a69b009c51e534b80be1c447f146fd8b82171c306871d0e321bf49a580751def3c849aa93528dfb17042e3871d0e324d3477b8e851e3a4d1c0f982051b3a3b1437e8ef29def17042e3871d0e323c849a98205041607cc6ce93510dfa3bec39d8ef68dfb17ac02885990b8a170430585c70c1a169438e87191f660abc25186fd09994d3638c85c10b8e1c749a68f2126a607cc9a8934f26ab082c6ce53539d121cec7464f219e4a1cec79053519d9a1cec764534f8c1a1c744188099813228f29a6c5c10c16171c306871d0e323dec7428f1d268e07cc1028d9d1d8a3bcc8878f750d1213247ac534ba68e01d46ce53499d1a082c79253479d0a082c78e410f801a043a37ec55923a60ae499f93412352163c1e893470a62499c25380a70dfa44540bd5347a412470c38b53458746301c1fc53439e7a3d0439d8f389b3b36646d0873b1b394d066039260a37f155c8df533f8aae)) (q (ReplayFast.packedGroup 6 0xc3c542881190c24012187cca31522014463d804d17d22a441be8387009a014441442f18d1a09945564041887a010403a41d198de07f464c404186fa2a44026804f00a2005439b83870e6a0e0c0e88be318e630c41878cf10b8e0bc42d6828b193a17ac1318335008233e2187ca91002a01446398201061d0746548805103a20c3c1008c7a861f005421e852b0a7221746609103204e20420e8c1d11a160bc65488051009a10f41c3837506fa171c41e86b9052a47a415e41d195220df40268533009e06bc0288015070e0e0c29c828b03a22a4c2f585e9066a14741ae81f9195a2f6c63282f1184d07e61be8383066a14cc0d7830f184607e4615430f861e2f5c0fc8bde861f2a546358c8f190e141c1878267153d2a5617881f919992a4e1be8387051614cc0d78bed194e30e4549835903464b9a549cc7f03f233120e8c37d070e2a44026805105161cdc39a85ad0b8e07446538fc725a12a46014843d00e12a1666d8ced087e340200ac43d002a2a124dfca710ba6299463f81fb194d218629e852b10e602642524015802a29c45488cdf0ba6299463f843d2206401482989bf10c234a24dfc2f50db1218629c86d121ba0bcc36cc1ff19890056548843d08a20054300821704061b6484a8c6e8db3109439b853d071214cc2958037103a174c82987d1200a440c1158a650d920b4c2f9847d09be26fc6358c8f190e0ffc8558c8b10c21b0436c40159522109421e8cdb20a6440c3768014952329cc227843d150b391c5c54a8396e607f45bb4a7b994607f463d4a739a1629c62e38a0c94db1ac43374a658e6e1cd498f4a618d3e1a1465645b38882103a022c7370e6219e434f8693170e01145c940158b6216cc6988d07002a33da506c7370e6a431a4fec02f049641aa48ec6b7123927be1008c8293b3122420649bf98ee31bc63980151905247639b8731049a353a433cd0b08922e2a432cb8b19da110c66d4863818e022a42ecced0882336a416c16920dd1f4639b87350ba616b23e4c5dd0bbe31ca3c7c5b50b66339a32fd103097a45a232dc3a90e9d18b626086ad0c5a02b46ea462d8cb613040568d3b0f1e130c26080ad0cbe18b487887c9200a08240fe8dae8f931f2422081fd1b751f260fe8dbc8f1f130c87884c1015a197c3c7895a8f8f011c870478f80a21e3c22091391b9908be1178db48f1f19c41048db28ce301446ba465f8d62370a32dc4c1015a1ab4261865b12b611246ea465b898202b435684c30c5a373c2f990ef0866002c00290251baa113c2bc8dcd177e2ef420e841f09de190e2e7933a8c5b130c4ad462397222e822e0c773244516de2db89890c5625a22dbc6290c4e25aa2d7c3a7032d166e17491828b2f0bcc8404503874a0ad41fd44e5a6d217ac30844b9875e156c8da422787aa1d8a10cc57d07a606aa0e6c2f51ffd025602780270a05007621e80230e3217ac308801d000a025401a802b04324d2c0f581ed039a2aac35986ad044e456c30f931b20390866262801d012a00ac38e8037016907366d08f53088e3d7205bcda102c6386205acc7d03fe073204ac01d000a17ac21e8095086e02dc7a94095803a008c2f5843d0c22131435c809500523a341028efa812b17ac21e801d000a025421b8f52803b008c2f5843d0c22007410c84b90d72131405a84e51ea64d2c76681fb1df5139601185eb0c221ae42628d8f1af242540fc8d6c897336847a0844d1eb908662f584c5003a02d46d08f5322c207fc76641cd83e6356a05ac0951b42111c7ae891d04223bea04acda108863d0200ec0230bd6131400e8095016e44f405a40b79e8210fc7ae40959ea617ac21e90d8803b10f400e80950046107c21085eb0c2213148868a3d00ea3af40e6918703e602da0e6c4c50abe17ac32181f303f202dc77290b3123a139204ac01d087a025426240b7816e39fa04ad10d147a3af40f981f91cfe0264772401d887a007426280951d1a28f40f98ecc812b347468f80950132165a00ec43d0046107c23e84210abe018c2f586110cf2131438c86f10bfe3dfc6ec859b1eba16bc14b883d0d6a3df42528f7b0bc6185423b85b70b8218b442e886310ca219c416878f0cbe196c25c83cb0ade1d6444c87d1003a08640ef8aab1279007600e82d9039917061158233230e3a322d7c4c5016b3bec68e8d1f03f2081476680b51d19166e89e8a9d0b2f3bec0fc8ecc89cb129429b8596898b1c74792441182a201d2057c7030b590266125881c80e7092c5da406187864262011c5c10b8e1c7438c806100463bdc9a38d9c804702bc0308073013217042e387190bd6008c2628c630e161042262d34f1d0a07cc76244118eee0d2e3b48b1080471c642e085c500c24d0c05780730b8e16bc2f58e8d1efe3dec10281f300460b6431286230c4e3bec9a881cd221e318c3e287c91efa1c448018dfb08223d4c36985e30f0102be03085c10e3a1c644fe40618696018404c8b0e80c301cc9b4834b00c219c42c9898480c31c7430685c70b8a01cc9b4834b098a2a442cd8061015e3c9474681f309ca009c51e8ecc89cb171438c8f411efe139470c40af80e60d2c3b8877b130a2634306860b24e501864d387c70ee2018486f80af1afa019c0bc89be815f0d1419f8ad9015e2bca3e3c3ed1e223c342218d7c8b371c6438e860d0c161714039834b098a) (ReplayFast.packedGroup 6 0x420467b82f3081e30323d1c21719751e3e000846b19d91aa60148657002a0e1c1be8671178231cc5f1829504d22a92329cd01003211ac32943eb8a6614e41f54653842a2e2a024c5ff192d007e0008cd5002a14ac29c902719ee103c60684f9022500660008cec802f000400a804919aa33cc2e6891d193a00646788653170600a40ec82d3002e33d434382131976409c1798cf700e6303200bc65317064bc4115803b1772007c00c8cf1123a327400a86ab04be11f400b88130f4633fc5f1888103fa31ca329c01919e224742f2c2151939006648e8c9d0b9a1cdc39a86b30bca2e0c0fd801918e5192e97b8cf48bcb327400a838706fa00a42328a9d107a31cc67a828d04ca2a9c3458cfc809329c40248d230b9a24745328ca718fe07ec2eec46b171d012646a85dd14ca173484a845b009117762ce8c65040611ac45c459d83fa08545b9846b88b6391a0e3c7370e624c22039c5b5081e1e2c7f2859d038d00662f785ac8003000400c8d0080031cdc39a800100e6171c34142f18e6e1cc4354864a80e7336c2358483090a01cc691803b178501ce039800119b611ac24287370e6a177401d85cd20960bc22eec00100e6336c23584850bca177424186530cf2005443d40738002336c2358483090a194c33c8019094200543098d23178e2d8c4fe85d117de01cc3e3465380321284399825f1a462f1c3298fcd16c5194e2f28737070e0df4399866f019217d414545e58032109444082f1005e194c63282150bca2dca329c02f0032109410181fd0bca2dda178cbaf03fa2eaa000cd130032128466d842505e2000400a878f04be348c34284671651178e125814d03a63ebc056425f8e6e1cc48a640018032128466d82f10e6e1cd4398867904be1734329863d19b600ec00c84a10c261cdc39885cd0ca608ac000801508d612145d78213042a07f45d98b671756472c81380290bf2143c5e581d9179e0b4c602446b80321284212801508d500060008bc284bf19e400c84a119b60bc42f180150d7e097c2d08b63105a348c7f68bc6905b336c00c84a1084a0054416425f99b600642508425002a097c416c48308d7119c590425f99b600642508425002a348c4168bc7090a16ec590880f08d640e43e3804b17de097c641482d8cf2178c00c84a1002a00bc125906b10f50bc639b87350b8e16b42e380150e6e1cc42f786050c961e3c1788b63178e12143048b2085e30e1c1be828d05e11e3e241867f16650bc664182f119511a765998b210c0e16b2341c5e90b59184e39b87310b9a093432945e5809a119c03845b39a1e00ec309414d8496053228dc01f13b1143e2418485182e00ec5d1440d8ba245b417a8cd90ddd01265c982151951006600a8019009221946608d1b042e08041098b8b18f6328c2fc891d221e097c6878d13173e2fa213fc6b104fd0c7e2fc81f983fe31fa039c78f0bba146a024c01900e610946858d1b0bba012438d8d170a7214ac27c8cdb1a1616d400a8d1f03f230442078fe510ae180c347869d122907e668580150e62472c2e68d0f0d1e1cec596811308d9012638d8d1719b6342c00a81f9009210346088b8b05e6465c101821518f6328c158831e881b336c00a852b0a7200a481384f91a2e0124608850f05e605bc90340498cf216d402441f98cf2336c68585b5002a14ac29c846d204e13e468b811300923042089c02905e605bc81981128197005430140498efe103a00cc6830cf2179403980151a16336c2da8019186a146c024401999b61a0c33c80731a1620b42d98b8b003216d400a821503f2328c206891d0d623f946878d1310ae032a0fcc53d0a6614ac29c8203042a31ec6519017123a16846878b6303f120b637880730e511a0e341801512b51a0e3418073084a00543998d0b19b6344c2368029105a409c68b86c11f9a472c0ec8c1105a61e2a416c7370e6633041008ffd18f516ce0148cdb0b6a179400a852b0a72409c27c8d170c06215c42a8fe5207216cc0248c11186a0bcc41646d98db231fa43dcbef19c2011c2da887a84ff1cdc399827f197d245665188d5923a343a45ccb93123a2dda341c42500e6219437880150e66347c3ab8683165e11b439090270e51219e6648217172521966858073808201ca0fcc4890c2501ce0fc80730b8e20f400a838706fa2194882828d122a1ccc4b0865912b9219630285c710531cdc39a85ac83f307e42e3883d105232b4039c6b900e61322414c7370e6a07ec2d685ef190d147665681fb190d01062e387370e6a01020fccb8b0b8e1cdc39a802908ca42cc6a8807500e2013c0fc86050b5907e629984250b8e20f400a838706fa14e42729105052a0d74264851d00e607e465140418c1216b200ac829002a1f442f79053087a440c020865d22ca2e2c660885d83fe31ea00ac041002a219241ec5e922ed01ce250853d0a56247403984a6894314f429584a10076127a32ec52b0a721972414c829008200544338cf0905300540208b8b089233b23fec7e30ffa22e2187c8af117225440de88d48083005401480412166414c187885d19e10c3e0209053005242cc5488051061e20a40e88cde90531104685430f802a01048298029216607642e681d306fa2a440268533009e06bc29e852b0496129c18784411a462fb461c8bc3091244fa187c85d19bd010600a843d0082))) (q (q (ReplayFast.packedGroup 6 0x17bc641404b800212ac022c861019645a200cc425095600043e890530ba614ac29c80190bde11bc8818c9705ea007a020c75716a1006600087d10ba6012c00c8b77008a1a345c785e9172d006602580190d3e1a3428e800100821f4200cc04b00021f4482981130032329a089c5e9195a1a2465a404b9946005400087d10096071c08940418bd201020e3c1fb18f5044e1c3837d16ee2dcc5c785e9051a2e5c1328aa50c0e2ab2037c01920a5012e2ff800120a6006454140178002174c08981c70096005c039806f170501ce5bb8b8f14ca01ca037c1c70226012c00b8b8f16ee01cc212804b0226005c5c78691000218840e384ab0ba6005439b873520961afc2378b28802f00043e880170be217d440e8621070e0dd40e3825b03a200dc037837d070e0a2c25583750a6614ac39983830a723004289858d04be0cd449e891912f225c40ef86f5191d097e891886907ea3e3420540178c42071c02584ab002e1afc4ba406f8002414c01b83830a7201ba0e8c00108ae391a037c04d0102415c0379007183a2f5406f404b8002071c08987d10bae414c00a85ff14e217a42f781d10096118c881807502061972025cb8316ee2e5c5b9861504ca21ac02541c7822612ac00087d10ba6005439b87351022026443081c708c617a45b38b97090e19fc34e41c7895614cc295858d038e00048298099095621848b48b7510221f441ba853306fa0e0c065846f23ae4044387870d24ee31d402681af0ff907368089052838f0004255886122d2414c2e987370a7a0e24299852b01961b24808411380c6188425580010fa2044c0e689bf04be11bc0e3425f8bde31ec0fd8ca283a31a6433f8ca70bd232b20e6c001095621848b480cb1022044c3e885d30c12018c2378a650db1044e0318621095617fc08981c78002174c29e852b0a7240148818811094a325c0e6814da3964372089c5ff00c612ac00090530ba611bc532811301320062089c5330002174c29587370a7a0e2403184ab0bfe11bc364862120a612948b49011019700042e980370a5614e41fe401fa39613f200cc063070e0e241be8c97042a4c5200bc6910cfe349a000c01709560004031801914e2007c2389094808307ec63f401f803e00645388001002e12ac250804119be31fc24181ff198a1034694873112d61cec69640418002080c63d401f8002018c00c8a71002e12ac238801914e2000400b84ab0942007c3098d2304064254641401f803e00645388001194e32a410185cd14ca319200fc01914e2000400b84ab09421cd410a81fb1a4631fc12f81c70bf618f2000c0170956128400080150e6e1cd400f85c714e2335402080cb19e6120c34e40cb800229c466a85c7002e12ac25080150e6e1cd4399803b04be0bc45dc8cf5090a33f42d685eb0c0e2c9467c40418002007c5388041193a005c25584a10cf21a6412f8cf28083007c0008a711706461c1158cd50b8e005c25584a1002a1cdc399861316c633cc5dc85b90906146c409885f008219e433f864a80831cdc39a90ab0d0633d200fc00119da005c25584a100820bcc00f8b930b9a184c5328a8280e707f45b9401f802e12ac02981d1019634bc2f9801f195207f464182131992044c5c68fc2803f074420480cb04fe2f1c20787350e6e34bc2f985ad0ba234c42da80530052005c25584a1002a220c0a6824b1906074c056801f05a603ec039850e881f00a400b84ab094214ac34f85e3195109fe0e8840901961cdc69785f30b6a005c39985bb1fca215c87e8053002a180c2ef827f1905032e00b84ab09421cdc39a85cd0c2629942d685f30195102639b873519c233942e683eb8be616b20e8c017095612841f58ce10b9a184c53281d087d7176400b8685002a16d430188571fca16ec29e85330a5614e42d942f38082005c25584a10e6e0e1c39a837d1a46337c01d85cd0c262f0c53285ad194e121463f85f31a4e0a34132891680832e2c6858cdb0082014c13fca650ba23f8c2fd843b21ee044e2998539217a1a82065cc8703fa32b2020c01709061a442d88c7b003f177c1008017002a007c3bf902e803f0054010877f002a102426f8cc10226304200bc0011a02007c00b80410bba33c2020c5c714e22e0c232883d0d5233d200bc01f1a02005c00080150e6e1cd40658cd519e216e42e3804122ca10346068cf7081e203c2d685d70bd217ac67a8cf90c2a1b043c040418002010465d827f14be084464e427f997617bc0ff8c72819729cc00fc0cb1a02005c179801f0d2609fc2358b970b2e2dda13fc017003e1a3c0008cfc803f17fc000801f07d633d465d8213040209fa1f5c46b172e165c64b401f803e11ac5cb859716ee0fac2ce401f802e16c400080151706007c7f288570c06176c3e490e919f10bce00082f319d909fe64e827f18e50bce0658d0105e6344c2cb83eb042a326a179c0cb1a020bcc2cb82171999165e39b87330be629b2179c0630091032e680865301961e3c5c582171981032e179878f0bb2005c33d85b1002a032c42b8fe50f4610341f587c716fe2e6428d840f16ce165c5b447c7881a3f9400b85b1002a080c6378c8b0a36103c5d58c030b2f092c2cb440d8e6a1cc420647a396ee0fac64d40cb802e16c406542f38f1e176400b867b0b62000400a8cd5193a2e0c3d1877f002a146c5dc824b039a) (ReplayFast.packedGroup 6 0x77c1894a8b897e2e02066c0cd1c992a1635b85929507019c6a24a7b94f635f40b08d4494f705940af8e0882a7054c0ac815f1be5054e6a281531a91121e81a848702b63522539c62b02450d9e44688910fb21e547fd836707e129c62ac91d894db046485b4a698aae4822533c6f5062d29967108e7894c704dc8604a618dca3e7252fc57f2275284e25e8592862f0b0c18b49fd8e0e1c0495c8adc93df18bc4f787650a4a14c47f383710c3d27be1b683791fce14a430f44b392b612cc4ba45b78b6e2404484862512152766005800501510c06163834f06011f96396854d0fc923561ee8fac88d7160c235466d8e0e19b4994476387ba235208bc1170ec525761d3855d231e25747c647999f3e32943cc49c189b604ec28b49bf801e00345e6495d84322204413495986ba05d248ec57b044d245627e92e109f123562be8fad1f4206aa45cc55d235122562bd855b0ec6045c3b248938af60322444c74f0a4a0ab43b14881810200b47d0487b876610543238fe70c6a16b208bc5f11fce185c08b46f98e161be2435c05908690fae30b83ea90d3439456e836f06da408c3b088678cca4ae2432c57922011d4e44a91a280770854107803b1cb11276018849d0846173c3a943f787460fda430c4370b4e11ea42fc57f0e121d7a42ec3512019215e26888558a9a35ea41ec02b083916662cc832f03cd20b624b8fb69027304c03a48119022204c531862514cd204e3158627158920465638a690c522b52407c5ef18c51f460b78f8c83e307c41038b728f9300046328c4903ea2dda3e3c44d12b51e8e1d0809111251e7e1bf837105f91e6e01b881d0f3e450a3c7c5eb0f03008c3084239839608e2243d0351a86054c6a3448580124232241c485090e37442418dcc890f121c2448f32890b3d646eb84851e711dfe3bf81b50376274a3bfc9c10382284a3a6c38f242d1cd6259837d15011b662bd875e8b2314ac29985908d93160c58c468f879e1a3a360c34d20191aa62b78a808d430f4c281469d8ed648b2347c34d22ad08463478e5d1cd208446ab468f8d1e36041038edc8d1f4d541028d768d13314c0fa820f1da51a0e0c1838a8cbb085c1068d5a8bcb22242f28205041207c475645e58bca07cc67146538c1e1ca2325d21300ed18561ea87608c2749b41af92788c0f0e9c7eb46038c522a8a2fdc54d09a203a46bd45f5840e07c41048d668bcb3a5c0fb8eda8b770ed42dd45e3989e454a2efcd8b1b1e11046d345dd855e075a2edc3a707e917361ea92668b834d8425889588b77313c8f245b98ef231422dac3e105250fde61683f68b671bb459345b18c8248ba2cec63f245d163635c84cc8a3b15a41da922f1876147229ec3b30c821d3229cc3b3239d0a960e582a51cad1476320879a8a371904935450f876a067a204c3a3081112861f092ae89270d7c0bd446b87c22e82207c395242110361cd8fbb10e91026163834d06010cae163834d079e0caa1fec3d324890e261ad924a870f1ac405843838ade17021bed0210b110dd62bc8512863f01c466e42f38dde1caa178c20903e23b0a039c0731dc50a362bc851484ff0f4c8b7426586b2414212fc57d04b715742c7422d87ba4aba0fec5251f1907e62208ede83a30e9486541cd845a375a0e3c35f0d7201da0a6c3dd0355044e1d183fa819732cc6b840739df2141c715406f8b42169c327404980f62a2a022cd971aa608246b9401f874e48d200cc39f0c4e151c3a140178542475200ac55b0cb5000600a8d010002414c00b86ed0002414c00b82f51982440c230845f1716085c68540178002414c40e80170ba6472c295853909fa197c8b480a506b60d74187401780021f4400b910308c2117c00c8cc5171e334c0fc40198002005c881845f08c21f4400c8b7b0402334c5b940198002005c881845f0fa2085c00f8726802f3304000801708be11843e880190bf2011410b8048808b00043e885f903f22e3a00cc001002e117c0e640178002414c1ba83830602040c3e880750032005c022901100ea085c00087d10bf201261008b72808b0dd41c18301020601d400b8b7b2022007e2fc820318d50066000905306ea0e0c180810300ea1f446608b8b0bde217200bccc5171e0c7c8084015808a005c00087d1003200542fc801f10e6012200ac019002a01142ff81cd0001007e64182011991006600a80190002174c2958539204e007a00ac0010ba601bc39b87352096344c02280010ba60064255916910c201bc39b87352096298440e91030bfe3024651847d20a600540398261092501ce5c28aad053e3e4c586406f895600048b4886114f60112025c6f51ef101260248c9504023192024c1fd042631aa022c019000201142318d0a808b0064000905322060114024810300e901261ba83830dda0c02022c0012206401400c85d30a72409c0a64019802e000400c804b008a012453889bf10e6348a024c0010fa233cc67888730bde32740fd8c72808b012c0008019002e011467988730bc9011602484ab0002011400085d314ca17fc037804b8002006400b85d317262e0c43980728093006400085d3009601245c1807394e201ca024c04b0032000402489bf193a084465d40498092012e00c80170002174c4398cf3199229c453289ef1a45006600b80010fa200644398b930096332443381ff1a46)) (q (ReplayFast.packedGroup 6 0x26fe63392b1026214644df908500b2149c008808113d1322e35484b106f909be13783dd255e321e4688c83837e22ca137c8d104de2fd60e0894c970705e40ba8027178109be95b87a904fe0f4c0598ac70a062e0c0df88bf115a22a413788ba9707231446488db11ae09be0ef82a10cb209bc3544b69a3a628c43094b258752192a579cba901060e2c0c8918315e616945924615855a199430a44158ad210523ccd2bf0ad2448439891f9189e1e648a980d3223d10be304842e95170ecc3208b830a7927be33489ef250e149416287070e0231fc95c8fea87b7191c15640a797ea2a2c5b480a707b531fe15693288bc74aac2f142538ad203ec373835d2662094c2874bb7816217843228c7c8ea3191c0588c7d0bc1105620a83df076a06143988c4f0ea24a8c91786dd0dc601bc3358bb709e6064416880ab0a1d1d461da92a30c8a1d4436e8c7e882b191c43d841518ff19ac383932898fb1c0433540f589ae03d263dc5f90e2d31de1ee821f0762319c0fe8ab517b2307465c8f9e83fb049c07681fc98eb16948834c738e4a1e3c39544e58e4a2bfc272872a98df276482b4c6b85623f52633c3b1201131961af8fc8908b41e44224c5786be4712629c6a918a33f2c43a4b6781362d9a3c4c2b323a5099615782648b3f1e242cf47bb8f7621d2624c1e90b5216843778d60988b414c2534249842e39c2120c24104920e2a339c6730ecd30fe07d8174987303e405085ae8ec715743b14bef874a2fba3a2c54d0daa1d1261ac559097a4332618d16b0f0a3e2a016c3ad005930b65ec8e5a98570b0c18a4c278566068209ccfdd103e417404e81391569308e61292cf228a0b4260bc3d5248914061638500982715bc3ba92529823497c0f3805b223d30360e5833b1cdd1a3e34790670d812dfe1ee933311a900b62ae918f1f1a00b45bf47d58c4e1f525bfc3d916fe02047d64c09a50222047e94c0587aa3fa228dc5690a35300e54291d2885f10bc23640f581ea39125fbc2af06b641425f7c2b5239107562fb81d497db173c20d443b8dda10220eac43b1fde01640ea4be98e16346429782cf210613cc332866125723fac2d642cf859e403a5f1c2cb09ee1b9c1ae92b90e1a1c92433cc4d09ee0ebc37385270a4a18e43178889055a0ddc36788670ebd2f7e2b086390c5e02be38680ae97b719844f74a5f8262297a5e3c3d30b022f1c13f4bd78266028a0d7c581027e06ba5c0c41317012f560358fd3014702740518010979f066c1b692ae80fb02040b98c3700f92f36216817a9797160413f83d31fa64a045e3c88103552f0e15a81a090ff04c407d895889b748b414d8fa481e7136c09d80f310fd2efe332885e89cf139c820885096cf30745b34bbd81fa066c81e90b106de027460c8c1d00220db461b81a6956b0f745ec81a68f3306841e983a7030a48bc91f8ab5048a0ae41c580d517b112761d383d30f31108e1da8569093a143c01a81250846172c5794b6787a62d9c8904bbb87fa0c825dcc4770b592ed67f98011083213ea5d9c6dd0cc519d60188674975f15643ce4bab886610d42d08005083d2e8e20f91be8ec70ec43db809b1f1a02843b14b9f8daa410a2f1cfd30156178a5ccc55b0b1d2e5e2ad879c912b15647fb43db88f23fca178c3db1129033617880cc971f2f640d74b8d9e56369c0ff8ed2970f2e1c7a284431ea92e1e22784491e61035e24880d720152e0e10f82b120312e0630784bf08e121b61da856923111a96352886d24b12dfe2be813903552dee24b8e9e96f30e449974b77876a4c125b9c621245d2af655e8d7d03ea399255ec1f303fe354a4fdc033216527a61d8819c93630b0c91349a3843e0a524c7c3771f8903a64d180e9131e03ac4d840e981ca03a44fd49a393d2268c0738abc96df17ac011913c8e8f0dbc3a386ce96db00dc1ff4b69951614dc7224b678a4a06aa5acc3cb1f512d5e94f8b571d9e07d46d14b57841e07dc6b44b558d6a48ba138c21d04e10dee1bd85350ec902d605a8eb31cde07d46c24b5183e63b4a59ccf2b1d6607dc73746898d12314c72a82031d252cbe2bc86f2965b151c8e6887496571dcc4c64b299fc64c72193d1ff102e1d7a191c32706460e2a593c0ab22a507f60fe81aa964b16ac3274b2388ca4452590c5d323952c662d0841e962b00ac029845700e10cbe38282cf065d153e2a780eb09d115862b086e515ba18e4317874f0e420dbc302904f0b592c06011907095ff1c9400e872a95ef13042c94af3876a4c5a4fec009000a052a0c9c0e1032521a64fe86e510d12b5e1a88ad69517157c54547a38aa61e8a1fec3a307f92bc60c38c5694c70cf487146a98ede1aa2530c35714c527062b08a60937f16044e049a9801226fa360c3cf0d8116fe2df89a88c6f18dc5b64aeb80023112574c00116dd2b8e0008c4880331dd400c4adf8bf22eea421d0e710852b665c88c6695af0f5c57548038ae6200a56ac3ad17ed2b4e1d0907485cb00041724ad180022de2567c35d23ad2b1e1ea8292958b30048584ac383be380a560c731229d2afe1ef838a956f0b0c92742e186720b0c1704ab5a6560ea42b4851b17512ac635586b7051d2ab61ab90ae954f1dac37f4aa5858643e22dcc5470b712a7e2b290d68eb715bc3ad450f8ad2143a54ec76915012a562a3876b1d492a4e31391ec9523) (ReplayFast.packedGroup 6 0x2444864c178ed24b123ccc4b70f31101e3bb84068d331a646894b1d873233f217cc2f919092c5e1ac8c3e882b27bc20a46158b4e1852138c29d04e1299e1e38a6695172c7458b4a37877e28da1c8cc4715150b3e38282ce84ab0e8c60b40039f92087c1e882af00060e9412a436787220d9a00bc3cb002d20963bb882494cf047c53347538aae1d4a421c18510850ef61de83c11249167e0e181bb1331101e31291ac880b101c202859e97bf2f7c56e44db872a136a6b3c39f053a214a626c1e719b92c9e7e983b50ad231348728105164d2a660df89f4952f2a5c3128a989ac325d448c865912f1356e32c8b0c95732ae40e1894b12aa255c98088fc957322f445f88a7260222c2287c9630c56240a0edc2cb0dd616b2019c1db006600bc28749f79cce27dc55c4961964e3f4a4afc9610ed6257a6a9c9790ed625da65ec3c71aa5050692f814098ab083c7304141828232f462a4d5387962442173c6cb05cd1c4e3899126842b262c258896c840f08541038e929a9f07a48ff85ef0d792b4632e8da684ab2b4412a4d478a4a425a524c5270a4a14524dac9b50372292262ac14118aa06ba6a1c221011534c6015802709f534be027805323bd34b683285149a0f126412c40cd819a396474e81f71de1145e6938516971b1cac2338b5108dd2d063b58b40957b2af4683820b03fe393255ecabd1d551e06386878096a300ac9934b3996722d44100820d1ca909265c682491b0a080c7594d299d0234a410681f31d8134a678b81f71d5102de05b8f2496a32d447494d27a2be144a68ec5250a62129a68dc5a519a316a43084c71843e3344038802918e134668ac85189a2f3ba46898f5f0d0e3d92689c6810d263d82179c6c305e5341e55e8d6482ab383c6c881551c69340629387a51ff2144a552c221154933fe4bb8779129927de1cd839913ed33f616180e522b933e65df8bdb0b5933de4a6877b12e92c7658e877b0ee61de45b04b4f8ef22d3a58fcb0d0ede2c4258ecb1d0ed61dbc58d4b1d963a1dd458f4cf589a602ea679c58102622e1a678c6eb0c161caa673c8b319cb019c4ad4ce387760ef44884939a11e40b2256c939095a24ea66fc4d30a2601748494a3787820eec51b4cdb85ea2aea66ac5490a862812669c5170a2604d48774ccda42a32a63868ca899931bbc390467b9ec619ec7b34cc58036234c45a80e5125d33064ba84b112c52afe399821f157d32fe1a2833f124d055e0ab8f2499770b442d481ec997325d432c891894c33a6484a8a60996b253c4aa887512511e9629387a49967187c2d64c45a3c6311238ac7150e2616b2083c479020d32be859905308d909261248b8c85ef1c8417b8728990b00046424a9b87820f2c54d4b8f8c1218342d64b8787ba2e3a3e1d0530f8613e22efcb870bbd32b61cd87409953134c81880af082e3daa647c135191d2bf61cd91f695672c0c57e88751565329e1bc8ca520a904ee2c083dd1f3e06ac09d8bd89947221c43a8b06993b1c6c9514c9b86b21b5c37384f723a609346034105820a326c137c1b511a104fe0ef901e820b0414137813f23624b62137c13f18ca09ba64dc10511d532660dd894c97a319a45e84c8f8256004209fc10504de04fc6478c9918a61dbc5638d7e9933146c0e88d7f0ed6325645e81b911e5323e09f826f23ba2b1c90d8c8a98a723c40dc88ba9873237c0dc88a8827f041409f8c0991d62d760dc88b293d322c40dc88e890c722ac2e0c1b911c104fe1378c39027e17022edc4b112e9170613782ed1f1e2b1c8ee921b0b82260448d8c9512fd1706082826f158e477490d93251f1e170448b8923121e24842588b2c8b8309bc1af8959020a0bb456391dd2436176c9928c391f1e25d45ae89e910c617025aec89d111e496c4c68875126927a64118b5c90c7218c04d82dc92b304ac076817490c730e42d789e901da14a416e822110c5176e47688df11c223d44788c5311e50b9e82a838a85bb0044216928a84df04144a681c5837623aa09fc0fb038a495404d8011026a2562082c1870b024adc13783b11f1e0b741ee821f1f3e06ac05e8c09027e0284082819713d200cc295825504ba0e2c158919923050b7613783b105ba2f2c1e985db07f2140c17383211917304c4c687751315304e3b5876f1311176e2ed8ac712f1176e5e58977191e16041e98f8f093a2f2c59d92b71786322c1ad85db052e24644b183cb12ea19646094c8b9916246c64ac965125e25f41cd92c10d51322e2b78c97192a322c4874c97927626fc4954c8b8ade32546458930992b26fc59684b11285323e3d488b285cf16041e981ab027632940c3810520aa30047ed85af0a560b9a16ec2dd188325345c1c1c311652a9604d808b0a5227a24dfc33d15490b7613792b709424ac492f89bf05ba161c5c1871b25462cae1f387e98ef22caa1f3cc4112ad0b761378bcf137e1bc463392b1256e497c43f92af07720de4250894d192a026c062924d009a30dc19b871d0e3603849518c8f07ce1fa416e829f12490b762b78759112e17d416e47e9853e243a16ec7e905ba0b0c49e4c9587623f4c647829723e5323e6478947124a260449a8fb11319323e2b78759113e1e54496838f251931063b58b0e9707319c95881310b0231040bc924d170603b4008808113d2149c28a910d08b63d5c78a82011d7d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f40df88d70eea28225edcbdb0fc62fbc96c83d523ce25825fcc775161d2fbe1f3853d0372314c3ba88f297b70f9c29e8d8b1afd2f2e41b850a89e70e8c8e143e787ce222496c83e70b0a1ff432d81b90b0a1ff40e888dd003e237c0d0897111e60954279862b10c6238c08f8bee90570b0c41544f38e1613cc1aa91950d5e1ca2576c36f17ba0cb2539c3d50e16470c1aa8aec87cf0f9c5e58bdb14e6309c29e4bf7823e1bd44374bef843a0b0c1cb81cb10560a6496687f294e714f40d083a707fa470c4b885e315b22684539811f0ada1dac37a893312fe299c7ef886e94e724d44c6890d14e6260256cc3a707a6158c9548ba715b2069a23fc88508fe222a5edc3e7179614f40dc85e313892f2e1f387e3153206845e583a923f20ff4088920b037e1b6c8e188c311b625c466288c7119233a465e872f072e072c53382c3043a2ff491e4bcb8a7a2a460df8d8e8ccb0ebc37384f706a20b1c68145db9a5a13da1f3c5db037e1a841f385b111950f9e29e85db0d420f9a323c6d522c5176e2c285db0c8248bc3fe45db8a7a06e44e2453d8386176a29ccbdb0a7214f4292864707b61b743af86650b5926f62c183e117f244b2444c6311729176e6bd894d0bb62eec6be46c9823e0474471465ba45e15a432d85c90c2a4a82341c58307c2329484d912d030e1ccc1d486c910e2021c341482b878620aa31ac3ab0dce13dc32386351111176e0e1894d0bb625e2415c3431521176e6be85db0372178c7e9809b0f3223aa2edc5db034225c441583fd034225c44de8b27874e470c49e49bd8dfe298c44b88f925ca24ca2edc1a112e220ac2b78545178626f42ed858917ee2c9a5a4c6f524392c9e4238f970dfe2a2c1a691c4937b06844b8882b178615bc2a285db0b1246c44238f97137a248c3548988937b212444388471f2e26f449090f5121d2a2e57386a9122120ae0dc83a70ade23cc54592db11ba2214446882b0c563e5c3ec84b10dfe23c447183cf164e218c1a683f8964f0e7c2fd8b2711da0acc9548c39011a4a52545c545037215bc5458589096223c415a8b272372218a593c3a714c647244714a8b908e3e5c37f88e306aa2fbc7e488f10d5230e24dec6a912e926ee1d491c2880b0abc8e440d181a2101211cc2a7047126be37f8ada8ac32b742b086390c5e2aaa4d6c56d1691068609d8962828306fc467413b827630240a081a1137616d44d6877b0ede26ba4d6c9bd0ee626b24ddc13b0282068456389b70ede26ea0d0c585181204ec0a081a115162c9c4574a8b8b6a2a2a0d0cc09028204ec56381a117962f464bc876f037e235a0d0cac70282322c09d414182822f440d089bb0342310409d8773135531060d0813b02821b6c5e88d9c8343041409d814117a206844578c278bc62caa55cc7731299068609d814117a2302415981a1037e1b6c6c7413b916604ec56381c3129904ee0e18c09028206fc09d8cc1129a309c468413b9812050409d81bf020a161455c84cb11a24afc609c6510b6e3d9a55ccc09028204ec0828c13257e309c55c4c13837e161418788c311b61b6c2b7882b11b12d662658f66933335ec4cc4a5b854e072c72e4a538b96173c99e4a198396481226cc4d9201d273647a877311c9272647a876f11e1271647a876b11e526ce47e8773121926864a3876b1289265e50c862b14b525868fc86d712c126469918954900b230404888dc8e47221c34e449d839637fa0a0cc41158e050213fc27f132e06d44c8427f837e06e44e2414184fe05044b6427f828231044f489b3256e16040df88cf179612744b589650ed60ff464b414184fe249413f8141188230e44d08d77020a15bc391892111ee2f2c3b7882b124509fe0a08c41100a272413f80b31376041445d86a911361f7c13888a6939320144dd88050282344c2b788050282041445389cd18a5201662089c9028220145e58c8b188205044e4880514a62f2c082898d131608544868d611acd294e5e58c130ade2f2c08285b712ea12c400b480596b2294a246c545104620142464a538372294a5acc14116b2362e3b78c5296b315bc0dc8141020a314c4e688dc9393050462089c9137631040a089c916b2344e3b788ba96b315bc08288a7139a22ea4e4c1bf0372272413f80b3020a235c46188db0cb21dbc10e829d0ade2d624e6c4b10c0527262a289c9139a12c4354876f0ade0df20a0cc410282344c4d08ce9179606e45104d138282310467489a10372237c49289230b024adc24e876b1222246c4df83fd121d33a64548723837e231235ac08d0b5d0506620858519d20ea48fc86b5238604142f187fd015a0f4c13f814124163fa439188a71a26161c4558c8126261ae46b74723822206fc46188c7198a1c8c4644ce99b1633a46cec8bd0ed622fa674cd8b188230241fe92b7020a33a445e88a70e5a08741cf922d117e22b445588a3110a0f2c161817f0ff1363e46d876b11b1362e6208c09020a33a46bec1bf11a135ee0dc88ea9a27228c45680911a2535de2588920941f18a45074b618c562d82391c1df039637da35ac6e7059613dc1ad91b925721ad438687229aeb08748d54d7187961cbc95d4ce9874e0f4c2c08ce9093a335c83583fd035641bc0cb4d6d931a48b44864a1b8c4a18a450d4d2d86ee340a689c1df1b8133f66968512990b4bcc4624c3f91b6) (ReplayFast.packedGroup 6 0x94e0508253161a06ec5274253923202844a68b490376094c22e82a30b0a041415d84cb0ca216dc77542538546094c0e089c688bb12c451f425383420d74373845d0192161412982bb099633046b08eec96934b6487392ac95530e8c1ae80fb24ce16bc1bb8d2093cb248c8fc891a90b3244c3b989248c0f3ebc29580fb030a0d641d183cf058e181c120885893a3237c0da88c4939f03bc0bd453d989e34ac29e4665988e19922ccc599065522ae4e782a913c921fe37f8910855b160c0c382ac8143028449642e7830e319c1d881fd0cee32946928ca705ce065c1c587672306169414490c48d9b3074391817885a31b3416842238e66061c5be822318451c8e646911e8e0b179488e8cb68d4722ac0df88c68d3b015c1b240b5816a464c12442c9853a0b22050c0a107fa25322d5c5ab034119ce3548a068b73235c46c8019118516ae2b39121178e0672156c5650559137619f84da88d709fc4d242c98ade196431486a284e71c8c44b4221844239d20e4c02520e502860508b83039224b211ac6f50dfe467c53e41c9a506445a050c9191706072449681c106ba028446841c9839224b2044d09b024e44b425085830e66061c2b38bbd08d602242a084dd0b4a16a42d58701051219ca0e4cb8307ca0d740e4911721ce49547d789490a4a300492a808d21ce0ddc1f08a79131a243497c896d0da20b220e4cb8306ba0704139870512e2445c07d92551f5e0234292867703923ebc292867712e225dc49e89030d3a3f2c55341c9a5a625ac97489011276087455388971fc2221c11a81c90b711c1643f88d084e7070487388d08353278437f89d082e31c1413940a181f6495455480a10136149460e81a9208e05c2203d1cd080d2d060e188aa967b38cc8ff8e2485b7381416b82db1cba4a647814087830e1ccc1f080b10bc244b4043909a863315dc09086f5063112a616183c30f0e12a239fc55f176918ce8408632846f1cfc11b44a38946404c20b8bb8966b2cf459a8d5881bf0dbc06f4b3f801200140a74087810e45fa59bc73b166e2cf659e81f7041e35aa59eced103ea369259bd365166b394c1018e9096632cc459a820d03e63b3a59ace8f04023942598cf271cd207dc757421796622cd410082171ad12cd676781ff1b452cce5998b35041608346d14b359b02083c7934b339cd23a3c10b8d5696633c9c6c082031d5d2c7e76b8d90960b00d420f4ad99b323db41018ec48ec3072c50b475fa18a2f8437746cf8d761c7c38e86050c161d843af837706f214bc29886cf1965058e78f8e1502c6366a1bdca99233e48c208bc52d0a6a045c1bd4ac993fa41fa136c1df04d9016e02d8178953315cc5fb478d83221e32547c35718510b3616680f123f502be3178639257202bc26c4a4386b6176e1d486d70dce176a43ec87d02ca056c6a5487d9b06056471947ed86ae21f23dac4d10c691d362698914855b17840588701151e0ab463c4633902a490425342ad8c8a43943728add06de0db48118633055a16b43b085e90e4100ce1da8569246e00ca1b5d1a701d61ed218ac2c30e5e42e41b587570fea0c52170c2e1043a0a6c3f687d916e608ea1ecc3d918510da67c8874c84db15dc1e581210dea48c488d889b06d209b2405c3c1101529061618339249d28be0988178945719641518f0693d70fbc4f549e993d23c124f9c777235a0aac19f8fba93d70fb476e49e987d23cb24dcc2c71cf912be2578c3281df03bc07f8010936f03848de49618c56258491649b5994248b24b0cb6b1119188e2be909b07c21be42da86228e0f19a41628707175913f62ab84fc90df0dc41128ba8907321bc21947e190721f82437c86b0ea317cc84a828e8be302348c845e3937226ac3bb89b689ef1c2436c44058aa2101a13fc31b04fe14f40a08bbb0be108e6313801920f208e20a0c31b166e0c6c0a0827f8386252a0a0c1410bc60c6c0d0827f07a610145988751037e27cc50083fd0ede13da3a8d23f12c109fe2f1831b034210143a8827f0ede06e4522427f8ade0c6c0dc89b504fd1d460dc8a42880b26ec0a0c31b0386252c18d85e30ea215bc0d0840502822cc449d86ff14c6047c37a889912561e445ad886f12c9101618d8b3513d20c6c2f18141074e1d442b7854713d633042c48849110e0064202890093d7151c2b78917153a22744118cc10b1127a618d85e3166526d651786ff14c6047c37a889914561e445ad886f14811d463b78b408c6b1bfc08f8b488bc7178c18d896c8bc718d429e831b0ed6178c4b546358c6a14f42f1c5b10bc518d60e1831b0c6a2c145a289b515920ff43a849b583420c6c59f85fb167a14f40d08751178648ec56c4751863626d231ac53d063618d457d83fd13d118d618d81a112e224ac531893b2476252a2f8c31b13d114f618d814089ef298c4f543e785f2089400843af89ee1b9c1d78c4706b634b436b431b838614f41f38bdb063617c431a8ccb163d18d618d853d17f20f9c18d8b0c8be32a6418dcbdb030e0f9c1e98bef0e620ea42f891c5247e48bc95192811fa64afc2e4906b0c9e069c30c838b063606422f8c1a117de2f445ed83e70d060f6e05885e10be2160c1d4873107a6061c62e863507b61d448508223184a4cf48a392ce97a30f9c5e8853c97fb236c3b788d697df2f6c1f3853d17de2eec6454bef87ce)) (q (ReplayFast.packedGroup 6 0x36c1c1889d113e208c3ca858907e212cc19b8bd526190e0e1c18a8b0de20d5c34e833083fb40f406f8127185a307206fc3dd156a06ac07681fd0a5e037a1b2d28101c20d921c9c89709ea0d9627486d1254509ce13986fe85930aa44be401992de23445fa87a912e2134400c80a101d62154239401991a200645fa87a912e215b425b878919820b2414d42ad8f5225c2138c0bd13d9036e19c880a8033335405e88d102fe070400c8bff01b62414497894f127e0e7425b82c312fe1cb45ff893f225a02cc8e980b1052e432432b80611235036e4688019094225c42b6909b024e04645ff912d0b0607040bf80bd09a209c406d92870142335c2f080eb022a1bc442a8c1b0a16242c4a28923106e0b0c1e1878684e312844b8909b024e02f413884b709a20d9414dc0bd125909c64b884d1125203ac42a8955176e0ab200cc96f00322344138829b0f5225c43c480a109a20d96075834f90aa25da14dc1c102fe02f409e8cb511fa24a41c989550e5e2214075885509a225c495b822d126e2a6c6ba891284e30704995894c803325bc4688271017a07044a6829b09561ea44b884d107a625dc00c812f09ba18843d0888b106624b436a854e85371ea44b880bd0ada1624424888705360b265968976853724cc498880d11f109c646884b717e9036e1f0909b0b061ccc0c385650c622a7c5f380da84d70f0c135423f85363ec20d4cd71192503ce503827113ad03461c78aa114160344079928f113d03ce33989e281a30a7c45540bf916a06e447640bd81a202f405f827f116502fe4578b5b05a6005c96c8843081203cc11f856b0b06003405f836512e22ad408c81a91356255c49b87b5129d06a60e188b5059222fa07fc1a913b503be25d861e817b02f423a90e724aa3ebc292835d05a602841ee85db1f3d02f61ae80d105a64ab40508bf1017a167c896933501fe0c0c0148692817b034416992ad01420f74957834f027a25c41ae83e70dfe1bd444c87910a7a29f408c81a7017a02fc077453d929e07044694501a17a427423644dd8356137429e43e7926e0704464413d91b607044ab40d184aa0b4c06880170a020e8c36985ab07ce25c45ad813d116625e44b787b5127904f61ad818707a20e8c1638d4d15ae26a409e46d381a2321a280c0d1108a2662068c3a305a60d64068847507a602849578fc72092140412a80188bb742443494019920625d44b88019110a3e5c291c97909171bfc49e4475908a23aa068c0d108e712dc4bb40d1908a0d642ed88f2808f0484268872d0ae2060425886250b12123429188471092223c23a84731f3220d43ff8b4b2076069453e8509095e122c1b186d30f161bdc02380d0908b32640dc884511651fa628287e8908b2aa4137422987aa21c41ac82290fc508d60908234860303ec1d68185058e0f5c20383008fd30d7407d85af21ce3ee405589b9029e2c5a3c9ca97150d19762a3854913bd082e1058ad11b09082e10590591cdd082e105865d1d251dfe0f6828e8dcf495487380ab1f72053a370c2bf1a65167e370859e8d2702f405f89ce869f0b1c097834f199e4acc05e80ef81de05d2343cf9f044a41a2256c9790dfe12b2335cf251d1a08340f98f73101e3b3222ec45d0dcd18d67f18c630bf2146230cd045254d180e15582a711f910262b3865515a90f9e2b789ac827b0e8c1ee8187058e04f420482ff1fe20f9a2cfc6eb0cd602c2223c4471e9515166cf8d490a0e363229ec1a7035641cc3fd44dd8ff600c46a344079a9a2b5a103c253040e32c2129ceff18aa35e20d7cc61035e1a043438f6c835f3dd43498f6e8343089473a40f387ba03cc11f8bd91cb606ba00bc0170142094c12a83a3034214143f18d7f189e2d6c45e88b50ed6470c1e4c8b7059308d4456425383424b5c0d0859f132908f63bc84b1080d06862c287fd25b209541d1853d037215b45ad88f511da271426891c30c6a238a0c9c5a50b421c5a09dc6190c99005e4b881a11232028426e8017032606d423e813b24fa04143bf823d1552363a11ec1b511a21dfc23e813b01f6495404683a308fa04ec1ac927d036a0414129872f079206044bb823d1205094e1e4818111b6243407d9255043a0234422419388fa04ec93e83590a8a0e8c48c80a1020a1dfc3f488f311ea1cb41e5876b118205fc1d088dd25b608740488193111d005e30181b50792060423e813b06b20e8c0828ac705924a0c07d92551916023400b898b13122424397823c802f322c082847d0b6e15c4258879304a6005c486479392162a8c4c642c997fa235c46182c911b508f610e823c83271e4c0c9823c8c07041456389c911e212c499288dd0c0623d24b0c90b0ed6243211ec23d245921164c68d6d0e5a08f61cf862b04791fa6082847d155204ea3bfc47d17c604ea26ec1a109ba1dfc0da87e9119e041455447e9a1ce09ba3bfcb5d09bb028447542cba2b616b2129c21d053a211400c41a1834225c211ec885111a1fe43ec82c1181608f20d0c2cb04a6246405081a117c6076c4a687e9129a271c0dd810503422f8c4b08aad03821dfc4e584dd13852586082925511e623740468960938f2bec0dd8a3e84d7087414c826a8cc30d4487942cb81422d220edc2cb0e122efc42f866103b616b430587208dcf2d3c586445d8eea1dec587425384a6028452681bb1611) (ReplayFast.packedGroup 6 0x182c20b863b0baa465c27f40f196020a22053c0ff005e03c405e80a7076e426c1f08733030e03645fd40ff805e03c40ea80a70b064a1c05e83b7005e0f842c187330032161484d855f030e04b409380d900fa35341c58537044a3fcc60e841909fe1c646ef8aef093e009492840f18bc200ba06dc12f20d9029e01790d3003101f62af854108f21cfa017c02f055a01f400c802f12e22f3c05392ef017a27dc2c0813121261bc44bc856f255e0ee44bb8759112e221c2878742814f0064017897100fa16145ef89c10996330408080f119e60aec9858eee80fb006401789710abe061c2c0813109a614548498ccd0e6e11dc286402f92f20064053819b06de30641b680fd21620bb405e802f11f223f4129807d035223ea017c97901fe029c06d802e80fb01f40d340db803248ac4a4819b06da03f485882ed017a094c09d81a101b604fc297893d035606a6161833914d906864a58991194224da06dd0b101fa420430782531f72066c1b78c19197e036c040909120d601f496380310a021a2206dc19b06e20e341b682ed24563e7c0d3852f10ee1b4406d82971a6a4b4206dc3c101b6103c4a2413f81fa158c43b84fb0dd22e6a09dc92b126609cc49340ff80322ef4053c90312f223440bf80a7015a00bc05e911901fe02446ec40ff92560f4c1af91d30566330c07f836f151d03fe49d81a9122d03460e08928814f240c0179119014e12ac05e91d30566028496580b583963a32053c0bd005e446405a932b07a60d7c8e982b3198602841b78c2911a205fc06880a1003248942af80bd0b0a2f9c2458633112e221c3d08ea50c421b44053872b0b1a3c62068c9450352248a05ac93507a60d7c8e982b3198624941b78c29128e304409f402f816a00bc4ba8019245616dc328858512c612c45ac40b5805e33042c284cb22320f4c9368651015a16dc2f38dd2812f30fc4b6402f80322ef401792b3016a19dc298852f06a604bc1e980190abe1614936828502f20d3c839804d15de4b0c32685a7012d00be017893c816b00bc46881c1126e04bc00c858506ae0a141a783e6812f0ae40f587ae805f00bc8e982b90b0a0064017835f050a0f4c1848505069e04b40938bd91f3e14bc04b86df01fe0f4c2c2801906be0a141a7812717b23e7c297812d061202f439480d10c1239140f68169016903fe56f8716812f0d7c00c8f6b08261392017c097005e4c2c15d80c91e0e070409e80f39ab6244a068c585099a12cc7ae409780321614138809713c603441e9926d06be2f9c50582850dfe225c44d88870fbe03cc09d911f0da203fc60e413b8276197465689de82772a5450440f3816603ca07fc55f0b0a3e7c29784f90592105c577813b1ce9034618480d113e9025e00c83090a0a1614017835f050a0d3c04b83dd0b0a0064017835f050a0d3c0938bd91f3e14bc60e81a124da09c4184850505b20b2407f865d13be1b4457e8896869f2ad40788174812f0f740968127012e2f647cf852f069d0b662c28019005e0d7c14283dd04e202f40bc8127183a2f640d08f9f0a5e0b2494c8c0c8593046416180bd1ed62054209849909663a047ad82d9216e236a142c007000a040420c9337258e13340128de0805f006418480bd05921b941db802f050a2ad400680f109ae05cc1a7ce4500e10a161ee8187024e30745ec86c70d0d00be05e80190dca0edc37486df07ba157c0c38585000e0024002810108321cfc3638cd90a5e14dc6a6838b1f3e1934142849f185e13340178025171e1a22164c0190612141414182c9069e2ad407884d721b90d3e1ee8127012e2f6486e852f1f3d0b2600c828305922ad407881728593006414183dd061204b40938c1d17b2089437042838202106427f423f86761d7206fc38f01b500661a7801901be022411f8bff05920d945dd896515ca246c583833905050d966658b4685930d3c00c80df1996022411f8bff16762eec318897f12ca2b94583839b07760ce4482862b0592483a1a7c23f017a2b2a141cb0709b62a2211fc01901be2eec5ff8283199602844a6891912ee240c11f893c8507006406f84a112e215b42a18089213604648968ccb177618c46608589108e20d453e86f10ece0a0c6608585099619442b6829b129a16dc5968eeb12160aa44c4408983fa022206fc0df12dd06760fe83dd030e1cc4940856923c20ed40768ba9044a0e2c36392a281bf25e40ce80df06ca0d3c4b8801925624abc1b68ba70a4e4adc3d48a9b014215bc84286f10eb2225c443887512ed0d9600c819d16ee4ac44b892b3250203844bc84d10a860e4c24540df92f2037c1168971069f134414d897710ea215444280e11f2e1bfc49e825386ae46ea06fc019045a25c4268819d12f215bc2a19281257e108c8f0836501be20bc27a811902d23e5c41a88490a12162421284ab08d212b20cec019017a159c0fe834f25624abc8a2836d033a028c0268059255e0db409887a9145e146438e82b725a24ad4129434f870600644b884d103fa028420480e1069d10260fe903d0ace444c7c6809d06da30740d38c37193d0f9e064930b057635847834383803240f44bc92811fa603b404e80a3183a0e0c4b892b1009a01645178c9d0a310e0e1c184b712990e0e0fe80a1071e0f041f2903d1fa6027460e928101da028c05e80330ade150c2ce930b0576))) (q (q (ReplayFast.packedGroup 6 0x1820d3d1e7057102be0578775044209442e68f8f23ce25ac0d388bc84a302bc3ba83d5032d0886057877507aa01240cb83a70b9a0fec15c84151929065e3f1926d04e5051e02781468233072c48240af92ea0126057863118ba2f94144860b0092160c1ea82d30b0e07444448ba123a60d7c003838703a634a2057c04907aa02bc32d926d0fc502be0cb8049158e25c40e883d511e602bc1d385cd003e470c0a48c6d023102be1cd804903a2237411087e31182474c0bf82b3015e237c1db88e2832f01240e881810372065c1d385cd003e470c45688bd114e10244544197836a0604024822103a21f8c139807923a60e6c15980af118a0edc46441958396237209dc8ed11ba238c474840f1181046647988e311be229446e839b03be047c60f83b6815f1c2c1aa83d514e62bb48e14049929a012409d863117d2338c057897110d214e46658195038204620cac63125a104ee02489ef0a722fa448c81bb0276238c95680dba5461b4417040498092222402492d88113100c1b24049809225340dd819501120e0a024c0db009225340cac77903822362093c33b1855036e62e8c990725012616980db009224dc3bc81bb11e501262c2858705a60cec0cb826117d60f7c1628669250e19b429281990276072c74084c7087a21bc3838e65024e3f8c5d881ed1f72378c7438db5009239e2093c2c50e361c7494385310e0219a45f582610eaa065409384c70d6e11d41284199a102465c0cc44759ade1754035913884a319b40778c7e824f3d5c35d81f7024d065633c8ebf1d863b1c26386b70bb210f40ca8ec4832f0cec1698475032e094419d847d1db109460ef82b71fea3124755419788ea0b4c0cb81df05a6094423e8e9d03d2181424a447d87de2532128d2d104a23a7223ac8df0376244a128c1e918b6353a0cbc2b70b0a161c0638aa504a206ec4a581971225094615b80c7154a16142c388e911be065e0ef81970c0a1ae40f48ebe832f094463383b108ea0ddc24a847d14ee092c829819702de2b646df84891d6912567fa81e9102e16a42d08cc888fb3afc2638d6f085a05bc96e8f8c88eb319c1d88c6d08ea0ec40c2824b048207640cb85a50b3511d675f86b10eca35bc29287d084a30ec4921816b02da065c128824b1ade1abc35c86ce81b70614399863105120f8484d912d17ca169430589bd01b6335c1c583b1056e4b440e9870522463bc46b9820f1cb111a6450887885bf0b0c10e81cb03be0cec62182de881f0e5c1b5c1cb06d508de1f1878c82030e5c08040af977e0a4c1bb836d046e02bc92b8cf888130e6c1db43f58a5e1d1a1dbc299076d0f9e10e87ac876f072c10e872d07860b0c19d92470e760b7a1b5c2c306760daa08cc5e1016244b484d86f10cae02cc08c8a0513ae278c53e87e120ed0ece4e981cb13cd0e4e51d83838ef229421b9c141133a0dca170c38f1fa64a0404680e105c10dce4cd81a714890d9636a84e6827f04fc85840f181e227821a7c0bd13490c6e1798cd10ddd0b8e5128a27080a287a16cc3ab159d0b463848cd310bd0b361c7829f244108fe161823e847b154411e42c98ee228aa14dc54d13610a1625b868284ff0e9c2d5424180020902137c54d0c8d045e1b98116846f1c0c26c42218b42185200bc2d3002d037606e82d0813f027c110414182a20502117c15104fd069e23e831a81af125406b4129876644aa05ac5251a0102763b4921880f301e446e4019850a06d400c812905da234203ec42d1f4e004200cc019120501e60da88c2803325bc05a801902524ce411780bd06be183c17985d11e4a3dcc1068e8c80330064137822f016a01f4094835f0ae206041d380bd053608dc03c897112b2027432885b7256a4d6a03cc54309a2215c59680e1034e01e2156c96d153a245a11bc12906be0a6c11b897112b202741d380bd256a258c258835f12b202742c28a18846f0ab442b407d845e25da00cc22f04de0064094823700f9027681e8fdd013a0b7211bc5cd06be0e9c47988f1264a23d436a88750c4e22144458f970fd62a0446f8237055b038435a823884df09bc142c01911d508de1e8839f07ea0a5c0e582e3046d08be05a8129045e0a14152d22f26560d7c329860f2542474c2fb86b717190a16142822e844b4cac529841a816b04a405e80b5074e499c1e792b506be089203cc07912d102d6094835f003202f44ad825315fe45cc05a428582524cac05683a906be006405e82532386482c0e58e6f1b720cec4648091127509ce47981b511b108c647881b511ad08be3098128839b073496f8231045d073674281cd1de5094e12988e084e3465c88e817a84a706d446342258cd6269a0eac35f02f1069e91688850e5a1f3c0d341a981d6215a080c21d053204020d3cb9f245906863138b44827723f40dd88dc825b126427d4129929a00640e24127a4823a02080c2c3067647d207fc129059903c60e589f0814f0d14152407d803202f4516402f85b63b7200cc02f0032029c03e85e106be03c203ec0a700fa12dc2c284cb1982304a053c02f07c2160c00c80a7158a4462053c02f00fa161431884cb19823d7203ec02f014e006405e8585030e1ccc2c183e1194a426c093807d09aa14dc1af80ff044e417c58087ab18022bba053c019005e160c1f0810114be029a080d0b103fa300207fc2890dd2) (ReplayFast.packedGroup 6 0x3fd408289710ada151c258897d11e213440c08235017e036a023c03b003225348ee803b00323e3c024810512e215b42a38045008e25a41be82ac808f00ec00c8ff5129a012408289710ada011404f8919008e25f44c088ed125e189460b86590796181c8ea8363127e0c6413187be808f012401d80191fea027c48c894d020a25c42b685470b12211c7cb8047153a02bc0a540478076012400c810512e225342a38045131623d449a860724aa011c094409f8076006408289710ada01141cd809f12fa260460b891a817f1cb443a86d508fd01e601d8c770031012609d88d112ee01144a6813900f202fc0248140817f04e4459407991d602fc4b88105037201e205fc1390076059c7c780bd137605ac0dc88ad046a47e405f416b807623844528a6311c5059e282803b045e47e44dd83c91169052e01d86ff151504ee022898d11b6255c09c88bf028206e402488f4827300ec90d8018825301144a341178222229c662849c820347e44bb40f5874e04e206cc03b18ca0062068ca63164d021e3d4827e810716c44bb406192f2011601d8585008a034404380bd010618c4030840b24aa4b62041c08301420362068c0830e6600ec04380bd01a2061c2c183e10142426c89681ad181e3ed45ec810502960d742cf81ce81a300ec04380bd008a1614082840b25b225c47c7928301a215b40dd88e911e608f447840d18b0a102c01d80bd25b2495404d808d020a25c42b692831f1e0eac07a8b3b01f6254c4aa894f129618942588589091a0d74424888f0ffe1cf425786d112b626a45e640878106011401d80d1010e040400c8b41010601144944101810602847c78c7708d5021e0418045010d034606888c6810f24a40dd88e08107020c88b8086813f15b401d8b2c8103027c04091348107021c06c8083170503d60cd92d881b30714043c0451299020e1f0858305a61ccc01d801918ee0b9a030c21f07be19a46354045808a46c4041803b003202f40308bbb0d45020e030803b017a170401d8019069d018602291b100760064030912d2136160c1698045158e317411390c900ee27f438e883f03a6081a030c045007601848d88019082a1f8a030c0610106054411781b918a61f8c7ee88f31f1e023411c88dc808b021c05080f500c208a4602804504a5021e07a83d5022e0ea4169808701ea301439c806107aa069c0cb40878bc221c4602909b225a021c06c871b1582091499e40f5820202842c1808302a2005c03083d5158e2eec62e82271f3625c467486f1037e23241e1811f062e1fcc44385b9074a03d2080cd7b010503d62c182228107020c4594047811a011a06dcae7015f181c4984083a3d601e601d8019116501860e88083158e25c41d3806100f20c84057822f0ace067c8e185c1029200ec0dc819511c6047c71140af80c222ca041c08300c22222041c0610fc501e601d81d10179018601d81d1003100ee04180af00f2018401d8c4f062902be03c8d528107018467b403b80c200ec4948773126901e6030808310ce33fa030c061010602bc03c80db1a5603d41fe837281eb02bc0418c9b015e290c04140db810601840578c4f00f206d45fe40af80c2322c03cc2550105018603083af010501866a9806100f249f400f8016810700ec49640618106018401d88628107173403cc061007609541294061807618c40504049a3f219543cc404594620ae201dc049007625e43b789748077012403c80610076003c595403b80f203d4950860505a64afc2d8922f252616745bb8fd3250201842c380491366020c0ce8667139a06ec0e589571d021adc55881e50bf202bc19d8e6d02de05ac8cd803b0089020e03c80f50b62012403089b3254218147e992810a3a020c917862f25461b8c2ce8b77076a1cc40c2885902024acc05780db1299040611083e3206d03d60248b2b00c301e40808061001f003c28e406180f20e9c02481012386007c2c382d31b3a01844d0814103720d240ef8567103e27147c6827f182203844b8811f10561fdc3d8816700ce257c07a84bf20de389a080c079074e007c169819b2316474c1af91dd18ae4ad4080851d257e0a945aa800b00e23132080c04905a601844d08c49138a077c19d8c690202258203cc049062a01241b28141027601e42c287fd0d42229a03cc13b058a0b4c09484b700f104ee1cb804906ca0504162813b1162228c4dd91f9115a0dac45a413b872e08ac16283a90db60d94169918b23f2474c1af84b724160a5c09d81cb036a23141f388c886cb0b14024932b062b2ae409e42c580922cac024831523ba0b144b0431595223672162d1d3052e0acc024835f072e01846c7821d02fe06d44e283d319860dbc54789a107860edc19d831513190a261ab8ae0850b32ec1c5410785e6064c39440f58c1e12fc5c0841301ea119c02980a32052041c8534129856a140c1bc8128833f42048cb819e801f003c2dd422186ae2aac39440af928e1dcc49b4061924a1dac4914049815e0124030877b037607044788ccb11ad0186030894c815f0184024845c80c3012456380af00c20f6c1424061815e2eec0248221015e02c462e912d0166195c5dd80490936417c8e9838d074a0a5c030877512ed0186030817f11a109469ae8aee844308843ba88d9037e22f2110c8d7037e22ea030c9091312250c490872d0586)) (q (ReplayFast.packedGroup 6 0x87c63b898711de0f7c09081a503ba0c4a041ccef098d0186951922f25421b8c3178605044100660239285003224b2024cca10e81006600c803b84be011a017c017151900967e983b50ad206145794019807600640178025009241f42c984c104b614bc09f8c3124c623b403088e7195623a2024c02f00910096017801907ca00ec39c82d3010603f402492631f163fd4043808d25c60aec04e8a29144a284406f8627143a0d5c040817b05c6194401282db06cd027607e8f8b011a498c0438ff5073623d447888dd0ae61f52041c02f003200ec0249263010e020c51040878eee1db452e4083803200ec017804924c60b3440388091f2e221c43a8a5918b2295a024c01711dd00be0248047005e41f412d85930a5e130409f402f807600640239263005e1ddc37e402f809200ec00c80471fea0f9415d930b01fa3e2c93187390a0a00bc040897901be24f2040c0fd01023e2a017c2d30ca216dc05580c11f7237940d18e2d029e0d5c0bd8025005d02061ab80808093006401d804500c2012448c40618eda25e2024c96f0076006443a80491121011600b926312e5006601d873905a614140228019129a0e9c17692632316474c2c9835f0d72041a00cc017008a00ec1cd873905a600641d382ed23ba499c1af91c307724ad462480611446295450b8a330ec21b5419d8c4b05bd018616983a7256a060400b891f12f61b54030408181fe2f5c0ba40798a9a1b5427a88870fca13ac2408744808b011401d807911ca237c47882ed24c623b447a8573153a1da46284079808a00ec03c892112260e9c1769263123624943b48875110a462c7cb887e80f315d40c0804500760e6c4a683a72322498c04691d30b260a5c8c584ab00f225e46b08903043a200c4a187690fa901e69318f8f12f2258c04e8974808b005c01d839b12a2247c477898305da15d42e6897b130e1b542a68a9d0ed246da01dc017010201e401d83e505a6247c0228922810325dc040807900760f941698045a4c63f4c940922f048e0112040c017169a005c03c803b05a623bc0c08081130e1cbc2d88033120e020c4a081210dea0ce42544083802e241c1f28357056e029a040c0170b62241c95186d117d20b844a0407981022abc01d8081010623cc4c49263131a19643b8807924b1020e00b89848103246401d8047076a463c1f28081245e46cc12d8893059225d2040d281076a463c39883e5030a0204951922f24c608da040c3b505e225e201dc94d007625dc1d3918b1fa64cac28d8fb903ce3f4c995851b1f720b4c95f81d305da0d7c8e982a516aa0c7a030c017120e25041cb82de807700ec4a68b69074e26244918659231608fc4a24047802e25ca022d22f0c5e4a8c2e483b50e62061495086dd0c0a08848c19320807700ec022803b074e462c0c28731254648bc7e992810322091c1c583d516d2300c00b8986808b17345a9403b9622498c00ccb0b002f005c0e188b3002e07044688017007600640dd804518ee23aa022c0170382234401d80191fea25bc023803b00320ec40308045014204144b8887510ae22140708f971f1a2a9c29286771279011600b81c111a2011401d80830031011602380a1002e00ec0e08061008a231446b86a900f3227c024c7950599011601d8017008a0ef400c810512e215b47fa8f8f260e33046b0837d0eb5011e0e28017808e320c00b803b003247744a64017807600640438919015e012401d80610032011c0828971002e02840c680450102027c6b0823f00f2250a040c0af00920f4c01d80bd17ce018400c835f008e04144b88017014206a42c286590d52225c44387a11f56188436880bf01a20a0c57780810d99034611f893e817f02bc0248047002e063403c40bd923225d40308049015e00ec00c8047020a25c400b80a10ada0e840c686590d52305c11f80791275012601d8047003204144b88017015e02840d4856d074215240c680450b0a04f44898953129e1aa460b8049112e252c46687b3110e104c3d08fab0c421b4412889b715f102be02381b511d501262b6803b0e69005e0238049037e063401d88bd0fc622bc1d483d3002e1b5c8fc91b10d46482c08b4017837e22a400b818d115e1f8c01d89bb23f222b40888cc518222b0a024c047007600640248087007600640c685850142102c1398c9b04a5012601d80190092021e632894c8093011c4a68473007600640c6827313a24774022803b036a23d400c810512e2063411886a911321fd44dd88e30dea049a023c8d1008e0124057894d074e48d4022803b017e22cc0a08f8f017a24b402281411fba02347c7808712e200ec2fd80d114c6036411c897d01ea2b9a06cc90501ea23ea068c045121a08e44c540bf808a00ec62988b3028206e47c78fdd11ba02f4046823911c102be023803b129a22cc6048087014225c40688060813f011401d83cb1ac21d6a03cc353007600641ec837f0cee149429792b3228a335c09780a107360b4c1d28547112e221c3a087430da218840ba8179022a1c8c27c905304b9011e468894d0076012400c810512e23fd4633804700f2028404f80e110ae25ba04fcb670b5d011e4a680d9008e253401d80190092477401d80191f1e3fd408289710ada011410a809f12d223a41568965046a225c49d88870c0e21d4495409f807600647c78045042a) (ReplayFast.packedGroup 6 0x4e61e883a3058e101c17f4133873a1f6c11d412f84ea0c8a096c6a70f4104a62d08d36824f3af471485071da904863c981210c520682090cb61168504664ea86271405045e50d8a150c4e291a083c997148904164ee8a0f140103fe2db881b008d03f608e811f146903ee19e82c30daa3f4207cc95d008d03d634c8d170d1a1a7c7c140ed9c9e07ec6aa40df872a483a06dc46513f10366231903e802f005c3be40d19bce068c71740c19c2238040fb8dfc817f0e841cd88c6817b3c6c0fb8eaa803b00744ad40a193b2445204fc5791129023e33184bb0521022e307860d0116027c2f0871d26b20af438c80b1011e44dc5be861d07c2097c0c38c350af6164c8d1912d0c46119466b914502f6045417c8257017d027e93183330df21824306808b03d230d4307808b0df2028405e86f9127a077c04f82bd015e3a8c4bb894d0eee25d205ec08b0df2245c4918921118a244446f8551074218941e280bd13e6244a05ec08b1246245c490862511be1be4488851f123a2b1c1ea83a521da1c744b891e9024222a418383431c6102be150829f12a5027e37c851f123a2b1c1ea83a50cae1c7404f89708143194415c85b7014224f4053c1df1d420a8414c8908814302b415c8917124223dc64282a71b89027e8f488b3060e047c1a18b3c8117022c04d409d8ab621ea04dc3df22f9022e63e928881130db48a04087a31a10d4867923302e502062aa8a9280b3016486840798c7e2a7c6a386750ff501be3f6845b1d31018658f80611eae113479b406188a23572024c01912e222e4023403396ca16b200cc019006603ec02483d121ce3ebc13283590b5e149477a80190066012413287e8809300cc07d801906ba012492a90e71f5e149403083dd1de90186024803306ba006418080fb0a0a1b9c0ba4049802e00cc07d80a5003231dc030835d06024a144a888ef12ce25041ca8551024201bc4c3876d00921b4453c82c1067e42da037c01700664a1400c89510602250403080fb014a259c1ca83ad030a2fac55f898305821ddc19f808680c3005c0308033250a2d32030d283006724b400c9269008e498c037907d04b6164c29784c1027e01e40198081011225dc4ad806113022594482893f0eda26d2030c54d0daa13441c780610eda012449e4061921a01844b6408980de01e40408033008e41f412d852f0b26130409f8c310aba498c1ab819912ee02244c081190eda0d14737408989a2256c044806112c50226480890d08061db41a28f0e8103011c83e825b0a5e164c260813f1862006491792a1257e3f4c5bb86b70d663ee43a8807100fb4c3c4ad4033806601e4023806f20fa096c2978593098204fc5878b0709a229bc57a8afb00c31534044403380f2011c037907d04b614bc2c984c1027e30c42ae879d24c6006428292a300c248bc9509281257e3f4c0198b770dba1adc35980ed1f722ac43a8814f00e231ec9878a65039629aa03cc04700de41f412d852f0b26130409f856b0aba1e749318019076219241c882b11f1a038403e8079010225e43b68cbf127a2adc14d88ec810300641c8897680f32c445878adb0dea28ec0c08121160e2bec2688079179501f61eb8357026631c40bc406f808e498c2ae807d0f3a096c2c9852f00de3e3c93f808b0102028404d876d0181026e053809c8117157407e812d216102065888b0f15b6036405e406f808e15743ce807d0032020443780af008e01f4040806f013615743ce92630142036c51b808b0139020604d80470aba47443ce807d24c60ec43248ff51f1a01ac07080d10102027c06dc76d014f1dc44c4409f814e0206040898d0eee262a04dc0470aba1e7403e8019013621bc04f80af833642c41b68fb9057e492204fc04700fa026c03792630aba2c4404f8199057e0364057406f80323f4c91790a516ee3ee403782bf0efd026e02391d100fa498c3248ff500d60344588809b161e03663b48b0c81a3157443d8423085d030600c81fd127a0b0c19c924f11d502f637f8ca3112d028658880a11319022e06c86ff15ce0aac04540a7813628dc04e80d90915028e2be8b7e8143251c4c58981121a0ce41dd86d51049027e588809b961e26bc7e5809b156502764a28a4111e5026e43a90f51625022e4a2893f197e1032040c947197e263414d898080fb011c2ae835704b6164c297807d01fa02047fa90b109f605ec7dc913880fb011c12d85310b260d5c2ae801900fa3e3c81e927f14260afc04f8bc102f605e44408c7321aa4a74253407d808e096c298859306ae00641eb91c724c615748e8809b10de028c0cc82bf017a3e2c8c780f901da0dbc03e808b0166028415f86510b6e02744f580a6817b0d5c1eb8fb920ae3f541458fcf1f9a0bcc3778b230e4a0ca40bc40a380320f5c85282bf10d9028632885b70145027e1ab9263013e02f40508371231d029e1e080c1014e034406cc89706d2221c43a897c81a325bc3dd8db6814f029c46e40c1814e242a05fc5b7042102f61ab83d7013e0a2c1488fcf1f9a46843778727065205d40bc80f900e102be3288b1b14ea296c58d8a750c522c0a051c2bf11fa296c4a9409b8c921edc633809b001a01f2050d03d014601c4076817a813f0f5c0f190ad199d02764ab80a71219021e00b83bb003215443128405241e221414b82a91f323e5c3f889070dfe)))) (q (q (q (ReplayFast.packedGroup 6 0xf4491c801f01a2044425c865102261c942bc916d000a49ec84780a315ae04e4441853b0a5a14fc42540d1a112116443240a38c1218344149127201a0cb45c7811109e20e044c7861b2261007e242801e810f18245ee872522da43ec55e406781fe4d5a031c0a326b100961fe83850375007e069814924761a3c086401d92e2009403191b9052e007432c826c803b018c1ad91af021225c401282610dea03e40a883090292046c4ba907d003e256c03a8e43003a0642031c92d004a09844b8815100cd00964b886f501f2054418481490236464404691af01c20e9c931806301a20f4491a91b107f60fe414b833712ea00940438a6305861da4830890b0cfa1f5a043c8f912661da43138e43010e3902012d191235e1cc440d926f00490346031897102a2243c033c01f14c5018e07c81510612052408d835b24720f4471e801f92e203e4184814924c646bc459801f0dea02cc08e806700c605940688e3b0326205c38e91cb1add019e459834311660474931806712b641f40648d6101ee41841ad82c31259019e21e80751a91007e00f926312f1007e4b881a50f7a1e443fa88b30f7e299c54c801f0ed219641d389e507a20fe41ad892c803f25c407c8309029222cc08e8593116603e44ba801f0986031c4ad807500ce34fa083c117020d03d635f80f512e9070e2ca90868383264c46341a9835239aa0dfc17b14f622ca0acce3902b2366a030c06108e2256a0dac001200a440c2488bf282b711bc0da895a8253100c4ad41158a2e1ca2078d0ff225d021e0948c750e2d020e66b8bc080f3003c664404ba3a2003e023855b022a003c302871d0e3e44dc3a786b325720fd42c5400f801e04541af807902fa020c023855b172e480c25c8223241208448d48971003202b4043815b226e1b8c38d885b0836256c987935f02da06fc53281c3031e275c46480f10466012a0adc0472406164c5bd86b72482056c4ad930f038205b48748a3d25da299493d82092335056e4ad930f0382056c968411580f205f404180470ab6003c5cb92030972088c90482112352164c0f286c30e561ca437191c118f6106c08a86b7180625c400c895b261e08bc9af828f24f6305208ac04703ca480c111881b0d7a0adc04180470ab63f9c1b8836d245e003c0f286c3235248243948c7b02fa08445cb84b904460a5493d9045022a30520f2c0470ab6163c29885930446182c30286b30ab6079203cc17d008e4cb426080790de5079689b8fe70dba0dc4659415b9f7a0a3a074c80511d1003e023907d008e056c0f28015001e480c995871f23f212e4112807501d107960ad8083008e12e41b0417da0fa011a074c11101d233147088d45089e382a074c0ad022203a40be8da882b7003c0fe815b008e12e4261822882b71b9456e86b30e55020e041815b0c7218bc95086050442003a0adc561010618bc31c866503ca088408880830c7218bc0f28221008e020c54280830c7e22cc32080ad035a011c2b0866523fa41f403a895b02b6081c662806711fa232c0488d3883cb011c2ad80830d66181495c914b059d06b65cb80468107020c9018046810708dc118922f0446020c9958645187608d41b7836d06e21aec8ad84c10b5a08fc1874083937648bc0d68fe70ab608ac04186e30472088418741ad845608dc04186e30b5a088c11c86bb245e08c41b7836d07521d2411f830f056e08540f284c3035a46a421a423f85120ada041c22304721aec9179137267a0c3c1ab8082845708ac11ec55b008d08ae02382231fce0dc41154239846e08c4111860b0d7218142d689bb056e011c25d855b2222187a11bc6dd059e149c3a542318462011a11ac6050c16088c54f8c3b0dba0dc4165423184461af4302860b0ab644dc7f386dd06e216b4115c61f044f14c42c74223808e164c355922f008e130490184c30c5a05f42ad8add044e1b8c20d881b04461ab4358822b045f4b440e0422ba35242a2114c0750375089e3559137008d088e3718bb2842b1814387866703ca17f2108c6e515ba1d4c99f882d0b25082e0d988d8840f06dc0de88c0832b107c321841c81eb065468b80f50d361a5477e41fd8b26011a0fcc2c7079e1662044d1f1011107a610e829d2301077614282948377077445941b5a57a06d40dd8d8c83c7155c3e091a283bf468c08841dd822229ea0e9caeb15c607ec57441cb83962e8a0e8c975038b07143bb87711319073e48981bd1189072e8df8035267506fe70681bf1c2107161a58954838737546e684411b9d06560ca867b0cfe1a147c241c19de207e477141bf8882382a0abce3d02ae38620d3c1a7019106ee2228d9683733a049888d931ac506d62288446835b017419a8715238106a679481f71d61069e5f08161811645c20adc9ff036206f451c40f79e3e056c71c40d5824a035407b92fc8183149c8a540bd8182058405e8e6483470db461e41a18aee305a0cfc6d5166906762bc85130337149c8d441998f96457c006800502f205cc0cbc35d022906567c48f870d223da20c8c20b0492440c36285de82d71e9484341678646490a0a5c9eb13d1050621991c10be61b6209fc3d11ac104f6313839f07760aa41a0920e81cb267c566802f805e275c0d888dc805f275c07282d302a204f40888385005d04f6017890902a241f447f8075150504ee631805b03d9) (ReplayFast.packedGroup 6 0x474c4594139808a138207bcc210271034e4b888b30292044466286c91be9007607b801d074609141438125180e034c930904c850f0c0c5a881be848b03dc12281252689091607b86ed060503de0239169200a03dc17482eb037e13f423080c081ef45a4023823b0a4203da11dc13300ed03de40e8fc9008e45a42ab920909e603246b080f705b208ea07bc0f71f4622ca09fc6c519f903e602f8244803b011c9318979008e4a1445983a301f222e48e1801d1279042645c801c81f3011c8d7810924c603e41d18a4b1172470c8dc835b12e2238c09983f9027e0dea142c13312e90a0e0db894c84ff124401a84ef241902be05782ab12e9026e2f486112342008c04d427583f23d4a139cf331b2207e47a34237846e3b8a04dc6d901362f8208ccb0509de168408c800b086d09b63c7811684d7366453f8f4c84cb3db47a682091b31064e53487210ea6064c58242639b32097e79c82151ed9095e6cc8f3903f23d32129c7c71e7104662d1841708f5041608289d70c520462128cf73034a3d72124cf411eba1f1c6d042478e222172122c32b21be1b02120c3510dda454208ac5250a4e045211fc13323a507c6099919483a7074c0f887c8847705245c883d30afa2e8211cc49109dd08de6b981f91dbd08d67788edf03ca3b8a119c4c3008d00ce31e803281c715e407142319bd237ac0f28dec845f37546e681e51b9d006600c8970806300c424c905a845746947ec8ad28453011c844857916be4072113c45903f908962608046818b15e45f94055818e031402a8218843b06dc52541e985860e5c0f441ab836222ca0c0ce2f1e22141c79141338266011c4bc851f0d6207f2099c2b505660a5c3978223044a06041e682271206258c48c850f073e08742a881ab0fa61f643fc888d10a208a491d88d1012204cc16a84f3125908a61128181044e0ad448182b31232088c4b182970a1e0e7c10e81ab0fb2223491682290fa60f3439787f910a21b44160893d081224b41d18cf117a508a61aa835b127a102449641ab808e06ac11d85f111a1089e0078976844b088c15a82b3044a089c00788f2844f011c5cb8976844b24643978047052e0f2c48188eb12c6143c1cf821d01f2209c2a888d1016605fc04881ab026634448bc87d305aa1f74496826b09e624f2111caf7008d016e5c2805b03cd08861d183590c9506ae1ce925c83370e948c5418b86be020a0c4c18b031210b20b7d1a90a4e1e948ce828c810701244688083096a23aa090c5792272115c060851481c3038447640a78af2029a079c28f25a1029e0cd8514811314a41134083808e097c023857d02da442c0798121178206ac1ee816f02da011c2be81ab07ba020c1ae890e810704840b68047221615f45e0889520b6011c2be816d22162f0444a91c703560f745c2835d172e020c0448811124e1944053416fa0fa0af2057c0af122504860b680470afa06ac1ee8cd7221503ce0b680470afa06ac1ee910b01060af40798cd7008e05b4885857d03560f740418b9705a6426c5e088952056416c04492d5024219442db8cb91e0104863288121012e3712079c16d213603cc4ab4083a0fa020a079c04705a605b42be81ab07ba442c041804702da15f40d583dd221605bc44a806d20fa416c15e80f32056022488e930b1cbe08841d9408986f20db4044422183560f74079902b1c0e063c6e3421f8c02256a10ac44f12b50196032895a8423112c4ad42098892256a103c44512b507e6221895a83cb11044ad41db887e256a0d9c42912b5069e213895a834b11444ad40d181a23d2a06ac34d03f1034e06980d483231abc0d340ff8c4203fa09ec7770279059610f886e828301740a040d98b8a03620b0c23d2631051625c8046827320a45d2412da19e4bd4030411b8b8a2c1205ac48520fd0176023929709ee02d438485212352164c0ce87a500ba43bc41d872123b641f43af40b5816a011a08bd09309a6349a086cf8f057503369818bc8816b15fc38486f90b6a033417b808b021a162c06082d10169043638480cd05ee076c045828709910336563929703b60af4149836d06ee4a5c37c857f021a0c1417e871f064e0332086c29306da0ddc0ed84f70e12043468a81610e51043617a8721011617a480d40e191a606cc4a740d19c6e141c7b840a3897a011a043c21f074a0f441c540678ab2096432f84a4804b06242ac85410afa411200fc01f21f60094033846d02b612f4092406781a63fbc02e872906be0d541ad8067028a0e1408840258e560d7c1aa835b00ce021a00fc60f011643ec509801f004a1c648e980150e321c7405183a324c24d1432583d1049a03244ba8d6112c63dd4312897681471c7441890fb13f62af2012c60d0c1e1c7438c808b00ce028c388832515560344012848481a30f3c069810d07463e4c17f8bd3049a3f2412080c90a7e2d92051c067010e0ff40a489390aae422422f8cf480cf03e445c923b0291007e033835f06aa0d6c38f808701f222e400f408782222b242ab874c80cf284c87d860f0e4a45b40438fc901462e5c41380770ca2459c03340a39426021c1e892391f9202b4392916d21f6022c30785ff0146164c8e9926d09560a5c32889750b6e34f404b80e111a20244068890a81c325ac46780d18ed204b2051c08707a248e400f80d1205a284c0438fc90c1e)) (q (ReplayFast.packedGroup 6 0x38e071804685932ebc023405580aa011a00fc01f008d027e04f8046804b0094023406780ce011a162cb2f008d02260448046833b06740234195832a011a0e5c1cb008d077e0ef804682d705ac02341418282011a016c02d008d070e0e1804681830304023408b8116011a161d1db008d0b063b1804684b7096c02342bb9732011a15bc895008d0ad69448046856729c402342ad8f3a011a154c6f9008d0a9e48e8046854b219402342a19126011a14fca13008d0a7646a8046853746fc0234299a676011a14ad1af008d086610c80468527197c0234291904e011a145c6f3008d0a1e1c28046850b421c0234271a31e011a120d191008d08fe7d68046845746a4023421b8a42011a10ad1a3008d07c68e8804683df471c02341e9a216011a0f1cf8b008d06fe2ca8046835741ec02341a9a3de011a0d0c51f008d06462bc8046831b155c02341618af6011a0afc57d008d04e62c78046823f162c023410b8aba011a080c559008d03fe0ba818b02e503ee76f82151ae503de844804681d70dd402340e7a412011a069c047075605849018cda8123024446540bf82be366205dc0470a6614ac2c740b39fc6337204ec591008d01f6236807c8127011c8d880490ec622cc4a68077836e23aa031cd7314fe3b8a02dc16916e101660948962805f48cc21b401d9e2603647844015802a24f4023802f14d247e400e8975031a258c8e183a5015a03fc328805912f21da41438ddc80b30404017404b82e20d541e7838507461bb41638f9308760904085868f0e560bfc3878b0114ee024c07b8aab1f9214fc0c88b64805f005449e802f003a25d402386f900b249c400d819b253a03fc025805b126a03ac4c0405b831a02b44bb818f0ed23772025c059008e00740cd80ff005e49c400d929d0da2474c14b859309560d5437c897512c6154c0c6804b00b60bec4bb876923da3a541068f2c80b300bc00e818d02223314025c0470df225d44b191c313760e9405680ff0ca236ac70e8c3f0ed20a22017c4f3028a0ff400e8975002a258c4a288e3074206ac93e9261128e0f440d08910803b005411d83551279005600a802f003a04cc8e988b3009606c4525404b808e41f409991d300ea0c2429089710292047c6728d48803b00bc02c804712ea012c8fc852112e2007403188b306be012c8fc8059005e25d4023852112e2007403188b3003647442c98077024a11840bd4077808e012c2ab91d12346258c02c802f12ea47e42908971003a018c4598077031a034c99b852f0f86194407f85930612078c99f801f0dbe05e406d872918f62cc2031c1b111ea23cc470876914c5007602391a30a5e155c1ad801d0175012e00a896e805f0054023838512dd00560238015043200bc459859306be02cc119801f02f601b4031402f808e00541fe8b97005e25dc4ba818d01ce258c2a980bf0c4a03ec496402f831a011c00a83fd09be054408880e7172e258c33c86a120fa02b403a804b005e07046728d38805f06343dc802e809704e44994015808e00541d1835b07f20f4411d8975009646e202dc90d0f462632025c2970b2612ac0a2805912c635844bb897907421da4429401580b20c24023801523a60d7c11d81bf0ab649ac936804b07a203246b0805b05720274126860903520cec49641bf802a0d7c023823b23a6164c26f8059061206344b180b301a603fc328827102ff05fc06d860902764d5a0bfc2f316622ccc2d08c6281a70d7c023823b12ea474c14b8593095646c46b08977017e214c3b4897881670d7c023823b23a1006e1af80470476474c2c9872b0e4a2dbc0bd8179003e31ca00ac0591166005406980b3067a0b0c1cc8963031a05fc58e81b10fce1fac47a88f311161cbc1e3822b1a0a1fe4074897504360e9409987ee802b00540c684df0222006c459805903d246c40df41e9801e358470a401580b200541e881e9001e03220f4c01506f20db40c684df0222006c459805901a60b0c19e81e9036223d447989bf0fde1da414241e9916606340dfc0ad1b5206c4074401580b2011c0df855b001e49ac00a86170b92193c8d880c8837f063426f8111003622cc06981bf067a38220dfc2c30732258c0c6833701662c740d887eb11e6222c1158d0501d2140c4ba40d383622382059c6d5036223ca02cc309031a258c02391ef07aa247402e897104aa07c402c84df016623cc47087b90daa03ac46e83a523d222cc183811101a60d2408f871b1be102ce26f804723de02cc00d8111111206fc86d80ff0ca2384a0dfd0c90c4502ce8e9835f20be04cc9ac405983e20954023851f0cae0f548f7817f047e1cb4122892f1496209c05980591166474c8f4905f02660e9448d897503d2241202cc25503e2011c1228a4b0af60c2428f882703de0f54652821900ba06340a88111111227f45c890b500ee448c02e851f00b224742c981bf0e3a13246578d6e848b29a4023423f808e25fc1c288f283e306ac12a818d03e20f5402391ef0af6258c1af91e90476468c1d2892f120a03fc32880ad01220cec6e441f184aa0f544b181f1036222cc8f483a512061ee449641f184aa0f5402391ef12c624cc0d888b323d20e9409cc40f12150426023823f116604e40f8824512f2042449e419383264cfa144c96b11b2024448542878122240a09cc0450272091609988d10362) (ReplayFast.packedGroup 6 0x8dc77d805303163b641f6894c80bf002c0fe804725ea1ae413391d31299014e0c5823a808f002c023805300b31ca439591c103fe01f2029c04700160d74029807d00be10d421980050b4207646b7405386ae011c00581fd12e2089402980590326107202cc721200a00148518d6e80a72eac802871b0b9e2fb420f8287167e0344532805304121512029c0d1041e3632023c18b03fa0894395804700564802023c00b219e038402383ed1ea60b447a0404784762532019c963012223f2017c17b0056305200dc5ef01e5002e0c882150322096c00782c502fa2984005883d203a40145f68785083a106c74f872b003600142d0803f03da0d740cf81730262082c59b86888017029c0be822b001600bc0bc400b8016029c03e817d026a01e2005c1fd02fa29840c886050c161acc35686b923a60164861818b00160224023819d22ea323c04a871900a600cc01492d10606045476c40598322096c0be80590e3a06640ce405983fa05f435c91d30c0a0b140c8825b14c228bc09d80590195045665f8937067624a203cc43721be16a42d0811506ba01e2053c0a70262064412d816d0476138a053c17d008e05e40be802f86ba064412d8215014e0b340b9870d005d067e4a78b0f033e24a20fac23d0509072e137892c832b12ac0fe4129929a049e0de88d082332c34587862714dd02fe4ba801512c6189446c40998192358443e401188ee11e42d68431002101ae0c8826c80cb0afc4d182bc807f0194035803f14fe3d6201fc03f00ca09ac7a4406b807e01941358d9480cb00fc132803f04ae2084032806b0b8a01be10a81f7027101ae709815f03c602fc459849309c501966878d0d02360194093822502c23dec034c97912ee1da44ba406584fe046a01fc03f0802098c97a81910bda422c8af803f03d2086c0fe8139021604044b184c9025201ba01fc25f00d242540ca81191d9e00fc0fd806516ae085c77e910316da2c8404c82991c36376c219918d10d642a48e085d71c7e37bc0358f790622033c03d81e08233065408c825f04f6343497a87cb000a09d4906419584be3d0c2f68069212a3adc08c8195044a18442e381f51ced06560e580688233097c13d80691a1a425408c8f431d6e06540e5c2531e69065626486b903f63b8208ccbab032204640ca8007000a10dc43085a1083613b40e5427b9a4633842e28a0c80d3097c6c48da30b8a17b413d8069083d09ee2e28b931a1a4bd43e58005084209d6062849101ed097e6cc827504bd046608c878484eb17fc13a805f15b109d60d28f591a1a06440da820f1d09097e2ff825e80c7018c77342739eba368453f8f5282ab043c0aa4153890a054a133c1b107de08da109c1f9042609cc1048ded04ce3dba139cd4104ce366a109cf4f04ce37aa0cdcf4f03363cea0d8cf4104ea3682082c107036204120fccef11ae6082477140e181c23c4207dc0fb1de1076e0c480f71755062680e841b107a10742d0806902b504de13981371b0e076c6c640d3831207f4264810101a60124102419b83f2366a0c0c04909c5049e24b823d21aa1d2a069c213031207f41af8c730bd6067415385ef0bd2036c1648fbd01a610ac0cd8971030205d48b681268303013c59f8070824f0604532897712f225d43b481f3024d084e0c4835f18e617bc0bd916d1579081615684e283ff43540bd41f78202106a069c2b90c960f447df401383fa06242f785eb1d963d440fb8d9f03f23cfc4108ce503ea07fc7458f230026414c40e835d06b6034c2f18f8083ef17ac03a818b1e4617bc76581f702d2305401481f31d1507de03a85eb031617bc765833105b224f20e1c01909c5062635c81fc826f09cc53f87c71e5d048615188de81df040409c40e19e3607947864027804e07f206cc101045501ae7678def04d23e0a02cc05901c1009e115810109910076013801d03f9016e15c824b1a85014e2d6866301dd009e0c8804f00a60a342938138803b062c00e802702ea016c03585111e2101be525810901c101ae39490c30339016e0c5801d004e05d402d851121861ca202dc0291cf201b4530805b101e07cc1028e9b16de067202dc02900a23d2a00ec07108b6119402d8f4b03163c4400e82011d710076038813703163c440c4883118c62e142d0801d00a3083473c401d831600747888ced00a246140ec83ab04260b0c3938ee3200209ea02dc07108ca116c0c5805b00d63c4202dc05b00e101ae75c82011e95016e037863480a306440c680f709a634bc69882cb00b601c200ec191003a03dc6979138803b00ac00e85d30526070a00ec0d9162a00ac0c5801d1cf6398c090807100a2442200ec06b003a048623081fc803b100458a818b003a00ac038805103ee3a9a035c0d9162a00ac106806b00e2014416f406b841a03640c88b1500d6118409080c1026e2ca416fc1f31d750b6e3c080231a3107863c187cd03c10b6697d830b061a38ea16ac1910a52047a005c007001601c2169ce0d1c16079470842d183ca3dca108c4d30595082e10588f2840f0fbc1f492911b95008e2e180230e4905be0b78f331e5e081c79b416f82de3d1c0f28f5682df076c1088f4a808f05bc023404b8096011a04dc09b008d064e0c980468243048402340a7814e011a167d363008d0b369328046851b0a3402342cba266011a062c0c5008d))) (q (q (ReplayFast.packedGroup 6 0x88c02081f900ce0042006c06100860004004807d0922126424b822300820404031841916ea07e462280368013018401d82230082010c02c800102021e3c04d800900d625c4031803f0bde00340578073046e0524242849909221e5c6228d5e801b0a3c30c800d00e50026111804100123e3c15f403f813600fa004c2230136010c030804100b20004004803f8c2201fc2e2803f033608dc34089748013026c032819b001206c2032c5ef0526357a030c22300820184031c2bd01260afa030c0430002088c020800d00c5010614f8101045601e402c88b319ca018402180010f1e026c1538d9f0592019403f85ef0082366c6d0868b1ae625c42a28149090a0d5453b8abc8083366c0208da080cb00fc6cd8da10cfa0102030c04300b200040ad807d09320904164805b863a22ca021c05903fa028c03a403d81c200f410682011c960794724403d9d0607cc761403784b200463018974801b25d4155894c8007057c2714001853e425401780371c8e0004013800d196e04cc00881a101b210d4219918d116600142d081d916c6075c0018098802300040179095006e391c0068cb7020243bc002813301ce3f342ee80c8801b00dc0178101001a00141ff872104564702006c101045610d2000c037005e004400090951c8e32dc030803d001e0afc126824b1a3a036421a91c10866463400680050e4e16840ec8b8722da05e47e08800800300dc723802f002200f406c8e4700c2003c0009095086a21ac8548433107200144c785a1057e07648e58af1014a0d74400403d80c2003c15e80af01f500de017909501b2433c6b7402f81b24bd2008c01125ea064404a4011802200bc2f98097006e00f40218101094a0b548544043962a02740429095008642a40c881010182150201ec5d322062d8c2514037a1de00148548191162a425401b8293036a00f41ff8b21053100de2cb8491001e43bc00290a9162a425402180c5084201747e6402f962a42546b7805b0922004400082930ba600dc82981d70c6e16b42fb802f0322031466f92c8805f003c58a886b231a25c40178027052203e44598ce51b2e352410f80fc805f21ac24c8b75001e425415e806507ba00bc400405b8022016c04885d316c60aca048cb15212a35ba02dcb15212a21cc6b740118022125c84a8b1500b5004600880f5001e06bc4ba4011a12a2c5485481910022168c2e9809f01220a2c4ba409fa15217cc007805d0cdd00468778005001a42a40c89095162a074c210801125d62fca04bc5cb07d50256145845480b74bfc02d8ef0812306e466385f50d3e03b2041c3a306b60f3c16387110cc2091c0668bc481030a243b4809680b735cc0d28ee680b3036400c8101004e0812026c46503f900760b48007800e00740af814c803b009c0c04007800e009c00e81c2800f07a402681ef170a009c00382bd010607f40ba90bb08ca1cac8b685e4803b007411584251491009e8e9802700b200640c5800703fa016c0d082a70352039c12a8245221e2dbc080872b05e602fc94d85d11661016e01380190102234202cc35f0122016c013805881230d7c048405b80b6001c1af91d3004605ec0bc801f01a61842036c12f2029016e11385ed004e10e40ea4027800e009c04f805b06be025202dc2c3000e028406c801d084a062c10d81fd23a63a64061805b0ca2088488e85b702fd016e05080c300da062c00e84250456149c146812b05ba1ea4161800723a63a64394870d18c6022402e8fc9018e016c00380691671030e003802681430d7c05040a788a603aa050c0d902f205ec00381fd003e132204ad1d303fa001c26480db012305ec00f8178805f00bc0c6835d0b7a16cc4278461023d00be2d9810306ba00ba040c07912ea25e48e9801506be02043b4897708562c92040c01503fa12ac14f835f052e01e44ba809107a20abc9368c73120625dc368821f010102460648cb91ef902360be800f025a0232047c17d001e001c07b82c5116606240ca808d011e01d4005408f801e001c3e590c322be0552046c17d001e001c03a813680f3003c0fe405f828a044202bc6510b6e375a023c3cf1f2900ce00a825b11b1006e264800f8466003c0038ce6801f003c01d801a801f08cc0038075008e04cc00d8387044a368402f80570066025c3b6800f0511015e02f8233008e1adc01f822500ae40146c3848912c5015e02382b104661ae4112807919ae35bc84a805700fa2c640f54079808e1adc02f808d034608fc00d405f808e1ac46cd8b8b02661adc00d815f030e001c11288b31a762764056824b04860ac412790631a82017c0f381672251017e6b28269039d011e003804700a704a44594047803608cc1e9811302be001c09c818d03be331403a8d44807331bc24780ac8037001c45988eb02120a0a004c00903e1002e03081db02b500260fe865700120af415f82b508560742004c0750012125c01f867d12e900264ba868b0cfa00fc07d8039046d001e0be800b12e207f4023822500a64494003901d050e001406186b90d66401441082590012206408d85c500164bd400d805f029e0d5c0bd405f82ee1c74039401b8d721ab40e3801b00be1dfc968405f82e24b441eb808e80a707f402381c700be014c00581fd008e1ae43598019044a02840c58963129a081c0a54053801607f402392f50d72) (ReplayFast.packedGroup 6 0x9c00f891504221c6c05340018006085400040098b6e3872000c00300221cac00482b70002096c013800d021e04948b690bf016601f2006c02f14f6004c0008027001a32246408290801b0044395801b0dd60024009800d02fa00bc0ab875f034201a200dc0030036009c00482b704b6317c009800d00221b0c0be802f00020bcc1d183fd07ee1e7c64482b904ba055c3d580688037009c014883f0522005e001825b004e016a009c0110e5600bc53d80130ba2004401780010026168463180bc80270f44006801107120bca008c009005e00440268a7a8023000c004801f056e0074017802704b6043c85f815d02fa022c007400d80060aea004c00d0006096c1458008801b07c4005c00301dd000601388b300060004388872900461c94282830904b6009c1f280790016020c03a86110bde17a42f68047054a004c088831b016e058c39c87570df611a400b400b8006000438887290016050c03c80230e4a4adc1e782a904b60adc3048829002206ac08f81f5018214b4071800d08aa1bbc94d87131f9e258c09f80390905004600087110e5211640ce400d87463e4c03686c0801701e428c816b08b20b6a000c3cf0022002c1978001003601e4006401b80060044005802f04b6009c05689d91f92035442080f1090d003690f800c801f000c12d800f12e900360018011001600bc154825b00360074328800d020a375a006c00d01d10076001825b004e47e402f400d92e20064006401b80060044005802f0552096c0ab82bb12e2194400c8dd7020e04746d64019810225d2008c003079e0aa412d802705220b2414381ad07fa0fe403c81bb03be0e940e480570ca225d466280bf01023872005c02f002229ec013800a8023000c013848504b602d4025902c801f00cc00a876911b5000e00181fd00f20044013815f02c214d429985250032003c6b0805b07a246c412083a72472491400280a3174e02ac0b28fb903b9003e0078191000600bc0af80190d92009c0a48079002238e200cc003004e057c91d805a8023000c0af802f063a000c15083d102c23f3c29a8533052a0e9c91d924507f6460c13c400f832225c2001c191001e00640014007800e05e2007c8b3129a057c03b400d823a38f2004c17d011e0024046400ba066051a004c005203a2fb43954005807a002c002801102b50016002800f00b21322002c035000a0024006829d1001003600480050522016a004c00b007a004403e800f0012090424c81f08013002c01e8011004201f400d8025001e00ac0c8800c800b002c01e801100fa00d400780050012132403e8021004a49ec03e8021003a00960af802a803b01f42488021003a003c8228025018a0032012c07d0932042c4264009848246c424c917a800b002c01e801100fa003c018800906b60d54829802503f2006c24b82c9006e09940e6904519f6001434b80e4804b002c01e801100120d6c01a83d106aa008400e800f04ee0fcc044838b004a1322004c00b007a004403e8031003a00d4007801b092e00fc020800905020afc1728aba801301f424b879b00110106010801d001e0dbc1b690eb05de002201fc03d001600d4008801b00fa414c004827d1add002603e800f006e0022012c0dd004a1b1c3658720806b00d406382c9003500d6007803f0022006c0218101006a002c01e80e70192084c0278355008222ca027c10d1001010e0078011006a002c01e8b951ac203246cd8f4f04123dba01fc011007e003c4598035801600f40138034807f00fc021810b0202013a021c03f02a201d41aa8042809f005446240438522003c020c151027205840c882a11ac205240ac403f82a201d4007800b007a00d201bc4971a0d00d615e80af03f1002e01b800b001e10cc01a84c8801700dc00580350865002e01e800b219e00de01b81fc807b01e468d800103e100de06c801a806b16a40004005800a001c03a8005800a09cc124803504a2368201ac22925e900160028da11ee608247a9909504063b32002c005084a06c4007803712e200d43c78f80806f17140c8806e800b00147a9402f804e22ca002c02f000a20ea017c02f1c7a3d4c89285c5037e483424b84910bfe003c2558d1f22c24bd40a08191022e134c0628ca9098a1c440c38b9d1922212c18589750cae251c47181fb0d4900be00784c9005e06c201ac5071c7900ae0c2849904e2078c1d6823901ad00866858b8b041233b200ecd0919d608245c4400d801a00845bd88b300561074080813902c20072015c02b006a054a010c00d031a07c409c849702c222cc00ec801245e3e3c0e88f7b00ee0462006c01d05a6003403e80211166062c07083e9000e013c00c80271196063c88a822e8043104403e401d803a01f2006c07d00220384006801d803a01d2008c18b00e900360b7800d12e208d40078337002238447a58f370366069c0108e83006e1f143d3816f001a25c47a581b300fa08d400782bd04c200f47d9827d045e08c403d80b880433cdc010807d0ce200a476182bd057e35440388261049608c4027822f00f638dc067830b03c100de16b84cf0b7d00460088051066e01f40148812802301f403a81e5066e01f460a8029041a39ca006c07d004e01d2000c29f00820164000805280130afc00881f88003088c0208063001a01840218001001201f42488499092e)) (q (ReplayFast.packedGroup 4 0x2de41f888dd01260482007c00912de003c5ad8126801f24b44bb800f037a004412288da802301144bc400f80f20d1c4ba800b12c6101444887950eee0e541e08b7907e20a8c09389190582240a004c127008a01dc03c800f07ca25d40e2897700f20f0426f800b12c625d41ca8405111622444198795002224f4004834105820fc4151891880234adc01681cb12e1003e03c800b12c6152c1f28975038a263400882ab00f2002c4b189750c4a037c0db88f506820d1c007894680230f9401d8004801f00b449a400d801a0124459400d87ca138a004c07912ea25bc4bb893d1206153409e40078262001a002c005079a0efc4ab400591ca0f0447a40018006000400282b7002e06b41488355004e002410c8b9100aa061c05d83d3194a060c043825b02fa22cc1ad81df13fa02a4143801100360a240e08971002a02fc09188d28013000c013825b00020d6c006811100ba001415b817d001e004c15d91b10ca202b400d80190011006e32885b71b55004e001802704b600041ad800d19890046001802700020d6c12d8cc4801f000c013825b00020d6c0068cc50006009c0008017035a00140be805d0192096c1ad800d02220adc6b0800f1c3d00360018001000a06ac0069093059e1c6c229829a801b000c26981ab031a00041ad800504b6) (q (ReplayFast.packedGroup 2 0x2e4b8807912ea002c4b18777072a00240ca800f0162195c1558852801f01e44ba800b12c610144428f970eee0014459800903de148a006c003027100260068005837a003c00281b71181001603c800912ee0e544ba87770016258c20288910f2a003c10e8079031a0f944ba81b701ce2d6c4708005068e) (ReplayFast.packedGroup 1 0x44a68003057625dc00288b3001200340c6800b009208b49588131000e451466b819701fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29011 : (runProg 6 (evenMask 217) (s29011,get4 s29011 0) p29011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h72 h80 h84 h103 h108 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s29011 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z998 20),Z5161,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨(R u20 Z2647 20),(R (R Z7220 u44 44) u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1182,Z5475,Z1182,Z1182⟩,⟨Z1930,Z6430,Z1930,Z1930⟩,⟨Z2844,(R (R Z7539 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨Z500,(R (R Z4804 u8 8) u72 72),Z500,Z500⟩,⟨Z1356,Z5721,Z1356,Z1356⟩,⟨Z2187,(R (R Z6604 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u124 Z3026 124),Z7678,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4888 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5994,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6834,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R (R (R Z7832 u44 44) u108 108) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u97 97),Z6242,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2734,(R (R Z7313 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z290,Z3889,Z290,Z290⟩,⟨(R u20 Z1208 20),Z5531,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1972,(R (R Z6466 u44 44) u108 108),Z1972,Z1972⟩,⟨Z2860,Z7573,Z2860,Z2860⟩⟩,⟨⟨Z531,(R (R Z4822 u8 8) u72 72),Z531,Z531⟩,⟨Z1396,(R (R Z5753 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6654,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z7715 u44 44) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4971 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1510 29),Z6034,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6868 u44 44) u108 108) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1122,Z5278,Z1122,Z1122⟩,⟨Z1821,Z6350,Z1821,Z1821⟩,⟨Z2775,(R Z7391 u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4751 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,Z5618,Z1254,Z1254⟩,⟨Z2070,(R (R Z6508 u44 44) u108 108),Z2070,Z2070⟩,⟨(R u49 Z2895 49),Z7606,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z557,(R (R Z4844 u8 8) u72 72),Z557,Z557⟩,⟨Z1419,Z5812,Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3181,(R (R (R Z7753 u44 44) u108 108) u128 128),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z793 16),Z5058,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z6078,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R Z6970 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3471⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨Z1857,(R Z6398 u128 128),Z1857,Z1857⟩,⟨Z2815,(R Z7511 u128 128),Z2815,Z2815⟩⟩,⟨⟨Z459,(R (R Z4771 u8 8) u72 72),Z459,Z459⟩,⟨Z1330,Z5671,Z1330,Z1330⟩,⟨Z2145,Z6552,Z2145,Z2145⟩,⟨(R u124 Z2976 124),Z7647,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4867 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1460 u84 84),Z5871,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2361 109),Z6808,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3259 u128 128),Z7804,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z962 u17 17),Z5101,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1595 93),Z6130,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z7086,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1002 20),(R (R Z5170 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1733 u33 33),Z6194,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u124 Z2662 124),(R (R Z7241 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R (R Z5481 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨Z2848,(R (R Z7549 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨Z504,(R (R Z4809 u8 8) u72 72),Z504,Z504⟩,⟨Z1360,(R (R Z5726 u39 39) u103 103),Z1360,Z1360⟩,⟨(R Z2211 u44 44),(R (R Z6630 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3031 124),Z7688,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4899 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z6002 u44 44) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u44 44),Z6843,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3325,(R Z7845 u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u81 81),Z5234,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1774,Z6250,Z1774,Z1774⟩,⟨Z2750,(R Z7331 u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4737 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1216,Z5550,Z1216,Z1216⟩,⟨Z1976,Z6476,Z1976,Z1976⟩,⟨Z2867,Z7580,Z2867,Z2867⟩⟩,⟨⟨Z541,(R (R Z4827 u8 8) u72 72),Z541,Z541⟩,⟨Z1406,(R (R Z5764 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7719,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4998,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),Z6050,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,Z5284,Z1132,Z1132⟩,⟨Z1828,Z6356,Z1828,Z1828⟩,⟨Z2780,Z7491,Z2780,Z2780⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4756 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5624,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6516,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),(R (R Z7615 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,(R (R Z4849 u8 8) u72 72),Z561,Z561⟩,⟨(R u20 Z1427 20),(R (R Z5827 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2333 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3203,Z7771,Z3203,Z3203⟩⟩,⟨⟨Z883,Z5069,Z883,Z883⟩,⟨(R u29 Z1567 29),Z6086,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6987,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3823,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨(R Z1866 u108 108),Z6407,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2822,Z7517,Z2822,Z2822⟩⟩,⟨⟨Z475,(R (R Z4775 u8 8) u72 72),Z475,Z475⟩,⟨Z1341,Z5689,Z1341,Z1341⟩,⟨(R Z2159 u44 44),(R Z6566 u128 128),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2986 124),Z7661,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z593,(R (R Z4872 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1477 29),Z5964,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z6813,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3266,(R Z7814 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5117,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u16 Z1623 16),(R (R Z6144 u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2602 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3633,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1006 20),Z5208,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1737 u33 33),(R (R Z6208 u44 44) u108 108),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R Z2677 u84 84),(R (R Z7272 u44 44) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1198,(R (R Z5486 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1951,(R Z6446 u128 128),Z1951,Z1951⟩,⟨Z2852,Z7554,Z2852,Z2852⟩⟩,⟨⟨Z508,(R (R Z4814 u8 8) u72 72),Z508,Z508⟩,⟨Z1380,(R (R Z5731 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2235,(R (R Z6638 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u124 Z3035 124),(R (R Z7698 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z688,Z4912,Z688,Z688⟩,⟨(R u29 Z1502 29),Z6010,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6856 u44 44) u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,Z5252,Z1111,Z1111⟩,⟨Z1811,Z6260,Z1811,Z1811⟩,⟨Z2764,Z7348,Z2764,Z2764⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4742 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1231,Z5594,Z1231,Z1231⟩,⟨Z2044,Z6486,Z2044,Z2044⟩,⟨Z2876,Z7584,Z2876,Z2876⟩⟩,⟨⟨Z545,(R (R Z4834 u8 8) u72 72),Z545,Z545⟩,⟨Z1410,(R (R Z5790 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7740 u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z778 16),Z5014,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1534 93),Z6058,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6948,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R (R Z5290 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1837,Z6362,Z1837,Z1837⟩,⟨Z2784,Z7496,Z2784,Z2784⟩⟩,⟨⟨Z429,(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),Z429,Z429⟩,⟨(R Z1304 u81 81),Z5634,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2084 45),(R Z6530 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z7620,Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4854 u8 8) u72 72),Z565,Z565⟩,⟨(R u124 Z1443 124),(R (R Z5834 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2337 45),Z6795,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u128 128),(R (R Z7780 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z927,Z5090,Z927,Z927⟩,⟨(R u93 Z1581 93),Z6106,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3830,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1172,Z5457,Z1172,Z1172⟩,⟨(R Z1870 u108 108),Z6414,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2835,Z7522,Z2835,Z2835⟩⟩,⟨⟨Z489,(R (R Z4780 u8 8) u72 72),Z489,Z489⟩,⟨Z1345,Z5704,Z1345,Z1345⟩,⟨Z2172,Z6580,Z2172,Z2172⟩,⟨Z2999,(R (R Z7667 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5978,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6819,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3273,(R (R Z7821 u44 44) u108 108),Z3273,Z3273⟩⟩,⟨⟨(R u20 Z990 20),Z5126,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1628,Z6154,Z1628,Z1628⟩,⟨(R u113 Z2612 113),Z7177,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1012 20),Z5218,(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1756,Z6218,Z1756,Z1756⟩,⟨(R u113 Z2714 113),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3883,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u20 Z1202 20),Z5508,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1963,Z6456,Z1963,Z1963⟩,⟨Z2856,Z7568,Z2856,Z2856⟩⟩,⟨⟨Z512,(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),Z512,Z512⟩,⟨Z1386,Z5746,Z1386,Z1386⟩,⟨(R Z2239 u108 108),(R (R Z6646 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7711 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4929 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z6020,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z1118,Z5259,Z1118,Z1118⟩,⟨(R Z1815 u97 97),Z6272,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2771,(R (R Z7379 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4746 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5606,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6498,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2885,(R (R Z7598 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z550,(R (R Z4839 u8 8) u72 72),Z550,Z550⟩,⟨Z1414,Z5797,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6714,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,(R (R Z7749 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5034 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R Z6958 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,Z5297,Z1144,Z1144⟩,⟨Z1850,Z6378,Z1850,Z1850⟩,⟨Z2796,(R (R Z7505 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4766 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5652,Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R (R Z7636 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4859 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1451,Z5852,Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3234,(R (R Z7798 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5095,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z6122,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7021 u44 44) u108 108) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩⟩,⟨⟨⟨Z194,Z3853,Z194,Z194⟩,⟨Z1178,(R (R Z5465 u39 39) u103 103),Z1178,Z1178⟩,⟨(R u109 Z1906 109),(R (R Z6422 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,(R (R Z7532 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z496,(R (R Z4800 u8 8) u72 72),Z496,Z496⟩,⟨Z1350,Z5716,Z1350,Z1350⟩,⟨(R Z2183 u108 108),Z6596,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3020 u60 60),(R (R Z7671 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6828 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3280,(R (R Z7825 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨(R u20 Z994 20),Z5148,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6166 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2616 113),Z7204,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3596,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z999 20),Z5163,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1723,Z6184,Z1723,Z1723⟩,⟨(R Z2649 u60 60),(R Z7226 u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,Z5476,Z1184,Z1184⟩,⟨Z1936,Z6432,Z1936,Z1936⟩,⟨Z2845,(R (R Z7546 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z501,(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),Z501,Z501⟩,⟨Z1357,Z5723,Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6606,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),Z7679,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4894 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),Z5996,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6835,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,Z7833,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5230,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1763 u97 97),Z6244,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2736,(R Z7319 u128 128),Z2736,Z2736⟩⟩,⟨⟨Z291,(R (R Z4733 u8 8) u72 72),Z291,Z291⟩,⟨Z1210,Z5538,Z1210,Z1210⟩,⟨Z1973,(R (R Z6468 u44 44) u108 108),Z1973,Z1973⟩,⟨Z2864,(R Z7577 u128 128),Z2864,Z2864⟩⟩,⟨⟨Z533,(R (R Z4824 u8 8) u72 72),Z533,Z533⟩,⟨Z1400,Z5757,Z1400,Z1400⟩,⟨(R u45 Z2312 45),Z6656,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7716 u44 44) u108 108),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u16 Z729 16),Z4981,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1527 93),Z6036,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z6869,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1124,Z5279,Z1124,Z1124⟩,⟨Z1822,Z6351,Z1822,Z1822⟩,⟨Z2776,(R Z7397 u128 128),Z2776,Z2776⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4753 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z5620,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2073,Z6510,Z2073,Z2073⟩,⟨(R u113 Z2921 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,(R (R Z4845 u8 8) u72 72),Z558,Z558⟩,⟨(R u20 Z1421 20),Z5813,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2330 45),Z6753,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,Z7754,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z796 16),Z5061,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),Z6080,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1154,Z5434,Z1154,Z1154⟩,⟨Z1860,Z6402,Z1860,Z1860⟩,⟨Z2817,Z7513,Z2817,Z2817⟩⟩,⟨⟨Z466,(R (R Z4772 u8 8) u72 72),Z466,Z466⟩,⟨Z1332,Z5676,Z1332,Z1332⟩,⟨Z2154,Z6554,Z2154,Z2154⟩,⟨(R u124 Z2983 124),(R (R Z7653 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z579,(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),Z579,Z579⟩,⟨(R u29 Z1469 29),Z5919,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z6810,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3260 u128 128),(R Z7807 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z979,(R (R Z5107 u39 39) u103 103),Z979,Z979⟩,⟨Z1604,Z6136,Z1604,Z1604⟩,⟨(R u49 Z2587 49),(R (R Z7088 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1003 20),(R (R Z5171 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1734 u33 33),Z6198,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u124 Z2665 124),(R (R Z7250 u44 44) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1195,(R (R Z5482 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1947,Z6440,Z1947,Z1947⟩,⟨Z2849,(R (R Z7550 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨Z505,(R (R Z4811 u8 8) u72 72),Z505,Z505⟩,⟨Z1368,(R (R Z5727 u39 39) u103 103),Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R (R Z6632 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3032 124),Z7689,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4900 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6847 u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5238,Z1095,Z1095⟩,⟨(R (R Z1788 u33 33) u39 39),Z6252,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2754,(R (R Z7336 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4738 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u20 Z1219 20),(R (R Z5560 u39 39) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2030,Z6478,Z2030,Z2030⟩,⟨Z2869,(R (R Z7581 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z542,(R (R Z4829 u8 8) u72 72),Z542,Z542⟩,⟨Z1407,Z5770,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6666,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z7722 u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5004 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z6052,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6912,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,(R (R Z5285 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1830,Z6357,Z1830,Z1830⟩,⟨Z2781,Z7492,Z2781,Z2781⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4757 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6518,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,(R (R Z4850 u8 8) u72 72),Z562,Z562⟩,⟨(R u20 Z1430 20),(R (R Z5828 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2334 45),Z6775,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3205 u128 128),(R (R Z7776 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z5071,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1568 29),Z6092,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),(R Z6991 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩⟩,⟨⟨⟨Z176,Z3824,Z176,Z176⟩,⟨Z1169,Z5454,Z1169,Z1169⟩,⟨Z1867,Z6408,Z1867,Z1867⟩,⟨Z2828,Z7518,Z2828,Z2828⟩⟩,⟨⟨Z478,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),Z478,Z478⟩,⟨Z1342,Z5697,Z1342,Z1342⟩,⟨Z2161,(R (R Z6574 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u124 Z2987 124),Z7662,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z594,(R (R Z4874 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1483 29),Z5966,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6815,Z2382,Z2382⟩,⟨Z3267,(R Z7816 u128 128),Z3267,Z3267⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5118,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1624,Z6146,Z1624,Z1624⟩,⟨(R u113 Z2603 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u20 Z1007 20),Z5211,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1749,Z6210,Z1749,Z1749⟩,⟨Z2681,(R (R Z7273 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R Z268 u8 8),Z3880,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1199,Z5489,Z1199,Z1199⟩,⟨Z1957,Z6450,Z1957,Z1957⟩,⟨Z2853,(R Z7556 u128 128),Z2853,Z2853⟩⟩,⟨⟨Z509,(R (R Z4815 u8 8) u72 72),Z509,Z509⟩,⟨Z1381,Z5734,Z1381,Z1381⟩,⟨(R Z2236 u108 108),(R (R Z6640 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3041,Z7699,Z3041,Z3041⟩⟩,⟨⟨Z696,(R (R Z4913 u39 39) u103 103),Z696,Z696⟩,⟨(R u29 Z1503 29),Z6012,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6857,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6266 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2768,Z7349,Z2768,Z2768⟩⟩,⟨⟨Z300,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z300,Z300⟩,⟨Z1236,Z5599,Z1236,Z1236⟩,⟨Z2047,(R Z6490 u128 128),Z2047,Z2047⟩,⟨Z2878,(R Z7587 u128 128),Z2878,Z2878⟩⟩,⟨⟨Z546,(R (R Z4836 u8 8) u72 72),Z546,Z546⟩,⟨Z1411,(R (R Z5792 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6690,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7741 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5021 u39 39) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1535 93),Z6060,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),Z6950,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z5291 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1845,Z6366,Z1845,Z1845⟩,⟨Z2785,Z7498,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4761 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5643,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6534,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2952,(R Z7622 u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4855 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1445,(R (R Z5837 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2338 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,(R (R (R Z7781 u44 44) u108 108) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5091,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z6114,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),Z7011,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3527⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3847,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1173,Z5460,Z1173,Z1173⟩,⟨(R u45 Z1879 45),Z6416,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2836 u103 103),(R (R Z7524 u44 44) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4782 u8 8) u72 72),Z491,Z491⟩,⟨Z1347,Z5707,Z1347,Z1347⟩,⟨Z2179,Z6584,Z2179,Z2179⟩,⟨Z3012,(R (R Z7668 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5980,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),(R (R Z6822 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3274,(R (R (R Z7822 u44 44) u108 108) u128 128),Z3274,Z3274⟩⟩,⟨⟨(R u20 Z991 20),Z5129,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1643,Z6156,Z1643,Z1643⟩,⟨(R u113 Z2613 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,Z5220,Z1042,Z1042⟩,⟨(R Z1759 u97 97),(R Z6231 u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2719 113),Z7278,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z3884,Z281,Z281⟩,⟨Z1203,Z5521,Z1203,Z1203⟩,⟨Z1966,Z6458,Z1966,Z1966⟩,⟨Z2857,Z7569,Z2857,Z2857⟩⟩,⟨⟨Z518,(R (R Z4819 u8 8) u72 72),Z518,Z518⟩,⟨Z1389,Z5748,Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R (R Z6648 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7712 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4933,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),Z6022,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),(R (R Z6865 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1119,(R (R Z5260 u39 39) u103 103),Z1119,Z1119⟩,⟨(R (R Z1817 u97 97) u103 103),Z6278,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2772,(R (R Z7381 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4747 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1251 u72 72),Z5608,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6500,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2887 u128 128),Z7599,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z551,(R (R Z4840 u8 8) u72 72),Z551,Z551⟩,⟨(R u20 Z1415 20),Z5800,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2324 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3169,(R (R Z7750 u44 44) u108 108),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5035 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1554 29),Z6070,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z6961,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,Z5308,Z1145,Z1145⟩,⟨Z1851,Z6382,Z1851,Z1851⟩,⟨(R Z2808 u39 39),Z7506,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4767 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,(R (R Z5655 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2972 u60 60),Z7637,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1452 124),Z5864,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2358 109),(R Z6805 u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3235,(R (R Z7800 u44 44) u108 108),Z3235,Z3235⟩⟩,⟨⟨(R Z934 u81 81),Z5096,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1592 93),Z6124,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z7022,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,Z5469,Z1179,Z1179⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6424 u44 44) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2841,Z7533,Z2841,Z2841⟩⟩,⟨⟨Z497,(R (R Z4801 u8 8) u72 72),Z497,Z497⟩,⟨Z1353,(R (R Z5717 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2184 u108 108),(R Z6598 u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3022 u60 60),(R (R (R Z7672 u44 44) u108 108) u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4884 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5988,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6829,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3284,(R (R (R Z7826 u44 44) u108 108) u128 128),Z3284,Z3284⟩⟩,⟨⟨(R u20 Z995 20),Z5150,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6170,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2617 113),Z7206,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1000 20),(R (R Z5165 u39 39) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1729,Z6186,Z1729,Z1729⟩,⟨(R u124 Z2659 124),Z7233,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z5477,Z1186,Z1186⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨Z2846,(R (R Z7547 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z502,(R (R Z4806 u8 8) u72 72),Z502,Z502⟩,⟨Z1358,Z5724,Z1358,Z1358⟩,⟨Z2189,Z6614,Z2189,Z2189⟩,⟨(R u124 Z3029 124),(R Z7681 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4896 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5998,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z6838 u128 128),Z2435,Z2435⟩,⟨Z3320,(R Z7836 u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5231,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z6246,Z1765,Z1765⟩,⟨Z2748,Z7321,Z2748,Z2748⟩⟩,⟨⟨Z293,(R (R Z4734 u8 8) u72 72),Z293,Z293⟩,⟨(R u20 Z1212 20),(R (R Z5543 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1974,Z6470,Z1974,Z1974⟩,⟨Z2865,Z7578,Z2865,Z2865⟩⟩,⟨⟨Z536,(R (R Z4825 u8 8) u72 72),Z536,Z536⟩,⟨Z1402,Z5760,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R (R Z7717 u44 44) u108 108) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z750,(R (R Z4983 u39 39) u103 103),Z750,Z750⟩,⟨(R u93 Z1528 93),Z6038,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6871,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,Z5281,Z1125,Z1125⟩,⟨Z1824,Z6352,Z1824,Z1824⟩,⟨Z2777,Z7489,Z2777,Z2777⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4754 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1278 u17 17),Z5621,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R Z2077 u103 103),Z6512,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,(R (R Z4847 u8 8) u72 72),Z559,Z559⟩,⟨(R u20 Z1424 20),Z5816,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2331 45),(R (R Z6757 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,(R Z7758 u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5064,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1565 29),Z6082,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z6977,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3817,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1155,Z5438,Z1155,Z1155⟩,⟨Z1863,Z6404,Z1863,Z1863⟩,⟨Z2818,(R (R Z7515 u44 44) u108 108),Z2818,Z2818⟩⟩,⟨⟨Z471,(R (R Z4773 u8 8) u72 72),Z471,Z471⟩,⟨Z1335,(R (R Z5680 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2156,Z6556,Z2156,Z2156⟩,⟨(R u124 Z2984 124),(R Z7659 u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4869 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1470 29),Z5954,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3261 u128 128),Z7808,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z980,Z5111,Z980,Z980⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z7113,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1004 20),Z5174,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1735 u33 33),Z6200,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u124 Z2668 124),(R (R Z7258 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1196,(R (R Z5483 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1948,Z6442,Z1948,Z1948⟩,⟨Z2850,(R (R (R Z7551 u44 44) u108 108) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z506,(R (R Z4812 u8 8) u72 72),Z506,Z506⟩,⟨Z1369,(R (R Z5728 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2229,(R (R Z6634 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u124 Z3033 124),(R (R Z7690 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z671,(R (R Z4903 u8 8) u72 72),Z671,Z671⟩,⟨Z1500,Z6006,Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6849 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R (R Z5239 u39 39) u103 103),Z1107,Z1107⟩,⟨(R Z1789 u33 33),Z6254,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2757,Z7338,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4739 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1225 u8 8),(R (R Z5562 u39 39) u103 103),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2041,Z6480,Z2041,Z2041⟩,⟨Z2872,Z7582,Z2872,Z2872⟩⟩,⟨⟨Z543,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),Z543,Z543⟩,⟨Z1408,Z5784,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z6672 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7726 u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z774 u80 80),Z5008,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z6054,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6925 u44 44) u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R (R Z5286 u39 39) u103 103),Z1134,Z1134⟩,⟨Z1831,Z6358,Z1831,Z1831⟩,⟨Z2782,(R (R Z7494 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨Z406,(R (R Z4758 u8 8) u72 72),Z406,Z406⟩,⟨(R u93 Z1292 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6520,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z7617 u44 44) u108 108) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),Z563,Z563⟩,⟨Z1440,(R (R Z5830 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z6793,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),(R (R Z7777 u44 44) u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z908 u17 17),Z5072,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1569 29),Z6094,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩,⟨⟨⟨Z182,Z3826,Z182,Z182⟩,⟨Z1170,Z5455,Z1170,Z1170⟩,⟨(R Z1868 u108 108),Z6410,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2831,Z7520,Z2831,Z2831⟩⟩,⟨⟨Z486,(R (R Z4777 u8 8) u72 72),Z486,Z486⟩,⟨Z1343,Z5698,Z1343,Z1343⟩,⟨Z2170,(R (R Z6576 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u124 Z2988 124),Z7663,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z599,(R (R Z4875 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z6817 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3268,(R (R Z7818 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5119 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u16 Z1625 16),Z6148,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2604 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1008 20),Z5213,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1751,Z6214,Z1751,Z1751⟩,⟨(R u49 Z2682 49),(R (R Z7274 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3881,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1200,Z5490,Z1200,Z1200⟩,⟨Z1961,Z6452,Z1961,Z1961⟩,⟨Z2854,(R Z7560 u128 128),Z2854,Z2854⟩⟩,⟨⟨Z510,(R (R Z4816 u8 8) u72 72),Z510,Z510⟩,⟨Z1382,Z5743,Z1382,Z1382⟩,⟨(R Z2237 u108 108),(R (R Z6642 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,(R (R Z7705 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z714,Z4926,Z714,Z714⟩,⟨(R u29 Z1504 29),Z6014,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6858,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,Z5254,Z1116,Z1116⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6268 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2769,(R (R Z7370 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4744 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1242,Z5601,Z1242,Z1242⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6492 u128 128),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2879,(R (R Z7590 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨Z547,(R (R Z4837 u8 8) u72 72),Z547,Z547⟩,⟨Z1412,(R (R Z5794 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7743,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),Z5028,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1536 93),Z6062,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),(R (R Z6952 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,Z5293,Z1142,Z1142⟩,⟨Z1847,Z6368,Z1847,Z1847⟩,⟨Z2786,(R Z7500 u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4763 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,Z5648,Z1317,Z1317⟩,⟨(R u109 Z2115 109),Z6536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R Z7632 u128 128),Z2965,Z2965⟩⟩,⟨⟨Z567,(R (R Z4857 u8 8) u72 72),Z567,Z567⟩,⟨(R u124 Z1446 124),Z5839,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2339 45),Z6800,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,(R Z7786 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5093,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1583 93),Z6118,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2574,(R (R Z7016 u44 44) u108 108),Z2574,Z2574⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3848,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1175,Z5462,Z1175,Z1175⟩,⟨(R u45 Z1880 45),Z6418,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2837 u103 103),Z7525,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z492,(R (R Z4783 u8 8) u72 72),Z492,Z492⟩,⟨Z1348,(R (R Z5709 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2180,Z6588,Z2180,Z2180⟩,⟨Z3018,(R (R Z7669 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5982,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6823,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3278,(R (R Z7823 u44 44) u108 108),Z3278,Z3278⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5140 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1653 u80 80),Z6158,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2614 113),Z7185,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z5223,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u97 97),Z6238,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2720 113),(R Z7286 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z282,Z3885,Z282,Z282⟩,⟨Z1205,(R (R Z5524 u39 39) u103 103),Z1205,Z1205⟩,⟨Z1969,Z6460,Z1969,Z1969⟩,⟨Z2858,(R (R Z7571 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z519,(R (R Z4820 u8 8) u72 72),Z519,Z519⟩,⟨Z1394,Z5749,Z1394,Z1394⟩,⟨Z2241,(R (R (R Z6650 u44 44) u108 108) u128 128),Z2241,Z2241⟩,⟨(R u124 Z3087 124),(R (R Z7713 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4936,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R Z6026 u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1120,(R (R Z5269 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1818,Z6282,Z1818,Z1818⟩,⟨Z2773,(R (R (R Z7382 u44 44) u108 108) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z340,(R (R Z4749 u8 8) u72 72),Z340,Z340⟩,⟨(R (R Z1252 u72 72) u84 84),Z5610,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2067,Z6502,Z2067,Z2067⟩,⟨(R Z2888 u128 128),(R Z7604 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z555,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z555,Z555⟩,⟨Z1416,Z5801,Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z6726,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3179,(R (R Z7751 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z789 16),Z5053,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1555 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6962,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z5309,Z1146,Z1146⟩,⟨Z1854,Z6386,Z1854,Z1854⟩,⟨Z2809,Z7507,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4769 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1328,Z5658,Z1328,Z1328⟩,⟨(R Z2133 u97 97),Z6546,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z2973 124),Z7638,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z573,(R (R Z4864 u8 8) u72 72),Z573,Z573⟩,⟨(R u124 Z1455 124),Z5865,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z6806,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3237,(R (R (R Z7802 u44 44) u108 108) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z936,Z5098,Z936,Z936⟩,⟨(R u93 Z1593 93),Z6126,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),(R Z7030 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3856,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1180,(R (R Z5473 u39 39) u103 103),Z1180,Z1180⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨Z2842,Z7535,Z2842,Z2842⟩⟩,⟨⟨Z498,(R (R Z4802 u8 8) u72 72),Z498,Z498⟩,⟨Z1354,Z5718,Z1354,Z1354⟩,⟨(R Z2185 u108 108),(R Z6600 u128 128),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3024 u60 60),Z7673,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z618,(R (R Z4885 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1492 93),Z5990,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3287 u60 60),(R (R (R Z7829 u44 44) u108 108) u128 128),(R Z3287 u60 60),(R Z3287 u60 60)⟩⟩,⟨⟨(R u20 Z996 20),Z5153,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6177,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2626,(R (R Z7208 u44 44) u108 108),Z2626,Z2626⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1001 20),(R (R Z5168 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1730,Z6190,Z1730,Z1730⟩,⟨Z2660,Z7234,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5480,Z1190,Z1190⟩,⟨Z1940,Z6436,Z1940,Z1940⟩,⟨Z2847,(R (R Z7548 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z503,(R (R Z4808 u8 8) u72 72),Z503,Z503⟩,⟨Z1359,(R (R Z5725 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2209,Z6620,Z2209,Z2209⟩,⟨(R u124 Z3030 124),(R Z7684 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4897 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z6000,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2455 16),(R (R Z6841 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3321,(R Z7839 u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z5233,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1773,Z6248,Z1773,Z1773⟩,⟨Z2749,Z7324,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4736 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1214 20),Z5547,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1975,Z6472,Z1975,Z1975⟩,⟨Z2866,Z7579,Z2866,Z2866⟩⟩,⟨⟨Z539,(R (R Z4826 u8 8) u72 72),Z539,Z539⟩,⟨Z1403,(R (R Z5763 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7718,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4987,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z6046,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),(R Z6873 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1131,Z5283,Z1131,Z1131⟩,⟨Z1825,Z6354,Z1825,Z1825⟩,⟨Z2778,Z7490,Z2778,Z2778⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4755 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5623,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6514,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),(R (R Z7614 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,(R (R Z4848 u8 8) u72 72),Z560,Z560⟩,⟨Z1425,(R (R Z5821 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2332 45),Z6768,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3202,(R (R Z7769 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z5065 u39 39) u103 103),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1566 29),Z6084,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z6978,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3818,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1158,Z5439,Z1158,Z1158⟩,⟨(R Z1865 u108 108),Z6406,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2820,Z7516,Z2820,Z2820⟩⟩,⟨⟨Z472,(R (R Z4774 u8 8) u72 72),Z472,Z472⟩,⟨Z1336,(R (R Z5683 u39 39) u103 103),Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6560,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2985 124),(R (R Z7660 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4871 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1474 29),Z5956,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),Z6812,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3263,(R Z7811 u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5116,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u16 Z1620 16),(R (R Z6142 u44 44) u108 108),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2591 49),(R (R Z7121 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1005 20),Z5188,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1736 u33 33),(R (R Z6206 u44 44) u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u124 Z2671 124),(R (R Z7265 u44 44) u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z255,Z3878,Z255,Z255⟩,⟨Z1197,(R (R Z5484 u39 39) u103 103),Z1197,Z1197⟩,⟨Z1950,Z6444,Z1950,Z1950⟩,⟨Z2851,Z7552,Z2851,Z2851⟩⟩,⟨⟨Z507,(R (R Z4813 u8 8) u72 72),Z507,Z507⟩,⟨Z1370,(R (R Z5730 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2232,(R (R Z6636 u44 44) u108 108),Z2232,Z2232⟩,⟨(R u124 Z3034 124),(R Z7696 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4911,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),Z6008,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6855 u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5249,Z1108,Z1108⟩,⟨Z1801,Z6258,Z1801,Z1801⟩,⟨Z2762,(R (R Z7346 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z298,(R (R Z4740 u8 8) u72 72),Z298,Z298⟩,⟨Z1229,(R (R Z5564 u39 39) u103 103),Z1229,Z1229⟩,⟨Z2042,Z6482,Z2042,Z2042⟩,⟨Z2873,Z7583,Z2873,Z2873⟩⟩,⟨⟨Z544,(R (R Z4831 u8 8) u72 72),Z544,Z544⟩,⟨Z1409,Z5785,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7734 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z5011,Z776,Z776⟩,⟨(R u93 Z1533 93),Z6056,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6946,Z2522,Z2522⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R (R Z5288 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1834,Z6359,Z1834,Z1834⟩,⟨Z2783,Z7495,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4759 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z5633,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2082 u72 72),Z6526,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2942,Z7618,Z2942,Z2942⟩⟩,⟨⟨Z564,(R (R Z4852 u8 8) u72 72),Z564,Z564⟩,⟨Z1442,(R (R Z5833 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2336 45),Z6794,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),(R (R Z7778 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z926,Z5088,Z926,Z926⟩,⟨(R u93 Z1580 93),Z6096,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3827,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1171,(R (R Z5456 u39 39) u103 103),Z1171,Z1171⟩,⟨(R Z1869 u108 108),Z6412,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2834 u103 103),(R Z7521 u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z488,(R (R Z4779 u8 8) u72 72),Z488,Z488⟩,⟨Z1344,Z5700,Z1344,Z1344⟩,⟨Z2171,Z6578,Z2171,Z2171⟩,⟨Z2997,(R Z7666 u128 128),Z2997,Z2997⟩⟩,⟨⟨Z605,(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),Z605,Z605⟩,⟨(R u93 Z1485 93),Z5976,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6818,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3272,(R (R Z7819 u44 44) u108 108),Z3272,Z3272⟩⟩,⟨⟨(R Z988 u81 81),Z5123,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u16 Z1626 16),Z6152,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2605 113),Z7158,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1009 20),Z5217,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1755,Z6216,Z1755,Z1755⟩,⟨(R u113 Z2708 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3882,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1201,Z5505,Z1201,Z1201⟩,⟨Z1962,Z6454,Z1962,Z1962⟩,⟨Z2855,Z7567,Z2855,Z2855⟩⟩,⟨⟨Z511,(R (R Z4817 u8 8) u72 72),Z511,Z511⟩,⟨Z1383,Z5745,Z1383,Z1383⟩,⟨(R Z2238 u108 108),(R (R Z6644 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3051,Z7706,Z3051,Z3051⟩⟩,⟨⟨(R Z718 u80 80),Z4928,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z6016,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,Z5257,Z1117,Z1117⟩,⟨(R (R Z1814 u97 97) u103 103),Z6270,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2770,(R (R Z7377 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4745 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5604,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6494,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2882,Z7592,Z2882,Z2882⟩⟩,⟨⟨Z548,(R (R Z4838 u8 8) u72 72),Z548,Z548⟩,⟨Z1413,(R (R Z5795 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z6706 u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7748 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5032 u39 39) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1552,Z6066,Z1552,Z1552⟩,⟨(R u49 Z2527 49),Z6954,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,Z5294,Z1143,Z1143⟩,⟨Z1848,(R (R Z6374 u44 44) u108 108),Z1848,Z1848⟩,⟨Z2787,Z7501,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4764 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5649,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6538,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2969 u60 60),Z7633,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z568,(R (R Z4858 u8 8) u72 72),Z568,Z568⟩,⟨(R u124 Z1449 124),Z5849,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3216,(R (R Z7797 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5094 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z6120,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R (R Z7017 u44 44) u108 108),Z2575,Z2575⟩,Z3530⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3852,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1177,Z5464,Z1177,Z1177⟩,⟨(R u109 Z1905 109),Z6420,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2838 u103 103),Z7526,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z495,(R (R Z4799 u8 8) u72 72),Z495,Z495⟩,⟨Z1349,Z5713,Z1349,Z1349⟩,⟨Z2182,Z6592,Z2182,Z2182⟩,⟨Z3019,(R (R Z7670 u44 44) u108 108),Z3019,Z3019⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1489 93),Z5984,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6824,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3279,(R (R Z7824 u44 44) u108 108),Z3279,Z3279⟩⟩,⟨⟨(R u20 Z993 20),Z5146,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1654 u128 128),Z6162,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2615 113),Z7202,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z5226,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1761 u97 97),Z6241,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2731,(R Z7289 u128 128),Z2731,Z2731⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨(R u20 Z1206 20),Z5526,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1971,Z6462,Z1971,Z1971⟩,⟨Z2859,Z7572,Z2859,Z2859⟩⟩,⟨⟨Z522,(R (R Z4821 u8 8) u72 72),Z522,Z522⟩,⟨Z1395,Z5752,Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),(R (R Z7714 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z722,Z4962,Z722,Z722⟩,⟨(R u29 Z1509 29),Z6030,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6867 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1121,(R (R Z5277 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1819,(R Z6290 u128 128),Z1819,Z1819⟩,⟨Z2774,Z7383,Z2774,Z2774⟩⟩,⟨⟨Z343,(R (R Z4750 u8 8) u72 72),Z343,Z343⟩,⟨(R (R Z1253 u72 72) u84 84),Z5613,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2068,(R (R Z6506 u44 44) u108 108),Z2068,Z2068⟩,⟨Z2889,(R (R Z7605 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z556,(R (R Z4842 u8 8) u72 72),Z556,Z556⟩,⟨(R u20 Z1418 20),Z5806,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2326 109),Z6732,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3180,(R (R Z7752 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z790 16),Z5056,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1556 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),(R (R Z6964 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R (R Z5423 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1856,Z6394,Z1856,Z1856⟩,⟨(R Z2810 u39 39),Z7508,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,(R (R Z4770 u8 8) u72 72),Z455,Z455⟩,⟨Z1329,Z5659,Z1329,Z1329⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨(R u124 Z2975 124),(R (R Z7645 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4866 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1458 124),Z5868,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2360 109),Z6807,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3258 u128 128),Z7803,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z5100,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1594 93),Z6128,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z7082,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z5474,Z1181,Z1181⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,⟨Z2843,(R Z7538 u128 128),Z2843,Z2843⟩⟩,⟨⟨Z499,(R (R Z4803 u8 8) u72 72),Z499,Z499⟩,⟨Z1355,Z5720,Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R (R Z6602 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3025,(R Z7677 u128 128),Z3025,Z3025⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4887 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5992,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6833,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R (R (R Z7831 u44 44) u108 108) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5157 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6178,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2628,(R Z7214 u128 128),Z2628,Z2628⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29011 ok29011)
