import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s9251 : Store4 := (node (node (node (node (node (lf 1106053) (lf 16040911023) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 10939662432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9002857885867424645268) (lf 101165136543766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14430150867)) (node (node (lf 10537246859) (lf 1040481) (lf 10537246859) (lf 10537246859)) (node (lf 819750800901554310) (lf 85770363469852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12416639129) (lf 6789194543922755797030) (lf 12416639129) (lf 12416639129)) (lf 1810643)) (node (node (lf 86321931657349) (lf 3490079) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745468587) (lf 95665968250926) (lf 11745468587) (lf 11745468587)) (lf 4094074925) (lf 6376054815)) (node (node (lf 10330573028832560988180) (lf 3547567) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466419) (lf 8456634444) (lf 1466419) (lf 1466419)) (lf 8523341871) (lf 1990819))) (node (node (node (lf 11074117765) (lf 16443547829) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 10939777136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015642742935) (lf 91270471270436) (lf 105015642742935) (lf 105015642742935)) (lf 48934106488855)) (node (node (lf 1302671) (lf 794689) (lf 1302671) (lf 1302671)) (node (lf 8486322024707295297670) (lf 86868935573534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953526425) (lf 6510321693)) (node (node (lf 1237015) (lf 3506477) (lf 1237015) (lf 1237015)) (node (lf 6936768500368374268044) (lf 98964503003188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 499757) (lf 1826975)) (node (node (lf 972878684850651272) (lf 3514795) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638579237) (lf 117655261151318) (lf 31339638579237) (lf 31339638579237)) (lf 12953575583) (lf 15369543845))) (node (node (node (lf 11208351879) (lf 16577781975) (lf 11208351879) (lf 11208351879)) (node (lf 3557138469) (lf 83570400690200) (lf 3557138469) (lf 3557138469)) (node (lf 9076626847213796245654) (lf 127554355527716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076798002144061472918)) (node (node (lf 11879424137) (lf 3391773) (lf 11879424137) (lf 11879424137)) (node (lf 3825524745) (lf 819749698637578284) (lf 3825524745) (lf 3825524745)) (lf 1548467) (lf 761933)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010555477762724118670) (lf 100064014762038) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12953559197) (lf 1876163)) (node (node (lf 1302683) (lf 3391869) (lf 1302683) (lf 1302683)) (node (lf 31339638464533) (lf 90169080578056) (lf 31339638464533) (lf 31339638464533)) (lf 869299194305118384) (lf 15638249700))) (node (node (node (lf 10268778629) (lf 958573) (lf 10268778629) (lf 10268778629)) (node (lf 1026919682161262724) (lf 774704904257503260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 3825655833) (lf 129754184122416) (lf 3825655833) (lf 3825655833)) (lf 14564384981)) (node (node (lf 1220629) (lf 3522845) (lf 1220629) (lf 1220629)) (node (lf 7046733833) (lf 94566456623148) (lf 7046733833) (lf 7046733833)) (lf 1564827) (lf 6510338135)) (node (node (lf 100615582834823) (lf 3391803) (lf 100615582834823) (lf 100615582834823)) (node (lf 7583703087) (lf 7516979272) (lf 7583703087) (lf 7583703087)) (lf 4228309039) (lf 1892515)) (node (node (lf 10478164998020038606860) (lf 3506557) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 6936804533563976614036) (lf 8707610877302113878028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 106115490054320) (lf 130307833233580)))) (node (node (node (node (lf 7158066364012550996100) (lf 7584211049) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 13087146080) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 93694038668630720082395158) (lf 129752439291926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14430134419)) (node (node (lf 10537246853) (lf 1040449) (lf 10537246853) (lf 10537246853)) (node (lf 1035927981531652258) (lf 85770363600924) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115288703129) (lf 8707691956389057855526) (lf 106115288703129) (lf 106115288703129)) (lf 1827027)) (node (node (lf 99516339658901) (lf 3375405) (lf 99516339658901) (lf 99516339658901)) (node (lf 90671650296583557193433100) (lf 819754094670823476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 4094074909) (lf 8523603999)) (node (node (lf 84122774184073) (lf 3408215) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691421747) (lf 116555749523540) (lf 3691421747) (lf 3691421747)) (lf 8523341855) (lf 8929278100447367282850))) (node (node (node (lf 11074183301) (lf 16443416757) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 13087260784) (lf 1351843) (lf 1351843)) (node (lf 7010591510958326464662) (lf 101166076067876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 103367511432038939215151126)) (node (node (lf 1433743) (lf 3514795) (lf 1433743) (lf 1433743)) (node (lf 3825524773) (lf 86869875097630) (lf 3825524773) (lf 3825524773)) (lf 417835) (lf 6241820749)) (node (node (lf 30238650343447) (lf 3408175) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486540) (lf 98964503134260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 499741) (lf 1585320401457348696)) (node (node (lf 237595) (lf 3482023) (lf 237595) (lf 237595)) (node (lf 31339638579221) (lf 117656200675414) (lf 31339638579221) (lf 31339638579221)) (lf 12819292319) (lf 15638257831))) (node (node (node (lf 11208417415) (lf 16577650871) (lf 11208417415) (lf 11208417415)) (node (lf 810742502000967812) (lf 83571340214296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9076653869361651826838) (lf 101166210285606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332287348821)) (node (node (lf 1450125) (lf 3440925) (lf 1450125) (lf 1450125)) (node (lf 7046897703) (lf 94564443062316) (lf 7046897703) (lf 7046897703)) (lf 1548459) (lf 6241755165)) (node (node (lf 100615582834835) (lf 3408183) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651726) (lf 105560633245760) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12685058205) (lf 1876131)) (node (node (lf 1269907) (lf 3416479) (lf 1269907) (lf 1269907)) (node (lf 64325255864357) (lf 91268592222216) (lf 64325255864357) (lf 64325255864357)) (lf 106115624304824) (lf 7584194637))) (node (node (node (lf 83572078723204) (lf 1711431637323710524) (lf 83572078723204) (lf 83572078723204)) (node (lf 8412526040113556504708) (lf 783712103512260636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3825639449) (lf 127555697705016) (lf 3825639449) (lf 3825639449)) (lf 119311441764505)) (node (node (lf 29139004497941) (lf 3359007) (lf 29139004497941) (lf 29139004497941)) (node (lf 7046897673) (lf 819750796135940142) (lf 7046897673) (lf 7046897673)) (lf 2056383) (lf 8523620447)) (node (node (lf 118207768879239) (lf 3440955) (lf 118207768879239) (lf 118207768879239)) (node (lf 106114751783085) (lf 8456634440) (lf 106114751783085) (lf 106114751783085)) (lf 4228309023) (lf 1925315)) (node (node (lf 85837127663780156267462668) (lf 3539325) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9002857885867424759972) (lf 8707691946493453205524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15503909063) (lf 15906717868)))) (node (node (node (node (lf 10000343173) (lf 2007157) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459926) (lf 10939777120) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 93696104730989123407855654) (lf 6789194535126662774806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9002984002601856041108)) (node (node (lf 11611119757) (lf 925793) (lf 11611119757) (lf 11611119757)) (node (lf 1035923583015338118) (lf 810734802801426462) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12953526453) (lf 6510321741)) (node (node (lf 117108525703317) (lf 3391789) (lf 117108525703317) (lf 117108525703317)) (node (lf 90673421238059478307651620) (lf 819754096684089396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 499765) (lf 1827031)) (node (node (lf 828746454143238280) (lf 3375457) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170899) (lf 116556689047636) (lf 12148170899) (lf 12148170899)) (lf 12953575607) (lf 15906676901))) (node (node (node (lf 13221798021) (lf 2023543) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 810731502253277208) (lf 1368227) (lf 1368227)) (node (lf 9076653869361651925158) (lf 108862657576996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076798002144061571222)) (node (node (lf 11745353871) (lf 3424537) (lf 11745353871) (lf 11745353871)) (node (lf 2617548809) (lf 86869875228702) (lf 2617548809) (lf 2617548809)) (lf 11584834534455200006170) (lf 761941)) (node (node (lf 47830836387863) (lf 3375413) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 100063075106870) (lf 1433647) (lf 1433647)) (lf 12953559221) (lf 1892581)) (node (node (lf 253979) (lf 3449251) (lf 253979) (lf 253979)) (node (lf 64325255864371) (lf 117656200806486) (lf 64325255864371) (lf 64325255864371)) (lf 12819226783) (lf 16577781927))) (node (node (node (lf 13356032135) (lf 16577798361) (lf 13356032135) (lf 13356032135)) (node (lf 1026919682631049378) (lf 83571340345368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1515577) (lf 127554489745446) (lf 1515577) (lf 1515577)) (lf 48934106603593)) (node (node (lf 1450121) (lf 3473693) (lf 1450121) (lf 1450121)) (node (lf 3825508361) (lf 94565516967980) (lf 3825508361) (lf 3825508361)) (lf 1564851) (lf 761885)) (node (node (lf 118207768879251) (lf 3424567) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 105561572769856) (lf 1450033) (lf 1450033)) (lf 12684992669) (lf 1925351)) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 93089501971846011145191444) (lf 101164197019656) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 106115624304816) (lf 7584194605))) (node (node (node (lf 7453250302387237781643) (lf 14093884494345342271550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1368103) (lf 819740902544556060) (lf 1368103) (lf 1368103)) (node (lf 106115288719513) (lf 129757942218856) (lf 106115288719513) (lf 106115288719513)) (lf 14564384921)) (node (node (lf 46732801187861) (lf 3408159) (lf 46732801187861) (lf 46732801187861)) (node (lf 1400875) (lf 95665028595758) (lf 1400875) (lf 1400875)) (lf 9224227824150015983770) (lf 6510338079)) (node (node (lf 118209782161559) (lf 3473723) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953460911) (lf 7516979276) (lf 12953460911) (lf 12953460911)) (lf 8523341879) (lf 1925283)) (node (node (lf 846763051944411276) (lf 3383707) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9002857885867424759956) (lf 9002839851673342902292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1663115) (lf 15906668716)))) (node (node (node (node (lf 11074084997) (lf 7852433461) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459918) (lf 13087260768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 100617327796375) (lf 8707691947592964833302) (lf 100617327796375) (lf 100617327796375)) (lf 9003002018649834291348)) (node (node (lf 11745353871) (lf 925761) (lf 11745353871) (lf 11745353871)) (node (lf 1035927981061849222) (lf 963857190132301854) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12416622745) (lf 794717)) (node (node (lf 117110136316053) (lf 3457325) (lf 117110136316053) (lf 117110136316053)) (node (lf 90673421238059478307651596) (lf 98963563479092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 4094009373) (lf 14967038111)) (node (node (lf 972878684850667668) (lf 3408225) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1482805) (lf 116556689178708) (lf 1482805) (lf 1482805)) (lf 12953575599) (lf 16443547813))) (node (node (node (lf 10134560903) (lf 69826975031351) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 819738701508034584) (lf 1351717) (lf 1351717)) (node (lf 9076653869361651925142) (lf 118758262374436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076770979996205891734)) (node (node (lf 11879440521) (lf 3375389) (lf 11879440521) (lf 11879440521)) (node (lf 7046750245) (lf 810742499382820908) (lf 7046750245) (lf 7046750245)) (lf 1564861) (lf 6241820701)) (node (node (lf 47832447000599) (lf 3424565) (lf 47832447000599) (lf 47832447000599)) (node (lf 91277957943850287122169894) (lf 100064014630966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12953559213) (lf 1925349)) (node (node (lf 1286299) (lf 3375485) (lf 1286299) (lf 1286299)) (node (lf 64324987412501) (lf 8456634464) (lf 64324987412501) (lf 64324987412501)) (lf 869299194305118384) (lf 15503777959))) (node (node (node (lf 10268778631) (lf 135256306548920) (lf 10268778631) (lf 10268778631)) (node (lf 1026915284114751620) (lf 711654509474201628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 3825655861) (lf 129753513033766) (lf 3825655861) (lf 3825655861)) (lf 53332287348761)) (node (node (lf 7748434236364146507923) (lf 3490077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7046897701) (lf 94566456492076) (lf 7046897701) (lf 7046897701)) (lf 1564843) (lf 14832803997)) (node (node (lf 100615985504407) (lf 3359035) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719405) (lf 105561572900928) (lf 3288719405) (lf 3288719405)) (lf 1564735) (lf 1892547)) (node (node (lf 10478164998020038606868) (lf 3473789) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 93091568025198314593337380) (lf 127552476479496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 106115624272048) (lf 7315497005))) (node (node (node (lf 42334217805837) (lf 1040497) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691372583) (lf 85769423945756) (lf 3691372583) (lf 3691372583)) (node (lf 12953526455) (lf 8707691955289546227748) (lf 12953526455) (lf 12953526455)) (lf 14564368537)) (node (node (lf 99516071190675) (lf 3440927) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154485291) (lf 95665968119854) (lf 3154485291) (lf 3154485291)) (lf 1548349) (lf 8523604055)) (node (node (lf 10330428896601853558792) (lf 3506491) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953460909) (lf 8456503372) (lf 12953460909) (lf 12953460909)) (lf 4228243487) (lf 1990851)) (node (node (lf 990895282651873428) (lf 3408255) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9002839869819446395028) (lf 90170020102166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5839167571) (lf 69826572574767)))))
set_option maxRecDepth 524288 in
private def p9251 : Prog := (q (q (ReplayFast.packedGroup 6 0x7605b80e905de0a7c15482b5057a0b340a181c3017e045c071805f011a018c148823d04a608bc0d18081020a01dc1748049041a0404171401981fe059401480e90032045400e81c702ee04fc0a780d501ba00bc01e82a1052e0a6414d8163038600c201ec21f056e0afc04880bf036a07d4058827301e608c40768277025500c60ff8115012203f405f80c50486091406d402f81aa0bbc14f82a9056a0af40b180bf036a038404c401d8032046c11140198032047c0bb4019805203a406a80df01ba02ec08e81c7027e04cc00c801d057e0a8415b80b1017e02440da81f504e6090c124823100fe09dc09580ef00f6007c16f401d81be02ec08e81c70266087c00cc29f012a0a0c1408039007a0b8c0cf806700d2014c02c802f0062006400e409582ba03440f4809501120bf410c82fa81c3007c16e40d1839e03f418f40bb81ba037c06a80bb05de0afc15082b70526050c048803b04e607f413840bb843e037406f8029053e0aa40ae8291057a0ad40b180bf013603840b2811f01a1017e071803b01760664056805e8177038c0a1803b0176054c07a419982c6012c0cc40f3828606d40fa8063048609bc079812a805307240b480288333034c05d40d185de0a7c15482c70522058c0e180d1045e08dc134808103ce0752074c06b00da0a5a04cc06b01d2026403d4171822e09b20aec0910569017e0ae81c30096017c04040f182ca03c206dc27f0496087410680da825b056c0b182ce811b02fc0a0808c8257051410d410d8426066410b40fd81fa07cc0e040fd81fa0ad204dc03b028601ac04d80f481a3050c068829081e3047c0b840db8256038408640d1807609c2061c0db00c6040c05e809d01a1026607880eb0132030a074c14101d1026e096809a816f02dc15d815d057d0186030823281d308bc11a8063046203a2086c10d013a033a074c12b01d2030a07fc2c7043e0b2202ec21300ba03fa080c1c5020101de0a181af007a01da0d1c15b0345054e096823e815f02bc161811b051d02be08c81170519024e057831a8013054c00440078126001c07c41e780920982004c043001206aa0c0c14d032103f60fb82dc81a708b4081409381f203f404940a7814e004c06840a7814e034a030c1ef00c1002607e800901f10586102818081fb03e40f380fc803b0074001405f847e07bc02f415983fa031a05bc15902c20b3a05ac1fd018502c60af8161055502be0578312814f080405380d08153052c13840a5814a02d40588308814b0bcc05582f080af0674054401180ae00440fc4083816e0c22008c10f03da029400880828177070c11340a984ba02a403a80130221011e10580470175060604780fa81ff067407f8015030109ce0fa80bf018906560c5827082ff06540bf426d813e0c4a0fec2310469078e140828303c507060fa82b2834701440e0808082db011c0c2408b828607f2038c14700e101160a88044805b0724016400d801a068a03cc00d011501c60d98078805b05b4016807084d700940d54269838201340404029805209a20fcc05702d6042a0eac2e9043e0baa050c1d503f1005600a80a084c3084c0874079803e01e212fc1a903f906ae0a981aa84bb07b403e4251825209420d8c14d024605ca0bec01100e900760be801c8357010c0374187828e06ac103818704f606c2121c0630486031212dc12502e50966183832303cb004c03a409583ca025212bc151047103de13a80f684ab06c413c807a84a305440b9424f849201fc03d41b183ee06c410d416f82ca05ba060c0c100560342116c22d047d0106012806f01960324020809783ca025a082c09f0209091e0948176847704940bb423982ca047c0b941fd807601da0fdc0dd02ce05d20d5c1410356007c01e807a83d707ac03e408980160222000c0950112073400080a4838f059408e8172810b071c04240098012024a0f4c1e7012900de02a8036834707a404941a1800e02220b7c11d02dd02661188098833707b4052419182ce05ca0c7c16901050626186830f03120bfa0c6c021000501de035807680f301ac03c407b80d601ea040c06d0101061e1308238825b09b4127408d84e6023206dc27d04a1028e12f812c8137096c096409984ba04b2046c2590259022e045809a80e7059c06d403780e600da03ec08d014501be037807c812f022c04c409581160252049c08b012d0226045809280e301c4044408380e2020a054c0150151018e13e82570259006e031801a830b06140d081868303084c08840a7811a029a089c18b047904460c781a3032104060cd8181031903fe0888135022502ee080813101fd02e60fd80b9062202d418d40b9817202ec18541fb85ee0bd405b82f0839f07f40e781fa846309ac123409b83d2026a116c26d04a9021e0b68086844f01b40ad804b01010216038808484470a4410f829282f305e416a821f05a505e6113822305dd05de0bc812f02ed036e06d823083df09b411640a5811a0292050c08d03de029203ac08d0141007603a801c836f08ec13e8264808b06dc0224087839201c40168086815302340f780a8864b05440ba424584e6091213ac24f04da09d213cc07f04f108c60a7816e831709cc118417f82fe062a138c06b036a01da134c071010d09061398270846f09f411d422b84d2090203fc22b046d0116037804500fd) (ReplayFast.packedGroup 6 0xa6014805c809b025c0f2404582ee037c0e7803704b100b610f802c800f001c03440138026002c0228180808f051c12780c6808b049400540138046087c0094043839a0282020c05d01be091a01fc12900b900ee06f805c8003000401d4037800203f201ac001059d00c600082e4805f0004154402d80020a4a015c0010521009e00082b4804b0004150402380020af2010c00105b90076000829e80330004155401780020bba00ac00105bd004e00082be8023000415b400f800201ca005c001003100160b480848003016c007817700b6002c0008004801f016c00581250021001606e80050021002e073800b00b6020c1238129033a037c06e802b00ae00d403d400b80ea0006000805b02ce037403f8011001e000402d800b01ba091c05680210162065c02681a90059002e0b380dd03f605dc099811f004d0006000800a8023089402c4001844a0884007805b0026071c08e81310022026402c80b1004201b40b2803103720ae4048801d0092042c0878015000202940c48017042a02e200ec09102be008c01b8063005e0c2a009c05b002601b4043824701be003c01080b100b2003403180930326057c0d480510039004e009806d0162009404940138252004c03681710125009608b8024806f057c03580810082014a012c15f00e1003e005805b02a2094402281c7006e04a40078135034e018c0048225044202a416582b901c6045c0a08024806f037c1928137007d00c60a78060805f01e404481e900dd00ae04481a100d1009610381f7012202da011c1bd008e01da005c0250159001603a805b001e002c091806d0116000c0108057044a001411082b8800b0674091817701aa06c409a814d017e051c01b808f006203e4015807b0412001402a81f08043089404a4003805e010c0d580210046026c001801700c9022e06f8176810f00a402d407380320172038c0e3013e068c02880d280c3037c0b74041847a03ac046403b857e027c167401182d6004201bc01f016a01c2016c11b005a022a012c00f00b600a4012402d80760182012c083016201d40cb804d005a01740d2801d02ae057c0b18041004900b6058808300ea01340cb8037005a021c0d281cb003a058c0394087816201740438099829a08e2043c04d032e06940e5801d04ce058c0c580a3010d00b6058808300ea01340cb8037034a01740a780b101be00b204ac2210545021e11282a2805b00740ab80f100fe00740b181cb003a00b40ad829c805b099c0c5808b01320a92013c027014e00b2041c00b001f0884007404181ba0c92005c00b010e02b402d800b02ce0374192804080e7099413382370316089c0414041801603740b38221044a02bc03f82cb054606f401d8041045e08dc11382d1023e01cc15c8187012a0b9c102810c8147022c03882ae8133099413382370316089c04582c48017002c036c221004b0894160400b834e0884005800f844a0b82005c22100b6002c01480ae8017016c05682210016073c00780d5044a0ae405f81f702920094151815104720b44025809f0606079418b402580e2007c0ac400f844a0ae40fb80d70631002e0af80ad01be053c07881bd00da08941688227047a08ac0c5823b01be053c07882d105960514071808b01460a8c05e8151004a0264005800e81070a7403882b080bb016c0bc405780ba015a015c02b015602cc04140ab862202ac18a4063844a018a05bc0f70255016e1148221044a0b5a02ac17b04220442001c05b00aa000a058c221015f089415640ad8442089414a409d85d20884176407584420894176401382fa01d4009818e8137027404d40038006027604e81dd03b2074c0f08285043e078a04ec22504420a2204bc109020e04f201fc26b007d02560d9809c807b053404a400d807a003404b409982aa026202ec12100b902a6166809384420b4200ec1bd003a072a001c093000502960cd810f00e902760a5801f04a9026e04980230319026601280c8812f082c0cf816c812b05a412d407b814a01ea049c1db03ae07440ef809303c6087c1434093844a0884145407f829a05d2037c19f0309006e16d822105b1003e0a8806e800b003c002801a80f70c2c18980ad05e9019e171806384420b9a02fc2c700b308841654031829a00c40b940538152011e08980808083050c12f403f82aa010201ec127008d00be01f802e806f06ec0de81b9054d00c609a812f01f500be0c180e5006d00ae049830a803b06dc040401981fe00640a8801d05de00a415581fb00da0afc0af825700560afc16780e301b20adc0488141017e00f200ec21f0032054401482a903f601b40b182bd04ae0b34071801d0057009406f806f064a04dc064800b8196002c04b401d82ba0ad40a080d7017e03f4121401981fe0064014801d0062014c15082ab059e04b408b802b00b200bc1238292805f038c025802f0205016604e809f057e059c060402f8076050c0ca82528057091c15b8091059e038c08b8029055604b4150814301d200bc1498167005600ec02580f501860932029c21f0063007400c802905de0a7c15482cd022e017c1238290803b006401480e901aa037c06e80b7003a00c415082b7057e0b3c0a18091017e038c01ec1f5048500c6014801901be037410f801c805f02dc057821f05420adc14982bf059e024405f80e30135)) (q (ReplayFast.packedGroup 3 0x5400f803305f100161238321023200b2001c05d0006039c005400380be0174001802b00a602a408c8005024a053418081910046014c05481e504d90016001802b00a602a4024804b009e00bc002809c800700fc00b8003013a06fc02980a9041e017402b80d50026003c01d800d029a00f40d88067005e04d4028801d04c605fc00d401d835a009c05f8037000f0904122814904360584062400380ba004c0208027017e015402e800b033a00340018067003a06bc0058003003a053402081b1026a001c01c8027004200dc00f804680ab010402a4057848e017202ac0d7004d014e007809900b90046013821f0021) (q (ReplayFast.packedGroup 2 0x4dc09c813b02ca049410f8035000200640038247000a00b4026804b02320c12003c029043e00640668165000200d40058125000e00b402581190089001e01d8011017e07d410f80cd02ca0004005812502ae04d406c814d001a00240188025035a001c12580cf0406005403e81eb00860c7200ac03b039e) (ReplayFast.packedGroup 0 0xc02e800f024a0534009817301b2002c0a680cd0052))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9251 : (runProg 5 (evenMask 217) (s9251,get4 s9251 0) p9251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  intro h16 h20 h62 h64 h72 h80 h84 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s9251 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u103 Z2832 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R (R Z4694 u112 112) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1359,(R (R Z7296 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2110 109)⟩,⟨⟨(R u72 Z275 72),(R u64 (R u62 Z3267 62) 64),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z983 u84 84),(R (R Z5186 u112 112) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u124 Z1449 124),Z7567,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2314 109)⟩,⟨⟨Z496,Z3465,Z496,Z496⟩,⟨(R u93 Z1070 93),(R (R Z5583 u120 120) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u29 Z1505 29),(R u45 Z2395 45)⟩,⟨⟨(R Z588 u16 16),Z3620,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1254,(R (R (R Z5813 u102 102) u120 120) u127 127),Z1254,Z1254⟩,(R u29 Z1568 29),(R u113 Z2519 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z2987 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z776,(R (R Z4718 u120 120) u127 127),Z776,Z776⟩,⟨Z1403,(R (R Z7398 u16 16) u80 80),Z1403,Z1403⟩,Z2198⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R u64 (R u62 Z3280 62) 64),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z988,(R (R Z5303 u112 112) u120 120),Z988,Z988⟩,(R u124 Z1458 124),(R u45 Z2333 45)⟩,⟨⟨Z512,Z3533,Z512,Z512⟩,⟨Z1142,(R (R Z5646 u112 112) u127 127),Z1142,Z1142⟩,(R u62 (R u29 Z1509 29) 62),(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨(R Z617 u80 80),Z3763,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1309,(R (R Z5853 u112 112) u120 120),Z1309,Z1309⟩,(R u93 Z1582 93),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3033 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z894 20),(R (R Z5047 u112 112) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1410,(R (R Z7405 u16 16) u80 80),Z1410,Z1410⟩,Z2240⟩,⟨⟨(R u72 Z391 72),Z3452,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u20 Z997 20),(R Z5453 u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,(R u93 Z1485 93),(R u62 (R u45 Z2337 45) 62)⟩,⟨⟨Z531,Z3572,Z531,Z531⟩,⟨Z1195,(R (R Z5704 u120 120) u127 127),Z1195,Z1195⟩,(R u93 Z1529 93),(R u113 Z2509 113)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3874,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1321,(R (R Z6779 u16 16) u80 80),Z1321,Z1321⟩,(R Z1654 u128 128),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R u64 (R u62 Z3169 62) 64),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z933 u84 84),(R Z5097 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u20 Z1421 20),(R (R Z7429 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u124 Z2271 124)⟩,⟨⟨Z459,Z3458,Z459,Z459⟩,⟨(R u20 Z1005 20),(R (R Z5505 u120 120) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u93 Z1491 93),(R u45 Z2383 45)⟩,⟨⟨Z546,Z3591,Z546,Z546⟩,⟨(R u20 Z1208 20),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u29 Z1564 29),(R u113 Z2514 113)⟩,⟨⟨(R Z695 u16 16),Z3878,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1354,Z6966,Z1354,Z1354⟩,(R (R Z1658 u80 80) u128 128),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u64 Z2845 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),(R (R Z4696 u112 112) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1381,(R (R Z7302 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2122 109)⟩,⟨⟨(R u72 Z284 72),(R u64 (R u62 Z3268 62) 64),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z984 u84 84),(R (R Z5189 u120 120) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1451,Z7583,Z1451,Z1451⟩,(R u109 Z2318 109)⟩,⟨⟨Z497,Z3527,Z497,Z497⟩,⟨Z1116,(R Z5593 u112 112),Z1116,Z1116⟩,(R u29 Z1506 29),(R u45 Z2398 45)⟩,⟨⟨Z593,Z3718,Z593,Z593⟩,⟨(R u29 Z1255 29),(R (R Z5843 u112 112) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u29 Z1569 29),(R u113 Z2521 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2988 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4720 u120 120) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1407,(R (R Z7400 u16 16) u80 80),Z1407,Z1407⟩,Z2212⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3337,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u20 Z991 20),(R (R Z5306 u112 112) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,(R u29 Z1477 29),(R u45 Z2334 45)⟩,⟨⟨Z518,Z3538,Z518,Z518⟩,⟨Z1145,(R (R Z5649 u120 120) u127 127),Z1145,Z1145⟩,(R u62 (R u29 Z1510 29) 62),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3830,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1310,(R (R Z5856 u112 112) u127 127),Z1310,Z1310⟩,(R u93 Z1591 93),(R u113 Z2605 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3035 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z930 u84 84),(R (R Z5050 u112 112) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1411,(R (R Z7412 u16 16) u80 80),Z1411,Z1411⟩,Z2243⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3454,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u20 Z998 20),(R (R Z5476 u102 102) u112 112),(R u20 Z998 20),(R u20 Z998 20)⟩,(R u93 Z1486 93),(R u45 Z2338 45)⟩,⟨⟨Z541,Z3574,Z541,Z541⟩,⟨Z1198,(R (R Z5743 u112 112) u120 120),Z1198,Z1198⟩,(R u93 Z1532 93),(R u113 Z2510 113)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3875,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1322,(R (R Z6780 u16 16) u80 80),Z1322,Z1322⟩,(R (R Z1655 u80 80) u128 128),(R u62 Z2748 62)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R u62 (R Z3183 u61 61) 62),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z934,(R Z5110 u112 112),Z934,Z934⟩,⟨(R u20 Z1427 20),(R (R Z7438 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,Z2272⟩,⟨⟨Z471,Z3460,Z471,Z471⟩,⟨(R u20 Z1009 20),(R Z5527 u112 112),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u93 Z1492 93),(R u45 Z2385 45)⟩,⟨⟨Z547,Z3593,Z547,Z547⟩,⟨Z1229,(R (R (R Z5785 u100 100) u120 120) u127 127),Z1229,Z1229⟩,(R u29 Z1565 29),(R u113 Z2516 113)⟩,⟨⟨Z696,Z3879,Z696,Z696⟩,⟨Z1355,Z7243,Z1355,Z1355⟩,(R u103 Z1808 103),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2946,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),(R (R Z4706 u112 112) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1382,Z7332,Z1382,Z1382⟩,Z2186⟩,⟨⟨(R u72 Z287 72),(R u64 (R u62 Z3278 62) 64),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z985 u84 84),(R Z5246 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,(R u124 Z1452 124),(R u45 Z2331 45)⟩,⟨⟨Z498,Z3528,Z498,Z498⟩,⟨Z1117,(R Z5597 u127 127),Z1117,Z1117⟩,(R u62 (R u29 Z1507 29) 62),(R u109 (R u103 Z2419 103) 109)⟩,⟨⟨(R Z612 u80 80),Z3758,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z5846 u112 112) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u93 Z1580 93),(R u113 Z2555 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2999,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4986 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1408,(R (R Z7402 u16 16) u80 80),Z1408,Z1408⟩,Z2238⟩,⟨⟨(R u103 Z346 103),Z3434,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z992 20),(R (R Z5309 u120 120) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R u29 Z1483 29) u61 61),(R u62 (R u45 Z2335 45) 62)⟩,⟨⟨Z519,Z3563,Z519,Z519⟩,⟨Z1148,(R (R Z5698 u112 112) u120 120),Z1148,Z1148⟩,(R u93 Z1527 93),(R u113 Z2506 113)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3861,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1311,(R (R Z5859 u120 120) u127 127),Z1311,Z1311⟩,(R u93 Z1593 93),(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z3086 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z931 u84 84),(R (R Z5053 u120 120) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1413,(R (R Z7417 u16 16) u80 80),Z1413,Z1413⟩,Z2244⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3455,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u20 Z1003 20),(R (R Z5499 u112 112) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u93 Z1489 93),(R u62 (R u45 Z2339 45) 62)⟩,⟨⟨Z542,Z3575,Z542,Z542⟩,⟨Z1201,(R (R Z5746 u112 112) u127 127),Z1201,Z1201⟩,(R u93 Z1534 93),(R u113 Z2511 113)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3876,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1328,(R (R Z6782 u16 16) u80 80),Z1328,Z1328⟩,(R (R Z1656 u80 80) u128 128),(R u62 Z2749 62)⟩⟩,⟨⟨⟨Z244,(R Z3237 u61 61),Z244,Z244⟩,⟨Z936,(R Z5137 u127 127),Z936,Z936⟩,⟨Z1445,(R (R Z7474 u16 16) u80 80),Z1445,Z1445⟩,(R u124 Z2278 124)⟩,⟨⟨Z478,Z3462,Z478,Z478⟩,⟨Z1042,(R (R Z5577 u112 112) u120 120),Z1042,Z1042⟩,(R u93 Z1499 93),(R u45 Z2386 45)⟩,⟨⟨Z548,Z3594,Z548,Z548⟩,⟨(R u72 Z1235 72),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u29 Z1566 29),(R u113 Z2517 113)⟩,⟨⟨(R Z718 u80 80),Z3881,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1356,Z7245,Z1356,Z1356⟩,(R u109 (R u103 Z1912 103) 109),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u62 Z2965 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),(R (R Z4708 u112 112) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1400,Z7348,Z1400,Z1400⟩,Z2188⟩,⟨⟨(R u72 Z334 72),(R u64 (R u62 Z3279 62) 64),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z986 u84 84),(R Z5302 u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u124 Z1455 124),(R u62 (R u45 Z2332 45) 62)⟩,⟨⟨Z501,Z3531,Z501,Z501⟩,⟨Z1119,(R (R Z5643 u112 112) u120 120),Z1119,Z1119⟩,(R u29 Z1508 29),(R u109 Z2421 109)⟩,⟨⟨(R Z614 u80 80),Z3759,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1307,(R (R Z5849 u120 120) u127 127),Z1307,Z1307⟩,(R u93 Z1581 93),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3018,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,(R Z4997 u112 112),Z883,Z883⟩,⟨Z1409,(R (R Z7404 u16 16) u80 80),Z1409,Z1409⟩,Z2239⟩,⟨⟨(R u72 Z385 72),Z3451,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u20 Z993 20),(R Z5442 u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u93 Z1484 93),(R u45 Z2336 45)⟩,⟨⟨Z522,Z3566,Z522,Z522⟩,⟨Z1170,(R (R Z5701 u112 112) u127 127),Z1170,Z1170⟩,(R u93 Z1528 93),(R u113 Z2507 113)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3873,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1317,(R (R (R Z5865 u112 112) u120 120) u127 127),Z1317,Z1317⟩,(R Z1653 u80 80),(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R u124 Z3101 124) u128 128),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z932 u84 84),(R Z5068 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u20 Z1415 20),(R (R Z7418 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2249⟩,⟨⟨Z455,Z3456,Z455,Z455⟩,⟨(R u20 Z1004 20),(R (R Z5502 u112 112) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u93 Z1490 93),(R u109 Z2362 109)⟩,⟨⟨Z544,Z3589,Z544,Z544⟩,⟨(R u20 Z1202 20),(R (R Z5749 u120 120) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z1553,(R u113 Z2513 113)⟩,⟨⟨(R Z694 u16 16),Z3877,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1329,(R (R Z6787 u16 16) u80 80),Z1329,Z1329⟩,(R (R Z1657 u80 80) u128 128),(R u62 Z2754 62)⟩⟩,⟨⟨⟨Z267,(R u64 (R u62 Z3266 62) 64),Z267,Z267⟩,⟨(R u20 Z941 20),(R (R Z5183 u112 112) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u124 Z1446 124),Z7517,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u124 Z2284 124)⟩,⟨⟨Z488,Z3463,Z488,Z488⟩,⟨(R u29 Z1044 29),(R (R Z5580 u112 112) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1500,(R u45 Z2394 45)⟩,⟨⟨(R Z586 u16 16),Z3595,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u72 Z1241 72),(R (R (R Z5810 u102 102) u112 112) u127 127),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u29 Z1567 29),(R u113 Z2518 113)⟩,⟨⟨(R Z720 u80 80),Z3882,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1357,(R (R Z7293 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2084 45),Z2796⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9251 ok9251)
