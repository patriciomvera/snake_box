import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369916772382) (lf 57349) (lf 57349)) (node (lf 90671650296583557193433100) (lf 1080956280149770270) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353741) (lf 117659959459926) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017710) (lf 1130538762775740532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 110512261111943) (lf 963865983540641827) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607917) (lf 963857187447881758) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288983) (lf 123157517140064) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 8781316789903305113614) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12147925125) (lf 112163273277516) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 1008918477992099916) (lf 1564735) (lf 1564735)) (node (lf 193520556802136) (lf 8265105231896812109908) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408145) (lf 936857584211116054) (lf 3408145) (lf 3408145))) (node (node (lf 1315106069726666786) (lf 963865983540641808) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 57729259986953) (lf 9371900847131911159852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 138002669158422) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 9076861041537218084932) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 107212987547678) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 819750800296624158) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8929188018558074372242) (lf 1008918478797406284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194349) (lf 738665111585325064) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 139650057658494) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 1080950780309930014) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 1008918479602712652) (lf 680011) (lf 680011)) (node (lf 1693418338862825560) (lf 9076590795872761413646) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 819742003734659206) (lf 123158389555296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581233) (lf 139649252049020) (lf 1581233) (lf 1581233)) (node (lf 1990891) (lf 1130494775062216712) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 1107975676206186532) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 12214452240) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 1144013273076580398) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992018976014504) (lf 138002669289510) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3244397) (lf 134154378182744) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221568645) (lf 109964250382408) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 954862087652933662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364932) (lf 1144037462735044704) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1990771) (lf 1098992667415445512) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 112163273834572) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 963865989043896366) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389402717) (lf 1080981571198910550) (lf 8389402717) (lf 8389402717)) (node (lf 17114783983) (lf 9003056021156922195982) (lf 17114783983) (lf 17114783983))) (node (node (lf 253979) (lf 954849988058529808) (lf 253979) (lf 253979)) (node (lf 112713432342661) (lf 98967589863468) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 138002669076492) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 936856486444302384) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 112155421147152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153092) (lf 1080969475363045422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792233005) (lf 138001863344196) (lf 68726792233005) (lf 68726792233005)) (node (lf 3219847) (lf 9076861061328427384936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 107213927071788) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 918839887703670814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 1008918478931624012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706416484532) (lf 936845488911941644) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 26939175837705) (lf 139650862661699) (lf 26939175837705) (lf 26939175837705)) (node (lf 2056381) (lf 139650191917182) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 963882478765523020) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 738672808166719510) (lf 3227907) (lf 3227907))) (node (node (lf 12819095695) (lf 100067101212688) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821735768159698950) (lf 963875884916981804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 137998239465486) (lf 7449927751) (lf 7449927751)) (node (lf 3457359) (lf 9076843016143592292400) (lf 3457359) (lf 3457359))) (node (node (lf 1044931881915941000) (lf 1144031961552699408) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132676) (lf 8855392014166615818286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574827) (lf 138004682899566) (lf 69826572574827) (lf 69826572574827)) (lf 107214061027344)))) (node (node (node (node (lf 1106053) (lf 878297595452440606) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 810742501530239006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131955422757064) (lf 139650192015486) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144045712696983726) (lf 936826796945555464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 900812293645844612) (lf 1080971124630487086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 1144001175227056158) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 139650191573116) (lf 6510288981) (lf 6510288981)) (node (lf 1144050110474928310) (lf 936831195394785294) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 954862087049461892) (lf 8322138179) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575607) (lf 11275305038) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 1080980467123880020) (lf 15101305041) (lf 15101305041)) (node (lf 3424537) (lf 1062931982679998486) (lf 3424537) (lf 3424537))) (node (node (lf 95119098552453) (lf 1144009971319816208) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 1008900882853265452) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 1130537656955863062) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539297) (lf 1071971073811923014) (lf 3539297) (lf 3539297)))) (node (node (node (lf 872488965) (lf 1008893184392585246) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 783713201815928862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 116560312827982) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194321) (lf 792708307113869320) (lf 16175194321) (lf 16175194321))) (node (node (lf 9887652990688889487364) (lf 109964250497096) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098981675319574692) (lf 100067102228524) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 116561118134350) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 8781541969884674048014) (lf 2056435) (lf 2056435))) (node (node (lf 963870386419851398) (lf 131954482577520) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 138002669043720) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 936856485773213734) (lf 3391789) (lf 3391789))) (node (node (lf 1324114368157466630) (lf 12214829072) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1044949476249747592) (lf 954863188238303278) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059)) (node (lf 3244399) (lf 1099005866386817128) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 123156577935456) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 98966650716190) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002017000365523092) (lf 109964049170504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 1098953083654438920) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863553039) (lf 116561118134339) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974220062870) (lf 12886376616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 131954281250928) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 675621313871790100) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1810581) (lf 86869740339216) (lf 1810581) (lf 1810581)) (node (lf 117111747289221) (lf 105565331488812) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1130533258238197772) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 8781541988576371720240) (lf 3293509) (lf 3293509))) (node (node (lf 97318121824393) (lf 117653516173328) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285601103884) (lf 7822320302841473335342) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307900154029) (lf 1130538759554515012) (lf 130307900154029) (lf 130307900154029)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 107213927448620) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688721) (lf 1080969474289303582) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653068487) (lf 123157516910670) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800691) (lf 936857583540027404) (lf 8523800691) (lf 8523800691))) (node (node (lf 1225005488064790536) (lf 954873085252239432) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1466539) (lf 117660630450262) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 1080976069077368908) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 936839992024809494) (lf 3482023) (lf 3482023))) (node (node (lf 15101075615) (lf 954857684640038928) (lf 15101075615) (lf 15101075615)) (node (lf 127008023044231) (lf 1144019870012129324) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1130537656418992142) (lf 6912794663) (lf 6912794663)) (node (lf 3424597) (lf 891820484265033796) (lf 3424597) (lf 3424597))) (node (node (lf 11611234443) (lf 131949717749776) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 8855401021365870575662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 138004547862616) (lf 69826438324303) (lf 69826438324303)) (lf 13087801360)))) (node (node (node (node (lf 1597573) (lf 105564056305694) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 774706002561171486) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 116561118920788) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 936830095480487944) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1138699) (lf 12886376515) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 954849990743326750) (lf 16308936883) (lf 16308936883)) (node (lf 6510288969) (lf 963880284305670216) (lf 6510288969) (lf 6510288969)) (node (lf 974965) (lf 936839991487938574) (lf 974965) (lf 974965))) (node (node (lf 5838725143) (lf 1008922877850550356) (lf 5838725143) (lf 5838725143)) (node (lf 12819292319) (lf 1080980470076670036) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 9372026971011221946454) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 792723700276658212) (lf 3473695) (lf 3473695))) (node (node (lf 125905424130181) (lf 116560312827920) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147973) (lf 100067639148590) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 1130511269615927332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260771) (lf 1071965570348023878) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2483134469) (lf 89620801880094) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 8855220868584682405918) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 139650057355342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177937) (lf 8560172030501967134728) (lf 16175177937) (lf 16175177937))) (node (node (lf 11610988683) (lf 123157517459552) (lf 11610988683) (lf 11610988683)) (node (lf 1098981675319459988) (lf 954857690277511212) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 12885917774) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 1062963870799069198) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 188425) (lf 139651063988348) (lf 188425) (lf 188425)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1130533257969762312) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 114360350081062) (lf 3457327) (lf 3457327))) (node (node (lf 100616656707719) (lf 12885540880) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302214667) (lf 100067236085806) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 138002669371440) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457393) (lf 1108015264664830060) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1006706695) (lf 139649252352126) (lf 1006706695) (lf 1006706695)) (node (lf 105015105872015) (lf 100066161967134) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106488855) (lf 117660630564950) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 639588118806249484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 123158187999299) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499739) (lf 131953476305008) (lf 499739) (lf 499739)) (node (lf 1810645) (lf 1144024264971616328) (lf 1810645) (lf 1810645)) (node (lf 16175079617) (lf 8707655917696434176020) (lf 16175079617) (lf 16175079617))) (node (node (lf 1302559) (lf 12886278160) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 1008906383632629804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1130485979371716622) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 1071971072335527984) (lf 3293511) (lf 3293511))) (node (node (lf 128104984289445) (lf 139646433083408) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 918829989817319470) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1130531063107223622) (lf 130307497500845) (lf 130307497500845)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 107214598946862) (lf 11208417415) (lf 11208417415)) (node (lf 97318524526761) (lf 9371846796239801221150) (lf 97318524526761) (lf 97318524526761)) (node (lf 999917328870719638) (lf 1008922876978135124) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798732086116386390102) (lf 1062963870664851468) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 109964250021960) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 139650863005822) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 116556554731598) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 792716003695263766) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 94566321848336) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 9371864818334892130348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 138002669142036) (lf 15638257831) (lf 15638257831)) (node (lf 3539287) (lf 1044949475913433156) (lf 3539287) (lf 3539287))) (node (node (lf 15771984011) (lf 98967322083358) (lf 15771984011) (lf 15771984011)) (node (lf 61028197523471) (lf 1008901982364893230) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 1130533264412213352) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13086867472)))) (node (node (node (node (lf 1597575) (lf 900827138461597726) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 8855211861385427648542) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 12886376572) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171696) (lf 7305586267904576503816) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11476770955) (lf 117659825102934) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 9371909846634584522782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761939) (lf 1144024269400817736) (lf 761939) (lf 761939)) (node (lf 7852597337) (lf 792711605648752654) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615985488007) (lf 117660831416406) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 117659019477078) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 1130480481410842632) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 9076689887159191650340) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436549) (lf 12080611344) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 963869287981432878) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461608) (lf 1130534359360454692) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211625) (lf 9076861042636729712710) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630814725) (lf 1144021518340046878) (lf 4630814725) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 105565197156382) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 117112149942421) (lf 1080981570393604182) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145137) (lf 114358336815112) (lf 16175145137) (lf 16175145137))) (node (node (lf 13758472325) (lf 109964049014856) (lf 13758472325) (lf 13758472325)) (node (lf 105015642742935) (lf 105564794585134) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967398977738) (lf 1080980471687282772) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14093884496544902529118) (lf 1044913185855569934) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972860937) (lf 100066161573904) (lf 5972860937) (lf 5972860937)) (node (lf 97926681079912863791333380) (lf 100067639132204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1130493675819008012) (lf 7315693605) (lf 7315693605)) (node (lf 3277107) (lf 1107999868683468838) (lf 3277107) (lf 3277107))) (node (node (lf 127005875364007) (lf 131954281152528) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053954476615417994) (lf 105564793847854) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 1130538758212337712) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309943) (lf 1108013059601662040) (lf 3309943) (lf 3309943)))) (node (node (node (lf 2617368583) (lf 105564659540012) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 1080963976731164702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 139650863120510) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 936831195260567564) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95668115988614) (lf 12886237308) (lf 95668115988614) (lf 95668115988614)) (node (lf 94905178124558540946620442) (lf 109963377967176) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338127) (lf 112158508171340) (lf 6510338127) (lf 6510338127)) (node (lf 139654084690112) (lf 1062963871201722388) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 10551960982613777399822) (lf 11275304976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 56630687899719) (lf 900825490133680172) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 1130511268139532302) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 1062946276331159600) (lf 3457357) (lf 3457357))) (node (node (lf 1044931881915957412) (lf 1144030862041055248) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323533) (lf 1080959575597367342) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218401956012) (lf 1130538759688732742) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 86865915133968))) (node (node (node (lf 1122313) (lf 900827139535339566) (lf 1122313) (lf 1122313)) (node (lf 132503030849705) (lf 8855355976573503766558) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 1080981570527821910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 5534689832924518449166) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220629) (lf 954875284275494988) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 109962438082632) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 1144037459110920270) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391755) (lf 7305793441184017317910) (lf 3391755) (lf 3391755))) (node (node (lf 1368227) (lf 105564793585680) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 94566322126892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1130534358286712852) (lf 16577781959) (lf 16577781959)) (node (lf 3539291) (lf 1107999870696734788) (lf 3539291) (lf 3539291))) (node (node (lf 26941055082509) (lf 92369580572702) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879339913230) (lf 1144009971320455214) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203907735727) (lf 1130534364192292972) (lf 140203907735727) (lf 140203907735727)) (lf 131954482479120))))) (node (node (node (node (node (lf 90119) (lf 92369580482590) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651620) (lf 92369580949534) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353737) (lf 123157517598816) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 936825697433911304) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 110512261111941) (lf 963877534318641198) (lf 110512261111941) (lf 110512261111941)) (node (lf 132504104607913) (lf 1008893184392675358) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288983) (lf 1144037462869262432) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 6124994650483552600078) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 4228243487) (lf 112161461338188) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 9371909876321398472788) (lf 15101321425) (lf 15101321425)) (node (lf 3457297) (lf 891795195497594902) (lf 3457297) (lf 3457297))) (node (node (lf 10773348923200854310916) (lf 1008901980485435408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 963864886579478572) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 137998776336406) (lf 7047258185) (lf 7047258185)) (node (lf 3473761) (lf 114362497564742) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 954849988058832926) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 864786796570329118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1080976072835465292) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 7305658325498614562824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 909820592747806859) (lf 12886392995) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702859460773) (lf 9372026940224896368670) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 1080976073640771660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 936856484162600974) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 1144037461594194016) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 565315) (lf 810743601981407276) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130500272620437512) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 9076861023945032040484) (lf 3309863) (lf 3309863))) (node (node (lf 1324083581831888902) (lf 117659958689808) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1044949476249747652) (lf 105565331505198) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 137999850078246) (lf 7449976939) (lf 7449976939)) (node (lf 3309933) (lf 135253889826904) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10000375941) (lf 112161460944931) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510375) (lf 963869286907691038) (lf 97318524510375) (lf 97318524510375)) (node (lf 990909030104334484) (lf 131953475944560) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 1107999866670202888) (lf 7986913395) (lf 7986913395))) (node (node (lf 17043571204107) (lf 12886237262) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107989974220161190) (lf 1008901985317683246) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820749) (lf 117660630089814) (lf 6241820749) (lf 6241820749)) (node (lf 17114783967) (lf 9076842997451894620174) (lf 17114783967) (lf 17114783967))) (node (node (lf 221195) (lf 963857187447488528) (lf 221195) (lf 221195)) (node (lf 125908377215173) (lf 1080962878159061036) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 76971719745548) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 882802289893998640) (lf 3178821) (lf 3178821))) (node (node (lf 97318121824421) (lf 1008918473160097808) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249052438445024641036) (lf 105564794224686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016382146554406048989228) (lf 1130531062973005892) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375485) (lf 9076897090125446414440) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597689991) (lf 954870334929666092) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 105563720106014) (lf 1450033) (lf 1450033)) (node (lf 135804116164807) (lf 1080976072969683020) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 792710506137124876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1224988445433233416) (lf 918844288233209928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564851) (lf 112163072311372) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 9371909871923351961676) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 9076536757075279380502) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552427150) (lf 105564659351568) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 127008023060679) (lf 1008911881190768684) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719)) (node (lf 3539279) (lf 9003074054247129382960) (lf 3539279) (lf 3539279))) (node (node (lf 1400875) (lf 1080987063388209168) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 954858786836348974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 138005085552756) (lf 69826572574799) (lf 69826572574799)) (lf 12080930832)))) (node (node (node (node (lf 1138821) (lf 98966986539038) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 819749700784979998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131956429430988) (lf 109964049154120) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 639585919782993928) (lf 1974385) (lf 1974385))) (node (node (lf 900812293645844612) (lf 107214061666350) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1378164161560985618) (lf 7896161313535881281566) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 5973385289) (lf 918844288031883336) (lf 5973385289) (lf 5973385289)) (node (lf 9372058511608756486326) (lf 675618015336906766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237015) (lf 13087244366) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 139649252048974) (lf 12953575599) (lf 12953575599)) (node (lf 1843409) (lf 1144030862041382996) (lf 1843409) (lf 1843409)) (node (lf 3359007) (lf 9076861016248450646038) (lf 3359007) (lf 3359007))) (node (node (lf 125905692598437) (lf 12215287824) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460469257547055112) (lf 9371954890327439704108) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789404841) (lf 1130538756467507222) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162467) (lf 1098992671576195142) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 1008913529518686238) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 7822203200455068467230) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 123157382692942) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194289) (lf 7305793433487435923464) (lf 16175194289) (lf 16175194289))) (node (node (lf 9887797105876965343236) (lf 112162400469027) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098981675319574676) (lf 105564660367404) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 117660629778510) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 9076689875064563744782) (lf 2056427) (lf 2056427))) (node (node (lf 1543675913) (lf 1144046255204073507) (lf 1543675913) (lf 1543675913)) (node (lf 1614019) (lf 783720898397323308) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 74772696489992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 936857585284857894) (lf 3457325) (lf 3457325))) (node (node (lf 100617059377319) (lf 139650191573008) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044949476249731208) (lf 963870387493060654) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 1130537658029604902) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 1108013065641574504) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 123158389915744) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 1144013272002838558) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653250196) (lf 112163072426060) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880275) (lf 1107960283043397640) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863667727) (lf 116561320345684) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 109963243749448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1144046259633373296) (lf 15101305037) (lf 15101305037)) (node (lf 17114734817) (lf 936838892378947604) (lf 17114734817) (lf 17114734817))) (node (node (lf 1548429) (lf 1144001175226662928) (lf 1548429) (lf 1548429)) (node (lf 8412670172896167502018) (lf 918834391085056044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1130534357749841932) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 114361021169712) (lf 3342661) (lf 3342661))) (node (node (lf 128104984289447) (lf 123151745400848) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082885) (lf 918829986730311726) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 138002669551686) (lf 132507057823949) (lf 132507057823949)) (lf 3473789))) (node (node (node (lf 10134610055) (lf 1144021519279570988) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672337) (lf 105563720482846) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 131953610063950) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 8781541968785162420236) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422740499) (lf 1008916278633300040) (lf 3422740499) (lf 3422740499)) (node (lf 2056371) (lf 123158188589152) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 9372026965513663807564) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 747680007421476886) (lf 3514795) (lf 3514795))) (node (node (lf 1843393) (lf 963864884028997648) (lf 1843393) (lf 1843393)) (node (lf 1035945575462789314) (lf 8265060173910305767468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 1130485979774369812) (lf 16040927463) (lf 16040927463)) (node (lf 3359063) (lf 8560181070686570725444) (lf 3359063) (lf 3359063))) (node (node (lf 15772000427) (lf 139646433460240) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 963865986091106350) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324271) (lf 138004682096728) (lf 69826438324271) (lf 69826438324271)) (lf 109964249595920)))) (node (node (node (node (lf 1138823) (lf 105563720015902) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 7822194193255813709854) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 117660630548566) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 666607517547266056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1006739467) (lf 13087801524) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 9371900839435329765406) (lf 12282388627) (lf 12282388627)) (node (lf 794713) (lf 1008916280579457096) (lf 794713) (lf 794713)) (node (lf 7986815065) (lf 747675609374965774) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985488019) (lf 1080980471888609364) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325175) (lf 116559507849300) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1144031961553010774) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 936856485638996004) (lf 3490079) (lf 3490079))) (node (node (lf 99517413499013) (lf 117659824472080) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 105565197287470) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 1130512369127571492) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309923) (lf 1098987168514900038) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630618117) (lf 86869740642334) (lf 4630618117) (lf 4630618117)) (node (lf 34637904994319) (lf 783713204902936606) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974708232082422267924) (lf 116560313155668) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177905) (lf 936857583271591944) (lf 16175177905) (lf 16175177905))) (node (node (lf 13758472331) (lf 123158390030432) (lf 13758472331) (lf 13758472331)) (node (lf 100617327796375) (lf 963864889532268588) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 139650862661710) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 1071971070053826574) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972877321) (lf 92369580179472) (lf 5972877321) (lf 5972877321)) (node (lf 1613893) (lf 8855220876281263800364) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1130534357481406472) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 1062963872409681958) (lf 3506479) (lf 3506479))) (node (node (lf 127005875314855) (lf 116561118134288) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 1144014372588208174) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 138000521166896) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 1062977062656868440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 878297596391964716) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 954863187164561438) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254295) (lf 123158188703840) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 936830095748923404) (lf 2007157) (lf 2007157))) (node (node (lf 86871016292486) (lf 123158390112352) (lf 86871016292486) (lf 86871016292486)) (node (lf 516139) (lf 12080971900) (lf 516139) (lf 516139)) (node (lf 1810637) (lf 954875276826361932) (lf 1810637) (lf 1810637)) (node (lf 17047617760) (lf 936856484565254164) (lf 17047617760) (lf 17047617760))) (node (node (lf 10551816850382935736334) (lf 109962437656592) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172895966150788) (lf 1080963977670688812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130493675953225742) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 1098992670099800112) (lf 3342663) (lf 3342663))) (node (node (lf 128104447385737) (lf 963886874261880848) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 9371864819434403758126) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 1130533262130511942) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 105564794544174) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 918821190637289502) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 1080980471016194132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421719) (lf 1062926485121859596) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 1144024267454660680) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 109962437705800) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 1144030862041055310) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 8707655918795945803798) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 1144008871808172048) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 954857684640317484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 137998642118676) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 1062963874422947908) (lf 3359067) (lf 3359067))) (node (node (lf 8633859947400709554314) (lf 105564391850014) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879339946054) (lf 9371954891426951331886) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203907735787) (lf 1130534363923857512) (lf 140203907735787) (lf 140203907735787)) (lf 116561319460880)))) (node (node (node (node (lf 1204363) (lf 918821190502998046) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 774706005648179230) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 139650863104126) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138928) (lf 936831194992132104) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13624254603) (lf 123157383241824) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 8855446048566051340318) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 112163071574092) (lf 761931) (lf 761931)) (node (lf 958569) (lf 8707655914397899292686) (lf 958569) (lf 958569))) (node (node (lf 118208171532423) (lf 1080987068958376032) (lf 118208171532423) (lf 118208171532423)) (node (lf 9371810785588483047582) (lf 1080987067146436704) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 1130481580922486792) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 114360215863332) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 139650057355280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 1008905284255219758) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 1130537657895387172) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309929) (lf 127557308317784) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 95668787241006) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169894) (lf 900818892124389406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007206597) (lf 117659824783446) (lf 134705007206597) (lf 134705007206597)) (node (lf 132506789224625) (lf 1044949471886901256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 112711552835717) (lf 109964048269379) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322663) (lf 900815594260594734) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 116561118462036) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 1071934784022446094) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 729109) (lf 105563719712784) (lf 729109) (lf 729109)) (node (lf 97926681115941660810297348) (lf 105565197271084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 1071947978161979430) (lf 3359035) (lf 3359035))) (node (node (lf 127005338427527) (lf 12885917712) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 954868685796442158) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1130512371275055172) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424633) (lf 1071986461069115480) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764852231) (lf 107215270019116) (lf 4764852231) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 100066162343966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 1008916279908368456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 675616915825278988) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9346855575561) (lf 12885917763) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564861) (lf 12215189582) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 8855392030659290234956) (lf 8523620447) (lf 8523620447)) (node (lf 139654084690112) (lf 9076861015148939018260) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 10671546511) (lf 139649252048912) (lf 10671546511) (lf 10671546511)) (node (lf 47833655336967) (lf 918839888643194924) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567)) (node (lf 3490125) (lf 1071953475720118320) (lf 3490125) (lf 3490125))) (node (node (lf 8560081976655523119240) (lf 1008923970718318608) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629957) (lf 95665833754670) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 16846028888) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107212987154448))) (node (node (node (lf 1140924421) (lf 918841538044854318) (lf 1140924421) (lf 1140924421)) (node (lf 132504104607919) (lf 918821193724297246) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 117659959001174) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 6493920524759159963662) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147925139) (lf 1008918477656555596) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 1144024267790205000) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 131949717749838) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195149) (lf 936856484699471894) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 900815587817930768) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1144008871808450604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130494776001740822) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 1044942872669519940) (lf 3318163) (lf 3318163))) (node (node (lf 59926672416805) (lf 954855490583167006) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 12886393012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 1130537662727225452) (lf 140203773485231) (lf 140203773485231)) (lf 8322048016))))) (node (node (node (node (node (lf 548871) (lf 774706001822973982) (lf 548871) (lf 548871)) (node (lf 90673421184014633310388236) (lf 1144006674933071902) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1080987069898653896) (lf 131953610621040) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788374702) (lf 630578720528236552) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 92368171745412) (lf 1008901984982138926) (lf 92368171745412) (lf 92368171745412)) (node (lf 1080969475564880044) (lf 1080950779504345118) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5973401673) (lf 131953610162288) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280234678) (lf 6493929531958414721038) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14295670933) (lf 123151745400899) (lf 14295670933) (lf 14295670933)) (node (lf 8523341871) (lf 1144026466813460556) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 8855446078252865290324) (lf 15101321425) (lf 15101321425)) (node (lf 3490065) (lf 114359276339222) (lf 3490065) (lf 3490065))) (node (node (lf 1315106069256880132) (lf 1080959575597105168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933166948361) (lf 9371909854331165917228) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 1130531059885998102) (lf 7584161865) (lf 7584161865)) (node (lf 3490145) (lf 1044949476047650886) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 954870333990141982) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 7379481342685233922078) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135158341) (lf 112162266644556) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194345) (lf 936839991085285384) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 12886392899) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 1144001175227432990) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 112163071950924) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 936857583674245134) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851410) (lf 1144037463741677664) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 581699) (lf 819750801236148268) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130511267736879112) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 936845490656772134) (lf 3326247) (lf 3326247))) (node (node (lf 1324114368627269666) (lf 123157516910608) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 936859236700815496) (lf 900819992709759022) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235)) (node (lf 3162479) (lf 1062977069367787624) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074117765) (lf 112163273637964) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 1008905283181477918) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 1144046258828066928) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 1044909887320686600) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603766799) (lf 12885540931) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220161174) (lf 1144009974139043886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369941) (lf 1144031965982212182) (lf 8389369941) (lf 8389369941)) (node (lf 17114718431) (lf 9076861011850404134926) (lf 17114718431) (lf 17114718431))) (node (node (lf 1220749) (lf 1008893184392282128) (lf 1220749) (lf 1220749)) (node (lf 117111478853765) (lf 98967590240300) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 137998105247756) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 936857585955946544) (lf 3195205) (lf 3195205))) (node (node (lf 92919941079177) (lf 1080976068271767568) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124496039062568972) (lf 1144019870146347054) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873101) (lf 1130533261996294212) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391869) (lf 9076870070726705397868) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134560903) (lf 1008913530458210348) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365777) (lf 954868684722700318) (lf 26941189365777) (lf 26941189365777)) (node (lf 118211661586583) (lf 112162400862284) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705476960436) (lf 8707655913298387664908) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1225005488064806924) (lf 109962102161480) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1564843) (lf 12886278222) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 8855446073854818779212) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 6494001593950499291158) (lf 3416479) (lf 3416479))) (node (node (lf 1581215) (lf 918828887084204048) (lf 1581215) (lf 1581215)) (node (lf 118210990497927) (lf 1080969475228827692) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1130533258372415502) (lf 7986798663) (lf 7986798663)) (node (lf 3375445) (lf 9076861030542101807152) (lf 3375445) (lf 3375445))) (node (node (lf 3154485291) (lf 123153624596496) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 9371900848231422787630) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 138005219770486) (lf 69826572574767) (lf 69826572574767)) (lf 12886237200)))) (node (node (node (node (lf 1204357) (lf 98966650249246) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 864785697058684958) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430984) (lf 112163072409676) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946281) (lf 5534689829625983565832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 109962438189190) (lf 1144021519413788718) (lf 109962438189190) (lf 109962438189190)) (node (lf 12282405043) (lf 8265096195010743402526) (lf 12282405043) (lf 12282405043)) (node (lf 729173) (lf 109964048318536) (lf 729173) (lf 729173)) (node (lf 7986913385) (lf 8781325797102559870990) (lf 7986913385) (lf 7986913385))) (node (node (lf 2080563219) (lf 139646433083459) (lf 2080563219) (lf 2080563219)) (node (lf 17114341567) (lf 963886879764824148) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 8855446079352376918102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 9076870023447705403414) (lf 3408159) (lf 3408159))) (node (node (lf 99517145063557) (lf 12886376464) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098123517960) (lf 9372026947921477763116) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 128108608430249) (lf 1130494776941264932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195235) (lf 1107999870830952518) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 1080950779504255006) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994343) (lf 7895990176750040891422) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632900) (lf 131953475846222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177961) (lf 936856483759947784) (lf 16175177961) (lf 16175177961))) (node (node (lf 81000834017446539126980612) (lf 112162401181772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098977826827436180) (lf 900814494748966956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 123158187999310) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 114358739468302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 188437) (lf 139648916504700) (lf 188437) (lf 188437)) (node (lf 1630403) (lf 7822203208151649861676) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 137997836812296) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 891803991590617126) (lf 3506477) (lf 3506477))) (node (node (lf 96218610196615) (lf 109964048269328) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 1008906383766847534) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1130538757541249062) (lf 16040943787) (lf 16040943787)) (node (lf 3375473) (lf 1071986467645800556) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221798021) (lf 131954482937968) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 105565331374110) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 12886392910) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 9076861008551869251592) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911371) (lf 117660629778499) (lf 96217938911371) (lf 96217938911371)) (node (lf 516157) (lf 117659825143894) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 139650862661756) (lf 1843421) (lf 1843421)) (node (lf 17114734785) (lf 936845489448812564) (lf 17114734785) (lf 17114734785))) (node (node (lf 1810573) (lf 95668786282512) (lf 1810573) (lf 1810573)) (node (lf 7822338331541218279556) (lf 100067101491244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1130538755796418572) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 1044949474571255856) (lf 3162439) (lf 3162439))) (node (node (lf 128104447402121) (lf 131948912164880) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 8265060175009817395246) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823917) (lf 108857557303323) (lf 132507057823917) (lf 132507057823917)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 98967724777518) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862660497452) (lf 1144019869072605214) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804116066455) (lf 12214829134) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 114358605250572) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 1080973874818842696) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 131954281611376) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 1144026463994871884) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 8781397859094644441110) (lf 3383707) (lf 3383707))) (node (node (lf 15033958558) (lf 1008900880973791248) (lf 15033958558) (lf 15033958558)) (node (lf 963880284776317062) (lf 8855355984270085161004) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 1130494775867523092) (lf 16577798375) (lf 16577798375)) (node (lf 3408215) (lf 9076689904751377694788) (lf 3408215) (lf 3408215))) (node (node (lf 11745452171) (lf 774711505488019486) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 9371909855430677545006) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 138005084799064) (lf 69826438094895) (lf 69826438094895)) (lf 112163272884240)))) (node (node (node (node (lf 1204359) (lf 900809546275553310) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 7895981169550786134046) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 123158188687456) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171752) (lf 6124994647185017716744) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 80396297311661228071944203) (lf 112162266964044) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16308953267) (lf 8855401012569777553438) (lf 16308953267) (lf 16308953267)) (node (lf 729161) (lf 1080973874617516104) (lf 729161) (lf 729161)) (node (lf 974953) (lf 7305703364793423233038) (lf 974953) (lf 974953))) (node (node (lf 118208171532435) (lf 116561319788628) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 1144030864859971668) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 1080987064193646688) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 936857585150640164) (lf 3522847) (lf 3522847))) (node (node (lf 125906229502117) (lf 123157382692880) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 918833291707645998) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 137999715860516) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342691) (lf 1107994367903858758) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483200005) (lf 107212987924510) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 9371729702649489375262) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400518164) (lf 1144030865665278036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057660081) (lf 891787498916200456) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112711552835723) (lf 139650191876222) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418983) (lf 1008900885806055468) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 963886881375436884) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 1098992667818098702) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 729111) (lf 774706000279355408) (lf 729111) (lf 729111)) (node (lf 46734412161093) (lf 783720901484331052) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1130537656016338952) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 1071971071664439334) (lf 3178801) (lf 3178801))) (node (node (lf 127004935774343) (lf 117660629778448) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980235) (lf 900825490267897902) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 1130531061630828592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506545) (lf 1071984262045827160) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2617319431) (lf 98967590559788) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 963870386419318814) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 131954281726064) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566565) (lf 666609716570521612) (lf 8389566565) (lf 8389566565))) (node (node (lf 95667109314694) (lf 131954281570416) (lf 95667109314694) (lf 95667109314694)) (node (lf 516123) (lf 139650057699454) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 963882476215320652) (lf 1826911) (lf 1826911)) (node (lf 17047617728) (lf 891794095985967124) (lf 17047617728) (lf 17047617728))) (node (node (lf 10551960965571011592206) (lf 11274928144) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 100067101868076) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1130494775464869902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457353) (lf 1107999869354557488) (lf 3457353) (lf 3457353))) (node (node (lf 128104984289417) (lf 1008922871206674448) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 963865983540903982) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152620) (lf 1130534361642156102) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 105564793757742) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 7822338308443889827870) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108003719927611542) (lf 1144030865799495764) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 1098955282677694476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161207443) (lf 1144024269602144328) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 954873083440300104) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 117656066375758) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 8781442895090918227990) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 98967723819024) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 1008900880974069804) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1130531059751780372) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 1071971073677705284) (lf 3391835) (lf 3391835))) (node (node (lf 1417261) (lf 900812295054622750) (lf 1417261) (lf 1417261)) (node (lf 12322848423038629232654) (lf 1080959576402952238) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192090799) (lf 1130537662458789992) (lf 132507192090799) (lf 132507192090799)) (lf 123151745310736)))) (node (node (node (node (lf 1335435) (lf 918841536971112478) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 9371720695450234617886) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1008916279774150728) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921200) (lf 675614716802023432) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11476787339) (lf 123157382692931) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 1008893186271871006) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 954875284074168396) (lf 778323) (lf 778323)) (node (lf 958553) (lf 8781442890692871716878) (lf 958553) (lf 958553))) (node (node (lf 118209782210711) (lf 123156242071648) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581247) (lf 123156577615968) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1130484879457419272) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1044949473765949476) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 12886392848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 1080962878293278766) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 1130511269750145062) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178861) (lf 129756331606104) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10000343173) (lf 12886278307) (lf 10000343173) (lf 10000343173)) (node (lf 91277957880799342247591950) (lf 918833290633904158) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510330671253) (lf 1144031965176905814) (lf 121510330671253) (lf 121510330671253)) (node (lf 16174948529) (lf 1062963870396416008) (lf 16174948529) (lf 16174948529))) (node (node (lf 13758734477) (lf 109964250579016) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322647) (lf 95668786544686) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 1144030866470584404) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 1098956382189322254) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 729097) (lf 918821190502694928) (lf 729097) (lf 729097)) (node (lf 117111747322053) (lf 900818893063913516) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130500272888872972) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 1107976775717814310) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 139650862661648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 963875885051199534) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 138002669535300) (lf 62129722466349) (lf 62129722466349)) (node (lf 3449251) (lf 1108015258624950360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 900827139401121836) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1144014371514466334) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103366625961301253300994070) (lf 1144024268729729096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615636) (lf 8707538819708075819020) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26939175854093) (lf 13087801468) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548467) (lf 123157517500512) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 954875279510765644) (lf 6510338079) (lf 6510338079)) (node (lf 16107962560) (lf 7305649325995941199894) (lf 16107962560) (lf 16107962560))) (node (node (lf 12819095703) (lf 783720896249823248) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 105564659630124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 114358738968590) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 1098975073886994480) (lf 3359055) (lf 3359055))) (node (node (lf 1044928033423917192) (lf 1080981565829988368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793800333) (lf 1144009971320078382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 138004280246376) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 11275624464))) (node (node (node (lf 4899086345) (lf 107214061289518) (lf 4899086345) (lf 4899086345)) (node (lf 106114751766697) (lf 9371864810638310735902) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973401685) (lf 1144031965311123542) (lf 5973401685) (lf 5973401685)) (node (lf 140204310192311) (lf 936830095883141134) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295408787) (lf 1008918479804039244) (lf 14295408787) (lf 14295408787)) (node (lf 1548469) (lf 112161460961356) (lf 1548469) (lf 1548469)) (node (lf 193520556818524) (lf 1144046255204073550) (lf 193520556818524) (lf 193520556818524)) (node (lf 3244301) (lf 882787996242837526) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 918829986595848208) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 8265096202707324796972) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 1130500273559961622) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 1098986069003272260) (lf 3375457) (lf 3375457))) (node (node (lf 59926672416781) (lf 963862689837924382) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556937) (lf 109963378065480) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 1130537662861443182) (lf 140203773452463) (lf 140203773452463)) (lf 13087244304))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878296495940796446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 6420241643651337650206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123159329734856) (lf 12215287932) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788341934) (lf 6493893499862860808200) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 109960357789828) (lf 1008913530592428078) (lf 109960357789828) (lf 109960357789828)) (node (lf 1080969475564863656) (lf 86869740732446) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729175) (lf 1144046258962284656) (lf 729175) (lf 729175)) (node (lf 1112522164304265398) (lf 7305586271203111387150) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283269) (lf 10939760718) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341855) (lf 123156577386574) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 9371954912317672259668) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 1107999867609726998) (lf 3522833) (lf 3522833))) (node (node (lf 99517413531813) (lf 95665833492496) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 8855446056262632734764) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1130534358420930582) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 1062963874557165638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 963857187447791646) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 7527055295275178770462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 1144026467618766924) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 936845488643506184) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 42334217707533) (lf 13087801526) (lf 42334217707533) (lf 42334217707533)) (node (lf 846776247694688404) (lf 98967590600748) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 1144026468424073292) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 891790797451083790) (lf 2089211) (lf 2089211))) (node (node (lf 963870385950048390) (lf 131949717749827) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 864786797509853228) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1130512367248523272) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 792724799788285990) (lf 3375405) (lf 3375405))) (node (node (lf 10847144907794593103878) (lf 131953610063888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044945627757707400) (lf 100067235708974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091)) (node (lf 3211631) (lf 1071984268622545000) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221601413) (lf 116561320149076) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221927) (lf 1080962877219536926) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098995421161226388) (lf 139650057355388) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662547) (lf 1071931485487562760) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789811215) (lf 13087801422) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107986125593821334) (lf 12215287976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369933) (lf 123158188228704) (lf 8389369933) (lf 8389369933)) (node (lf 17114718399) (lf 936831195797438484) (lf 17114718399) (lf 17114718399))) (node (node (lf 1548437) (lf 1080950779503951888) (lf 1548437) (lf 1548437)) (node (lf 125908377247941) (lf 1144013272942362668) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1130531059214909452) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 891809489148756016) (lf 3227973) (lf 3227973))) (node (node (lf 128104447402149) (lf 112158508154896) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153036) (lf 900815588220796974) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873069) (lf 1130534361507938372) (lf 132507057873069) (lf 132507057873069)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1080971124496269356) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688749) (lf 963875883977457694) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164759) (lf 1144026467752984652) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 936856484028383244) (lf 2023543) (lf 2023543))) (node (node (lf 1225005488064806920) (lf 109964249645128) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 2056383) (lf 116561118822484) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 1008918475039309900) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 1843359) (lf 94563234840592) (lf 1843359) (lf 1843359)) (node (lf 127007083520135) (lf 105564660006956) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 1130534357884059662) (lf 7986798631) (lf 7986798631)) (node (lf 3391829) (lf 936857587298123844) (lf 3391829) (lf 3391829))) (node (node (lf 11745468587) (lf 1144037459110920208) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 8265105211006091182126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 138004279394392) (lf 62129856700463) (lf 62129856700463)) (lf 12885450768)))) (node (node (node (node (lf 1335429) (lf 100066161877022) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 7527046288075924013086) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898653896) (lf 12886376526) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946225) (lf 6493920521460625080328) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 109962438189188) (lf 12886376611) (lf 109962438189188) (lf 109962438189188)) (node (lf 12148170899) (lf 8855392005370522796062) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 954873085050912840) (lf 6510288969) (lf 6510288969)) (node (lf 7986913369) (lf 9076473702282449567758) (lf 7986913369) (lf 7986913369))) (node (node (lf 2080563207) (lf 139651063988302) (lf 2080563207) (lf 2080563207)) (node (lf 12819292335) (lf 1008922876038611028) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1080981566635507798) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 936839992964333604) (lf 3440927) (lf 3440927))) (node (node (lf 125906229469349) (lf 12080234512) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614661) (lf 1144008871808827436) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 1130500274499485732) (lf 132506789388489) (lf 132506789388489)) (node (lf 3228003) (lf 1044943972181147718) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1409392645) (lf 1080971123556745246) (lf 1409392645) (lf 1409392645)) (node (lf 26941189316623) (lf 8264925058224903012382) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 12080611406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 882780299661443080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797121270128132100) (lf 117660831891542) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 918828893258481708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 131954281152590) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 1044949472289554446) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972877333) (lf 139646433460291) (lf 5972877333) (lf 5972877333)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130531058946473992) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 8781541983078813581350) (lf 3359023) (lf 3359023))) (node (node (lf 127005338443943) (lf 112163071557648) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 1080963977804906542) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 1130512369932877872) (lf 15772246187) (lf 15772246187)) (node (lf 3408241) (lf 1099008065410072684) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 11275624572) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 918834390145531934) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 116561118937172) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 936826797213990924) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 123158188548192) (lf 96217938911367) (lf 96217938911367)) (node (lf 499755) (lf 123157383282784) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 109959484915784) (lf 14832804045) (lf 14832804045)) (node (lf 17114603713) (lf 792714904183635988) (lf 17114603713) (lf 17114603713))) (node (node (lf 120958896734348) (lf 12215189520) (lf 120958896734348) (lf 120958896734348)) (node (lf 8412634141899923931268) (lf 963870387358842924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1130484879860072462) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 1062963873080770608) (lf 3211591) (lf 3211591))) (node (node (lf 97318121808009) (lf 8322138128) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 8855355985369596788782) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 138001997561926) (lf 132507057627309) (lf 132507057627309)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 100067236405294) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795126800) (lf 900806792127774750) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568553951430) (lf 139650191573070) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260759) (lf 1044949472155336716) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013707411) (lf 109962102538312) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065187498) (lf 12886278268) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17114587351) (lf 1080980466318344270) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 936845489583030294) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 1080958476085461008) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 918828890305691692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 1130512368053829652) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 114362363347012) (lf 3424599) (lf 3424599))) (node (node (lf 15772016811) (lf 783718704742776862) (lf 15772016811) (lf 15772016811)) (node (lf 43435743043599) (lf 8855446057362144362542) (lf 43435743043599) (lf 43435743043599)) (node (lf 110621361578709332567834670) (lf 138005219033176) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 5234778128)))) (node (node (node (node (lf 1335431) (lf 900806791725080606) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 8264916051025648255006) (lf 130304007577741) (lf 130304007577741)) (node (lf 16309199059) (lf 131954281709680) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510992432) (lf 6493929528659879837704) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9597722763) (lf 12080234531) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 963857189998084126) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 109964048695368) (lf 778333) (lf 778333)) (node (lf 974937) (lf 936845489046159374) (lf 974937) (lf 974937))) (node (node (lf 118209782145171) (lf 1008923970718318659) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 1080981569588297814) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1144037459111149664) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 891802892078989348) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565637) (lf 131953475846160) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 98967724081198) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 1130533259848810532) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178857) (lf 8781695123058330501190) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630683653) (lf 1144001175226966046) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 100067639017502) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319301) (lf 1008923976355545174) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175145169) (lf 8560181037701221892104) (lf 16175145169) (lf 16175145169))) (node (node (lf 11610988677) (lf 139651064447102) (lf 11610988677) (lf 11610988677)) (node (lf 135801968418967) (lf 1144008874627416108) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1008922877649223764) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 1107999867072856078) (lf 2089087) (lf 2089087))) (node (node (lf 172041) (lf 98966649946128) (lf 172041) (lf 172041)) (node (lf 97926681115943860034904130) (lf 9371729710346070769708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 1130538755527983112) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 1098992669428711462) (lf 3211569) (lf 3211569))) (node (node (lf 100617059360903) (lf 123158187999248) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 918839888777412654) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 1130533260654116912) (lf 68726792478765) (lf 68726792478765)) (node (lf 3252619) (lf 1099005860212703320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 105564660326444) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 1008906382693105694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 47834326425623) (lf 12886392956) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566549) (lf 8707529812508821061644) (lf 8389566549) (lf 8389566549))) (node (node (lf 95668115988618) (lf 131954281152579) (lf 95668115988618) (lf 95668115988618)) (node (lf 1007679) (lf 12886393000) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 1080976068271784012) (lf 6510338135) (lf 6510338135)) (node (lf 17047486656) (lf 114359142121492) (lf 17047486656) (lf 17047486656))) (node (node (lf 10551960982613777399830) (lf 123156577386512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 47834058006599) (lf 1144014372453990444) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1130500273023090702) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 1044931877553242160) (lf 3391821) (lf 3391821))) (node (node (lf 792726454291169416) (lf 116556554731536) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724033677) (lf 1008901980485697582) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 1130537660177088582) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 900815593925050414) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783081) (lf 8265060166213724373022) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 1008923976489762902) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805995245751) (lf 9076861010750892507148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 945853788350218387) (lf 112163272900684) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559213) (lf 1080973873006903368) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 123153624596558) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 9002803823975835500566) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 100067235446800) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 1080958476085739564) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130533258775068692) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 1098992671441977412) (lf 3440987) (lf 3440987))) (node (node (lf 59926672416811) (lf 918826693564137502) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879339945998) (lf 9372026949020989390894) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192058031) (lf 1130538761970434152) (lf 132507192058031) (lf 132507192058031)) (lf 123158389325840)))) (node (node (node (node (lf 1597579) (lf 86866653634590) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 810743601041883166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16309182611) (lf 1144024268595511368) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 936838891573641224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 123158390014048) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 9371954882630858309662) (lf 134702322573461) (lf 134702322573461)) (node (lf 778315) (lf 963882483328925772) (lf 778315) (lf 778315)) (node (lf 860249) (lf 9002803819577788989454) (lf 860249) (lf 860249))) (node (node (lf 118209782145159) (lf 123153624596547) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581245) (lf 1144037461929738336) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 1130493675550572552) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 1062939679261392932) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113556504708) (lf 112162400469008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 98967724458030) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110232232) (lf 1130512369261789222) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195245) (lf 130855843250264) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074084997) (lf 13087801512) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 98966650339358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 1080987067951743072) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 1071971069651173384) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 918828891447050372) (lf 112163071557699) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 954858789789138990) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1008923977160851542) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 1107963581578280974) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1261056275651919880) (lf 86866653331472) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125907840344261) (lf 918833291573428268) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1130512367516958732) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 9076861025044543668262) (lf 3350935) (lf 3350935))) (node (node (lf 8486322021408760414342) (lf 1008916274136809488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 1008911881324986414) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 107758045659163) (lf 68726792429613) (lf 68726792429613)) (node (lf 3187075) (lf 1108019656671527000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 918841537910636588) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 900825489194156062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 112162400485452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 738667310608580620) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 26939175854089) (lf 139650862964862) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548459) (lf 12215189628) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 9371900864724097204300) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 936838892513165334) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 98967589584912) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 954868685662224428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 138002669092878) (lf 7986864231) (lf 7986864231)) (node (lf 3408207) (lf 1107982273275953200) (lf 3408207) (lf 3408207))) (node (node (lf 1044931881915957384) (lf 117656066375696) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886822541) (lf 8265096203806836424750) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 138004548681836) (lf 1957999) (lf 1957999)) (lf 107213926793232))) (node (node (node (lf 9740205138888510980100) (lf 954870335063883822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 132503030833321) (lf 954849988058923038) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973401685) (lf 1080987068085960800) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 666610816082149390) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136283283) (lf 1080976073842098252) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548461) (lf 954875282463555660) (lf 1548461) (lf 1548461)) (node (lf 193520556818520) (lf 139646433460302) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375377) (lf 9076680872263355498518) (lf 3375377) (lf 3375377))) (node (node (lf 1351717) (lf 95662746484752) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 954857687324721196) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 1130512368188047382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 1107993268392230980) (lf 3408225) (lf 3408225))) (node (node (lf 59926403915789) (lf 1008898686111711262) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178579145) (lf 112162401321036) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 1130538762373087342) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 139651063988240))))))
set_option maxRecDepth 524288 in
private def p32074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b237cc17100aa1be2896c3910b2d44ae191802d067544a62d286028e8b07bc17746f18de21d12893c02d220d44960b886f98ace06a20e5c571039618e42cc40958df20252891c77b0e46447a890c22f034d447e0b88569035144763a89113034d446e1928565089e0d7a88cc27f0db9445e811874ea22b01cc0988edea2271dec39151118ae61b0486385210c01443e2908608a21b08c40d3510b8baa4426290865ca20f0c8c29d8427067542be09e8f1a88ef0cb41c990ae88eb11d42568476a09b01d48265105882a11ca881c6450a9e14aa880c42906753f9e1958fe6a1ff159422c835e8deb1dec37a42c980ca022a163c2c705c60b2287ec03b21a100d60b78034a1f7197414885dca04305c481050f9801a002409050f78012048a810c55d00ba06a21b5c32d06d50ac6037836e855b0ac416e82ac8ccb01d4810412998320bcc59d4125825200540924661818e03244f745dd8cca144c33045d98bba14442ec50f587fa132c1f550f38d46131c053909b0b82081c878c7cb0e571ecc39550ef8aa6067a876c2bf03b143ae21c84b8a1d309ac3d750e78c8a197a872c6450a9e197a871c0a71ce13ea618782c09d83436c7d48f9a9d7b03b40914eb99d721a7c34d8ebc9d733ae434e8ec09f531a747d450e18192179c75950df9f3618347ce4fe3847e1a947f150138a96404a86ec55b0aba3caa86dc69f0d363e8286cc645218d435e0768108a1ab041415550d3812e0342868c097017d1a2635386d68d0b1a1428d8688a19f3d3c7a8860d1e9943360bc81c18af607021e4c30b0791432e7a98f4d0d323d2a864c32b0992132c1a950c78ae61b0434150c58d061a0415f8470a187105c328508d812e034a7b0d08d1ec143060bd81e9004942fe00b852aa17b15a41aec32506b93efe34d869f1f7d42ee192806106bd42e614682eea16f05e42bb852aa16b181c37750b39332195c4c846f18f821bc23dfc6070f2d1cd63df87348f9f1f3c3e88764a0f7005483d50b183ce095a3dec7c90ed31ef43b44fd98d463f62857c04106a142b629586a90c9612e23e2c56b0b311eee3e286e58dca1dfc27d46e78dce1eea855c4c10d590ce61918338a1531c5c3a6c7bf0e99060e0b781828d5f1a8c35750a780ca021a852c1d903c206b404350a38d52191c25c40358a6600d40c250a1899e0cf41f1509f82820c0c0658158a13b1a9433686b8a1370bcc2e086b28793079c139825c878b0f1424d83c8a133131c2dc8fd8a12f138c0a0811102aa023e22f876f0e1d0236047800901194256025834ca12716ac1dc437380e60dca848c4fd0d7a423e7e6877c8e131ef43844373865a11b42bc83729ec33d5c34b8f60a11b1a7c34a8f5ea1170c5c36450898a8a0d2a843c547038e166a842c5330305420e21b843b097142060bc8571039606f283fc09d0496034283ec15b024641ee00d80d2a0f30a541775077851a0b0a839c15b20e6034283ac04b02113eae83a8f9b0d2e3eaa83ac69f0d2a3e8a839c01b024541c607681269d8741c4761869f1d7d41c634b86951d711b2635386c8a0df0cac0bb804d004941b620a84b88f4b1efc3d2506b9ace12e2834c553009a0d3a3a4c77b0e91419e0ad81210036034238cc7c10e3141960ad80d6a0c7191434350618ade416a82fc0ef05dd3f960ad8fe4a0bb027c069501989720b840a7470ba0321c2a1b6c32d06d9416e196836ea09b0cb4826505983120092821d0430e15415e2ef825ca0ab0fd4829c6e90e211bb6376870a8d5b1a8c3564fe581a6006c09047619fca1d82828c5a50bfd413e35381c10aee15ec364504d8afa0dba825c57b037d41260bc81c0a08f03cc090504581da04823aec75d20871f443be5041820603f4012503f83ce097281ec4cf088540ee33986790a5540e62bc9037865a0dca81ad01d09f940ce196857d06e540c60bc857d038140be26583fd07c540b63668cc68dfb1edc37e502ba0561b3c3658ca2a05733943668ca0a0531f443ae47a18f6e1e82813c6450cb9409626583e2a0471f043a250218afa06fa3b5c7d10ed51ba637487608e531f1c39446ed8dda407e3be84fca03b3f5c3bf501b8ed640663e887c28edf1b9c3b7471d8e921dec38e501785ee3ff280ac7450f821e62809c5a50ba940460f38258a01f15b42cb500d83ce17440c582208b43143c341459f8b3e143c2d0500b8a3614842ff50098a1e14442ff50078ae61a0a3d8c6e90f61401635284e50bc61ae2801c2cb20030ba41304fff82f605f41774ffd83ce08927fdc3b509713fe600580d28e0b01ac06946eb8dd61c127fbc1871feb0bec10f4ff3865e0cc425c4ff1879a12e27f7c47d082610c27f6c41308bd3fae2dd82069fd30a347e5c1e705f60bba3d7c6a305e616ec30c87ad0f5e1bb4372875d0f8a1acc24b8fca9fcf153c1a84fd18e2e181e3df871e8c0b181428c860681b3031c7e840d781ae004c06c478b8d4a139435e46df8dbe1e2c2864fe39fc61af27f2c7b30fa93f8e3ea87318f661cc27f0c23f0f5a1cbe3e8872e9fbf03b40124fdd816602e40124fdb882a11127ecc6190d661ebc7ebc7c70f893f5603180d29fa31a947e84fd38fa21c2a7e8c4e70282178c18386bd02b23f3e3eb87138f0e1c4a7e6c7d10f9d3f2e24d83f69f930bec1104fc789b213f2280c3b307c113fe280849709fd) (ReplayFast.packedGroup 6 0x1ee68e480631f7a473476d83eb1f82420479f91cf1f0200dc21491cb001600fc791853f011a018c1ba839906761ee47cc51cf80820e7c04451cd80c6452a8e5c063010a47260ea91c787d63f023dcc7b90e85471638c8184a387006c08451c18a1610321f5c69f1f790f961f284a907d546fe360909aa37b181c88f47b98ad2018430387b9034d46ee2e7863ea37309548c4c577209141ce12a90729dc73b8c2289188a36f0c4416251b5842216a478c51b389f61b843bf51b1851a0a9a8d7c1ef0a5546b621f8352a35714642e951a98b5a3c6604c81f29dbb3c6476e51a789ea05b28d2c4410211468e18982eea3430c84143519f80ca3af28cec575206d466e2648442a333181c0d4519781fe03da29dc53b067546560d4911306bd464e0e6808ca32301048c7c545069d463614682a8a31701040348086a31311647904ee39dc2113c7715187851e03da8c2c56d2299445e88b835ea10b072403390849e3311442298f189fcf10fc7f3518380d20db28bfc4f302c545a61da80a2a0070c3c801515f85d20b2a8abc09b07a2424a8a4d1030a6200dc3cc9023067544e602c9138a23b15740d351038a62161a87fd113223d42f6322915ea133426485e50f38a960d3a862c30f05854276312859ea137402c8af50998ea61c940d35085848e41ce2bb81bca0cf15ec862504f8d46426270fc52f1c3d40b62b0911c8acb017c2b2500d80c245227f5c2f321e53f9603590668fa301ac83947c780d63f923e0c179209d1ece1798fea8f570cac8bf47938c1e455a3c8c32b22051e3e03090fe8f0f05bc84247858d46426a3bdc4e121391de6365902c82a705040a941598282056235ac6a30d6906060b78180830b05bc0c2433786460cda0abc14102ad05560a08154834705c40d1435f864a0d7a0d3c171034d06960b881a48d7f1a9435f46bb8d4a1aea35cc6a50d711dde138900c8d631a8c3584361864a0d82359c6a30d651af635286bc8e830e0c8b447158e821c52383c7410e0d1d6e3c387848e7f1e1c3ad46f78e7e1bda371c77b0dc51d463bd87508eb31ecc3ac47558f661d52381c7b30e051b863e386e085b31f1c16c40958f8e02523abc7c70ead1ce63e8873885171eac14546fb8f821bea286c7930a191dd63c8850c8ee71e3c28644a38ef2128a39ec77709451ce63b984a28dc31dd425142d98e7a0b62145c7390515001e37080068dc71b8c003510b8a92442a8c0c57506d50d7602d835ca23f018488f467186fe19c2158c32d056143be0bb90eea1871aa486150bd80c242f2849c32f2125427e273909ea12b0cac84a508986564222843c571210d41fe036907e8ca31aa432841f382f607ca0dec17903790ee619783b8833f05dc0cf419d82ee06720cdc17703350d36195834c86a70cac1a945b18d5616c21b8c32d06e10a660be829888430cc4210434f86560d3a1a5c32b0695412e038904a8f4f15e43d3508180da4202818c075206141a61959068a2ff0f5c1a7517d85d20b94161517b823a45e60d580d6a2ef105423742298c1617fa111c22305be08a28bac39320b543ae1c190eaa2e701a482d5169806e43aa78dc57520b50dbe78d869f06dd0af6033916882bb0af40ae8120a2e301940424fe9861e3fa2392c73f0e4945be18a816ca2db00f4853516b876a0f9a8b4c1c90109459e0318086a2cb02148b1c00b01a9457e2b9915e8f7f1efc2c3504b82f20afc825507d80ca41f27fccff9010944063bf87678f8e1d9a875c3230a624402078c0f1097110f621e90eaa2c305c411b81a686770c8c19d511d82e20d7411b911ca2bf1b04340515d81b601fa0e0c07102f20afc0e0515b8a92409a886c171221944e62ae9120a22b01bc81b50918a62156430885868dcb1b943b350338b4a1b042ff4f1d8b4e12e2789c07520653b2e2d285d29c3f184c2c3446988d244e23cac7250a1a1cfc3ca47a7865a01cc23683708f1b17c428687a70f821e323dbc4cf08890dbe3db8f1d0ade3b2c1ba832d1c3e01a41b74e1f9c3e1edc88a87b71d960dd48308f1c9dbf136c84847b78f6e387c78d8f1300ca04d476f51598c4a165a78ac6c120111e7e3e0879e8f6f3b2c78a837f1e351ea63db87a8a2af07f429b83bf22753c4e78a8ecb1e360ddc789837f1c3e0104765915586ea021a899c1d52265454e01e808aa25b056c091473b8fa21cec16c50af8ade44b2765d0af1d9544860b89120a29b191434050afa15e01948a68edea29311448a450afa15e387a1aec56107e20d728a8c5210c05452619285692291453e01e80869d9742bc70f8f1d1d961996196856f07320dba225c1790cc9111e22384a7089544f6030913ca29b04d478d4f0f85ee087a765d0af1c3e3b2c78e435186560d42765cf151e1e3c6c09d8ecb229700f40424f0f839a3c3c78d856900c20c942439149a23e444c1af51478a22180a8a2c4b3095e11ba8a1c2e904ad1cd601d80848e3f1cd438f514185be095a89fc03b010d44f688d9113224944ee2d185c2835305c40d4512382b6034a840c245210143fe192912321fd444e8898750a247448c3a843dd87ba0f4425c512d8a8a44b289cc463097144de0ad90d28f7308ac06a467180ae446a15dc2b505760bba2b2c565064a43fc22c87510ce21dec3dc41bf82f206fa89ac5450b3944ce31c859ea263025c06a512f8642)) (q (ReplayFast.packedGroup 6 0x17ba96ec4e720aa0552077c0ef23c1447602a911ca5830e5c96051ad809646b2838c06520e14b6e2ba85fea5b3002482d52d7867a0eaa3dfc7bf034d42660309098a05b018481652d5807214fc0c152d380da423285fc019217d42662b490989f0314fc7c052cd8ae64b32968c3bb259f14c419c52cd8b4a1b043108600a59719f423c52c9871e4b1a81ad0350d654b1e1ea9068a58b01142a6821d03351bce2b98602815702ac37e86f2a5873f440c152c180760222124c24901ad4a9602a807ea3af13a40ac516380ea458a137d1d7254a09ba806c37f20194afe0628baaa57b062404352bb87e221f2954c54b00820e7495452b98ae2166295bc97912c6099c4dc52b58a9a169431185d4a51b012494652b38ad617fa958c5210bb540ce310857320654abe02b835ea55b169485b52ab86560cb41d352a987aa0d3a953c62d0bad1e8e2a0862d0b2d02b604980dd01591d263d1874906714a9638c8736a547130493bc4dd24ed1e1e1c9839103b507260e48786a54304440aa529f810206c40ef47b98afa01d43dc529d835a06bc81b529b8b8a172c29552998a96152422052978d5616ac25c529582f605e412b529387fe0d041d55291822a046c012528f882a110a946c2a504bd4a2e0f6825ca5130cac19783e0a50f12fc920528383ca0324941528589ae136c662528384ca0c142f68fe2a503031c0ac927fa08613fa3c4c4ff01ca1c1e3838788a4fb16241b183a2a4f702e40a75279896612bc239527782b2082e82184fa840b082c1678204a4e709e493952759ee238ec1bd8f84a4e706ac12d52718b4e0ee2937d0930971491626391f32489097e2a8819e84b7097c172825a8f0b12fc3dd8784a4db498c0eb526b88261ce2934c1ab058d499e0d59265a2fa0962931c547033d130e26186e0a4c307941328feaa4bf107407b525d860e13a435e525b8a9a066a92cc4c70d65495e3258420a4ab19348dc50578182415a11fc23f24a71c4c3995251878e127c27b524f83560962926c6c10585492e25e848909ed492607c8430a48f122421852458b82131c35a5243898e1e12920c3af078d117e209847d08bd48fe27686c88dc706dc7d4450d8dc6143291ec6750cf648ee2e685c70a5548862709220a44713949115239830e0a3c15347cf882611f433684310f9e1aea91bc4e7060e488a91ac187054d48ce2f286bca4630a34155522f895e0f9a916c54b06a148ae0d882c0a45312cc1f352278a9e0d3a912cfcd0d79488e2f186bca44319b435d521f843e15340ce521d830e0aa290dc41508e1486632982aaa42f0ebc1fb521580da0092909c5b90d5948467eb90aaa41f414c1fb520d890213fa905c3070d7648267e78158a40f15cc34052058af20daa901c5ed0d791d8635e876107ed480626286570d6147fe24f83c6a3fb1da421651fb86160972230c35708c147e62bc9172a3ef1cfc3e651f5877212e28f9c7cb0eb20f1a8f8c21f23df07ac2e951ed8a92197c29085d2a3d7042c33382c49dcf06ac12b4e2380e60db270cc0e51c2b1c0c388405380a63864030805f1c2938660298e2300ba3862029c05300aa015c77351e98a8e479e01f819a9fbf01ac7ef51e58ad2069a8dcc0ef053144b603691b89e3701ac896462780de3c6a2cdc6270b3514ee215853aa32b11348ca507380da41ca8a8c51b22a1478e022819aa3a3154c8e851e18c920a623dcc553009a1ee28efc1bd1fd206fa8eec0490aa20a940ce51db808e0d328ecc46b206d475e2998f98a3ab154c0268352a127026c84951d38b5a07ca2acc5330ab218440e48f98a2bb00a4028915ca3a301341a8512380d6448a8e7c54507361eaa7f3c04b1fcd1eae02387aa9d8b071c76251998a8a4662886c563221947262a18596a38f01cc830453d8a7a06128e2c3b30b6142d614682c49f7b056c035908c9c9b01fc85a81a6805f00bc726813d1f7946f60388ec4a3330e441a751638afa06f2875d163010d42168e28720a02b0ce480a8586a10318a42064fc18c6e167a7ccc03103f2060a7c0c03703093d9602e81a89e7f019c8a74f238a1e416a76dc03f011539de17d8ffc8e3b151c0cd41c98e321e642c3402f9f7a00bc7b290811f32421479181c9004e010401e803b1f023b6c73b8377085207e438e41c99f7a07248408f99210a1a7c7e08f2300ca3cfc29f90ea9e7f1a7c7e08f3f1e454566214833a9e7f01940428087039a0e7c79f8f81007206148de8716a1d73e041cf8086a10b3ef48e3803f0392074c8b85081839201947de802f1eca42040138041007e00f401d8f811e463b6c73b842903f23f140fc908520c23f02842c3830e393f161ba871c9f6315ac8ac4f0b807e021a38ec53f03061c7419d4ec58ae2151c3dcc1bf037a06747f4819a87d7154c0ce41c99f7a04d4785402f805e0dd41f58f3f03920232017cfb11f7a0fac79f8067039247447c091c91db6473c73b802f0f723b148428fc523323e641ae874f204610a4875833b1f8214b42b883a10c76166a8e8c041073a02228e7c3eb1e7e07240338734a39b154c0cd519987d63cfc0e48fb1072e02321f5c3eb1f8246641d08fb0a397084c0cd466580d219928ccc08d0f723b1402c91c91db607540e78fc11e46157401a91990e2d47267de803d026a3c2c032808503aa471e34f8fc0a10301a40438399238d) (ReplayFast.packedGroup 6 0x150c0eb81a10d9a345454e891d17e20c0c062826927760bbc99981e3058a08e408592dea71f061c17d828d054e448401e8145020a03ec177822322b64e3aa03c6a926e9501617d814501624ddc15353ad9fee02c49d6540382ca331aa00ce631c52036c74c53ff9eb63d5c3068f58a7fb088417786a924754fee0f081d927f3019c866518980ce46229fbc03d05594fd62f2935b27e73f3c92e522b823248aa9e9c31727a54e3e9c782c2a7e343e48b853018b9a4c029f7c0b7043d4fb608e82c4a7d73fdc17482a6a7d302f49eb533789a24cda9f3c39308e14f969018b06a7c70324073461f861e079c17d818703560884808861f03b14f8606384e725dd44b6279831922594f7e14780ed054d4f7633e86c8a7b7042c0ab53d9942e4d6c598530da61a0bba9d8d3b104011afe33385df0d7d4f5e0c3827f04454f562fe908aa7a717f42fd9374a7a3031407253cf8b9e088a9e6d33b018e38629e5c75724814f260c682a6a78f0c5c2fe82590af64ce29c3c31709e63fcc295929f0bfa0982896d387225a4ce2901c4e524054f161b28474a5eb0b8c17492f4a7874bf49e0cfcf02ad47ae97e91eb02ad4efe25384b307d14ef60be9376a0af497482b91d6a45f129491753bb8d5607ac177535b89d24d6a9dcc06301114ede2dd81e504054e269c48beea6e302f49b853b586ae0fd29d1c06303ad4df61818158a6cb3f5c3595311851e3f2a96fc7330e26054a94fc0cf26f917ce60a86d7253e314c2f9816c994319f416245f396c617cc27985f9211619d433d88cf11a632b49958ca125be2baa2f9cb63177e4c4465083ff06260a3435393a30be60bf426982ef0c424d929d1cb63177e4c4465083ff06260a3446788d30d4e4ce433d867525360bf426982ef26da4e8a995d24323ee4cc296fc3ff25364caa93dc10124f54a7e629828d0d4e0c4c17d82ef11a62bac2ca827f030e4a7c0f082a701064b7a9d9c1d900ce07829d8c17f054d4ca6062830326514ebe03680d4a3770ffc8dd53ad816e00929d5c6530d614ea619e928e9ccb029c732530d85f6083498653a7844e18cc10f526f829a02f493753a580e206f29d1c3e707c2051419f833d27431974155539f81f60404012539d85d209629cdc4cf26794e6619e83e4a72f194c86ac2fd21a94e562d986aea663131c2e09330a7271694110539185f60ba414d821ea71f06c4860538d85f60aa4155819502924e2e7f9852aa713031454d538783821f04036917ea28f143c8a3512da25a1f040388162a70b078c17753838c0e06929c0c2e905be46ba9bfc2e905be0aa29bec0cd00494dee1488650a6f30aa4155804903352dae2dd8b6aa6ef0a3c012537585f63f2c7ff82910a554dce267833d263a110211fd09f060608fa988c26503ca0bcc26385c1014e4c44396873f26e54bde03392f6a6e74904656537189a6053a999c67b26654dbe0d680cf04b54db61d983b503e54dae18c816ca6d31a9c84584b90af2192c2318686a35f3ffc8d782eea6cf31a40638a56a6cb46a40f980a107cd1c76022871ca6c701b40df5361830e076a9afc29105dd4d76195832d074523ee26388faa6b703140ac53598686196c2aa53578a26143c343535589a2053a9a9c2ef1ffe07ac295535180e21f029a6d34d17ae031c517534f832a088a9a6c0c501922a0a9a5c1e901a94d267f990c08cc319845835347808e0d4a9a2c64b0a554d0e031917ea6830eac1d18069206d4cfe2ef86c8a67b0cf41f0533b818e139c0ac531b899e4c6a99cc4f306321b2299bc105029d4cd62fe852aa66719d42955331814e4902988c5c126214cbe0f591c4a65b05141f4532b8bf2165413c863ea653138c0ac532785fe02f411253258bf64712991c31105dd4c8613f818725c60a9a98fc1eb0b61472e02291caa63b12cc1f0531b85f6041405e814ea4b316e492c5319831e078298bc33f0aa94c560c7852aa6270a6c1135311814e081a987c18f03b14c360a282a6a36f0a348db530b830e0782980c2fb04ea06540f38220a5e717d42fb852a9dbf1a9476f52a189a24c0219dc37906754a0626c9280a48f12f492351bd838e46f2919c30524654a0e13a92f29fdb135c7f6521d89ca4a0a905c4e325414566274920aa2430bec90e4037806e45620a1c059224102560a18094851705d4145530584e24c1297ec4e925f94b0603492c0a3cb01848f25127870a449a29dc0370a754c262ba91d88be30fc43078561046a168c2f84fbf8d2a3efa077c29f01dd46b62a791aca39b01348e651e983a647a28c8c39f232143be02690eea60f0c1c7e98fcd260d423e91b908f1f8d4c1e27492fd02ae199c0858472a60b0c5c2fe81af20214c0e0d8806303b54c06962854d033a4bfe081814ea5fb0c1c35d52fb83563ea297ccf4b02663bba97bc06304b54bd61479214a5e706bc2fb9010a5e3351425c408f811e055a977c1591c2a039a976c4e30222055a975c4fb211e1aea7f6c47b1fd93b9e1878ee6a5c70ba416e81870441485612c825d012e4852363c30d06320c5c64680d725c6324c36389aca5d3113c74546c7862e0c345da86cb0d8e142c8708c94a5cf01b486652e5809610f491652e386320c348d352e1854e4b7e07d90c0a2ff0c648bf5117879e0f6c25c433b8ab600b4298848d090e445c19d416182c20c5c06b45ef8b46))) (q (q (ReplayFast.packedGroup 6 0xc845be8bcd01ae4d3474d8e9707b24cdc5ef910b0cae3a7a35ac2f3098a195c900848d0d6a1f2405287692492053a5becb3117e22fbc1358feb03c6508c1774ac3910a1de456181bd110a1b34a1285f30d9a2df417982fd175a4cdc17981e5271e32b49f187010e52314c9d84bada71e32b465b93e324023f5c3804b7d837a2d8a561c8850d9a2efa54fc65301f23fba47ecff309a623f2541d43523c60a9a442c885110f059436b488582da06f4443831d175a22149e18a9f17122a0c68b4a9fa7860a3418e82fd15860bcc0f28a83153e33e484f870d0e523f5c9008d0727624cda541c1e5243a2f5c5414ac386422df2442c1bd175a2fc44428ac2975b2eb45a88c83243a31a25f9cfd724012f9e199843497af03149294b7da7860a3417e81bd142e2e2c9ec80c5198e2dd43888d5703421f0c398806d0472434c167933724022df25bac4e9060e47aa517c7c32401221e0de93b3287250dca1d888504ca4f0c5c58b7527b23f3c9014885a69a0a3417e81bd110a221c5988a2f17e62f5c74a82f3060e475c8ac81b10e1a199c3368fd7058a2f9c900811717be3f7499b543b971209945f851eb9fa63f348f55439861250de5a88265175950d61538551055550ce0398126a7630bf4052814527611ad6179820721e21ad2915c31124554c8e1469322a84b50945df423f83ca08faa18cfd32415080e15482ef02fe078c1015315820a43541568291262950be17781e3285d33de54e8d1503ca031411f8cf6a85f08fc5ba542d855215349bc542b85e64802a14c1d903c2019c8245427a6da0bba9f5c711198e1cc49f5542584ca2d8aa11c28d1759507e3eb871325d950760d082c2a82f01ac0905415837a2d429f6c28d27d9500e278811d02c54fce2bc8682847f179c11f53eb834208e29f2c26904ca2e1a929ccc726b606849294d57851a331c9ad81a10e221cc46ab4bd797e22cc45eb932b17994f0e1818305153d494e9298238a78312d42558442a7672b0c1328ab498a70a3462942178162085c9d98024a75b13cc7f9538d8ad6505a9c2c0c901c94dae198832b0891023e271808ea6c7079c1388220a693057c08c811326911d862728760a687018c0338256a61b0ba414e8220a5c30bec0c993eea3bf147429185fea3930bec0c992de9d2b2fcc5178cc789d20c1c14682c30cf62486333810b2785187e26286ac837b06f430f830d26d5198633691588c3f1b5c18e81bd837a19844908e952392234c467816d0d4e331c7e581ad0c3d472633086d6a2b7412c99c4921837a3a548088661119e234c49086dca2330c1c27493c124b93a861d0808c9d2b19840de82750db9212e06380e68cc319840bc81bd04e6079c425818703563fdc0d688b327e5212e0de866102f22b740dc8fe90d4e1b4c980884b1fd21aa4355852a998f079c35393c71fd2477c9b1807122fd248e1bc8e328cc306f4139941d037a09cc0b281bd2022079c12b89230cc2079c12b806b0cf62b72330c66103ce0bec35380d3211a007c10f819527a5248e4ff870b860e331a33dc28d05811986369892512462482320c0652685187e174828f275915961d38406837b446417d81bd11a6233c30f8aeb030e190414681b1054e04042b24641837a05b40de861f225a1b5a30fc1bd18a605b414682c1119e234ca014565830e0bec33041bda232187c17d930d037a061c0b28565051a06c489082a70ca64ff40a28105029203ec7fb822305da43042d9915b110e20ac7f98911058a031426a84c50216055438586ac8acb061c0bc82fb206219ec0f0857120920064036807125c24484153941527760514082852b0446456c320862d23921b4c1ba86b7269a2eb49c68ea11d2a159474252e1830e19ec0f08571209201b417492e31fee18b405e8145269a102c73e81371c111b0e34386c3243519ee0c3817905f6019c9f590490a3a19869f98ff705d24b820dec16522324c345618add051a06f4038867b058906f617d8add051a06f42bd82c50216068433089ff0606054c38887130e621f5c06b8d57283e1b349f28b1e9aaf355c9c28238a82b0beca0a54218cba0aa2a0fc26916354c3688c930d283b061c0eb81d927d6061c17d941f22420a9c2a18145020a03ec7fb82230cba05ec0f4862d0a36149ca0e541fa7d605f4174828f25c63fdc2a0862d017a02c42e985230a32507601280810b2d506e0328120a833162c295538d84d231fa986cadd051a0b0c88c81650cf70bec14693bb0cce212c424866113fe456458f86a7266619ec33a86c3261a06549c685490445505e2b686c8a7d7061c17d803d00764faaa0ac1950a860aa2a09c57b00da06f2a08c56d0d05503e00580d0a81b0e842cf540b884212e29fac30327e950261829220a80f0a6c1775405875a0f1a88cc32122322baaa01c11902260bec9fe90c1004a0bbc05884b702b6028a9fec2fb03260404153516580c645929f9c0b728094e3e03e8c92a23309f488c52df8076087a663c1e704ae404406085df27e6475a30fc61f1639248698085f50bee501c979461fa5be1b4c96f8d17030e0bec640828d054e331c184827d28062a74490891d0c3e2fc406291590cce0b1416193df00e206cc08090c127f94b7e663827d19020c240c389210d4e4e3c0eb81ab19020a348908187198e09f4490940306120bec353938f03c2) (ReplayFast.packedGroup 6 0x196c56e81ab03b12b76179828d13fd28be14686451a0e32824ffcb0f13fe28ba50bc65304060a3435a830b05fa05940de8a170da61a9c17781e315ba149c28a8865123619745eb87b295bb0bf414686d30d4e0bbc0f681e3124a185c069825b03562c6c641910b156a3fac56e8bcd19ca102c2dd8f4e942f1ad41858925040605940de86cd1056285a492c17b02f20962415c28d0a4e145441589250cba331c0d58c82942f1b3435a8203051a185c1858165037a2c046418a16960306ac939825903da034a50bc1650d6a0c2c10188b3051a185c0de8add179a285a56ec2fd033603ec0a48145004a07b4945809f194219742a4854f14af0fa450bcb0726562c024ffcb1f16ea27fa459c6b5037a285c5c58cc703562ad230bc1b70dc601ac12d44d5851a145441589251a024de2101cc8102ca1354a0a820318fe177c13593670f5e31a2101c6170d6a0c2c17e84d50da61a9c7ff820309a24cdc08290d500864dac97a420389aa1ad41858617282a0bcc0b2820305d2097412c806d208e295c63f8c7104d6195c9008ef70f9604c4381884b18d1080e17e81650d6a0c2c26a86d30d4e185ca0a8fff037a1d1415582a90292080c0c785d518ee13bc8458ff32075080e17e81bd163650b41018c7e8c2f1ad418582fd09aa1b4c3538fff037a22cc2ef90d90bf61b142fe94150c2e134432d86592715185e1798653221631fc13585bb0d5e00bc3e586950f62185a459c6b506160bf426a8165282a22cc174825d04b201b456e908d266d2b7635a82e904ba09640369047053e06f48858c7f04d616ec768812d1de522cea0a86530d6a0c2c17e84d50da61a9c7ff8165037a1d1417781e303da2b7445985d51d364cdc0528c7f0f670bcc13585bb0f6643c43574e9b8cba31dc3228cb789de1b22459c515116531de0928a5718fe31dc13585bb02223bca641c2fd266e041454148b394ee0bf4a1a855101f6452c01244d58d6a06f45a888b309aa320c74d8c61179a3f740be8291196e2b727eec2fd0d6a0c2c0de8b5119063a6c6308bcd09a6189431486211166435415582a915ba03ec0a28177031e0f9c1f28cb706a20ed46508025049a02040ef4c8382ca0bf445981bd16a21ad41858c8302fa0ba4148825d04b201b456e81af01a6423482e800b266e3a6c63084d325360f9c1f483ff0c6e47448524e9ba65631a2641c2fd116606f45a886b5061643543a282ab0552040407d814502ee2b740c78fdd03da00940d6825b00c6077c31685950c6e0d441f28c61014e170473844d582ca1b3426a85df1906295c9b38e5da4ba0c1c274920889ab059417e81bd16a21ad418584d505d20a7c12e82591d3601b48238add23a6478c99b90fb0a92395c0968e5ca3c709749698258a3a70ba412e825900da0a3c0be88b30b66170463084d3179a471497a91d289ab059417e88b3037a2d4435a830b0e8a2b7453b84d5020a03ec0a48145251a452c8f191eb0a52145c32e51eb85fa1d1401281ed05de3f742a48db71a9207e46cb51e3916616cc2e08c6123a600740699294a3a700940f683b51fba153c1f4514b835a4e8c12d419b854e50d40cd44d585fa06f45a88e9b054e05fc0bb94350d6a0c2c3a2865305e63f7426a81e304131abc87882089d370294053814f09a6318226ac6b506160bf43a29435054e05dc7ee81ed05da29dc32981bd02ca2d4417985b30b823184269814f229614ac32c84d50f863a6c35844d58c8e19140bb91d3004a034c07b825b021646f431f83cd2146135452b8fd326ce05528e9c1ad04b603043e3806f08ea295c7e9920b18ed452e2c581af04b6077c836c06321193f7617e8ca104b206bc295472b8a9a1752101c5bb05e636dc101872b0f961acc74dc4c518e13a560d7825a9aaf177c35c47458d561d12686c6d30d4e1b041778d07849a0b0a682c24b1f51046620a84cf067a1102089c11902260092680c1ab198d33de97d815b24e532de312862125e6063c98b90a499431aa49af4043808601141564b1b956a09ac58d41bf84ba095c2bb81be98a7133c8364bf1813a474a5f7ce271d2e036c7304be7891a34025efc5810c392f5e05293368c830bf432081010076053a320c641010d2f3626982fd24f52efe8a58735029d2df632285a10cb92b0e18c811d19412a6e20e84b894ef0bf408093c88d6b2b0c36e81bd15862df49f281650d6a33dc5c44885a86a1c9e851865c8d6b0594442830d037a2b0c5be93e50d4e0bf45e681e505e63fac39385bb0d6a29dc2698a57051a0bbc9b68a9b0f921f2c3b4872b2762080c99b814f0ca6442c54680f907d213142468be695374804357939715191ad62dd82f303ca1a8c17e8141018a0c0c35a8a9b0f861f2c7e9872f0e761cac0a982390512042c0d093b10cf64cdc6384a9b82820bcc35186b30d5e125c32981590e1a1ca416c828904051ad618181410b760bcc0f286a305fa48043e187cb1fa61cec395815905124edc24e817f0d6a0524153472785e62df40f286a3037a2b0c9f2888505fa2a6c9c48bbf0e4e1f0c9008d05266e4ec41468c7e977f0c0c0a08fd30e764ca40a98c7f05122efc6864bcd82ca221418681bd15862df49f286a705fa2e1c50b80c516a20a34a174bbf821632825becac316fa2eb60b286dc96fb2b0c44281bd02da2cc45f88bef0b7609ac35382fd061a)) (q (ReplayFast.packedGroup 6 0x882a45d4871c5e52261bc8e34a90f0e041c38f68a90b130425e8914a90715342ed404380864342a40c1fb03f239c2a3fcfbf0d223edaa1ed43d126951f62c59048a213152488485daa8f7150c2a382a8a8f315141a85477898212f465d5475a03a1ac2986c2fb26194bae26d92eaa8170a3ca0552b18a264ac2a05c2eb0522502aa39c2fd277a0aac1548177273d51c626983e0a8df43ec156546582ee5192376c4dd0dda0552a18d4310ef951b614683130581465e1479196a3cf15348f3420b89ba082c0aa546b8cb60aa2861c659218551a626084bf138d519e2a5863ea6a70bec9a95425883619cc2395423a84a508aa32c17903ad518e7c18f9b070238e2a30c3130d914d1e2a59346a8bf0c4c33a91d6a8bb01a476d545b89ba082c0ab5459a6661b22a2bc03f2771468e353828d234551560ad80f6a8a7153c32e545180d601b433d544f898212fc53d544d84ca2ef2a25c4c1097e3292a24c1311c71511e17e93779ffe4ddc177544581be38e2a21ca0d1446099449d543b957250ec5554f3b846a08bc79d4f5b846e3d6aa10c51b0a1e1972788c17702fa14a428b94209cc7398c0ff8f10a88313f48218158a87f0c0c93b481d903a201c9218834a87b490c4a4543b84ca254266ec4c1097e12f466e54399c5204dc7675437855619149d0d435274112463ad84fe8717124403e838aa85f135c22d542d964e0bcc5e152458b820bcc922542595de0bcc555542395ce4804577541f86064bb29f1d3e302c550760388470a833179c74e54158366077aa07c5510cbd034694a80d10a55500e2958011033d4fbe031940f010d4f962a6819ea7c70adc17753dd8a8207629dbc18927dd0ade15b93b6a7b3380c73681391ca53fe60318ff8a793002c00480d2a787067400a851305314d167f993450971034685f801f01a14ede07993b38c9a0a629d8c7290401339e27280c919cd4dc617f9370a5ff134417f80b725fd4e8e0389046a7330314977535b860a4d6a9c7d053242d4e2e278910484830c3c12053899fa64bb29b5c049043d4d9e02390d0a6bf106c25c4a9d953a44fa856c5792159470e01f90a6a1b3143c86c4d158b9e4c9a673c5ed242d2e2628d910e96d70c1ca0f92209243002c8e14731816e053a144c30f03560c1c27492fb12420b0a11cc70d0e220b643988289283a08e235ac6b519ce2e242de8d148d6b1ad42dc8b6a8d6b1ad45c351eb831247aa9a6c18b0445493626783e9249a0f9a99ac18b03b14c5e2c89418a5eb087c2d292d38a9a174a94ac01d002e034293dc09f0771494e00d801501a9493619e840ca493144432f5209899e12e41e88448a3ef16cc11146498c92197a8f5c0bb043d193e327841d0531475e14a82c2a3a709c40d5916f861e40428a5c41f0ca143e6354829705dd2c7e7e98fcd163d43c60bb817903b143662888608a14b062405d8222998f076466381dea0af031c905503b8bbe0962815c6450d053f7613b825a9ec70c4c9ee4ef78ade14aa779c04503ad3b46209842e9d370c44a014d0d83563b9c12d886585d22192683c30f035609dc68387130fae4bf492e86670bbe4992683c277060e13a451781570182042c67bccf71dcd34060aa810b24d24bec360939c99ef0ba497d4bf1849e2fc2663c03f04bd08ee0d0823a995b01e40714c778566095a120cfd31f9a2dd41748b1e847b0904169823c98e3151c1114bd787fe4e625b1c3470aa92c7e1839056963b143c32f43eb809a0faa58dc5430cbd2c3e006801501092c1e2fd9334960315dc2ff4add9d5a39b406d8e38950705145414a9d8026002405f4a5789d20c1c0ab4a2f860e475a50bc349020e40f24ffd0f9214d23f61e291f724851ad62e08ce4837b1ad447e81bd13fe09e436e49ff91fa2baa48dc363075124460f680b322d123f619081bc9167096412d81ed1fa920ae29085190d0d17ce20a8203867a40f20dec203037a1b5c36e816d051a1ad42fc8cf715d506f60de82030db913562a485d4837b32042f982e90c16135410186b5037a05b441585f909e609744598b63195a4cac81548b3851e0bac0be83bb179a23f494f419983320ab23bcc57b0d0d17ce64084d504060bf435a882b0d4e17e47ff82ef03da05b427985f30556040407d81491fe64a7c012917f0c8301c412d45f38d6a17e499c84f305fa1a9c17781ed1ffe17cc0de86450c82145428794350d0e040407d9291253e058a320c64509e61a9c17e865d09a2320c3208ff30ef24e342bd81de9057080c36b47798e8a233c29544d5840645bc35a420385fa1ad40b2830b04060a3426a87790da61a9c177882b10cb1b04683482b85fa0a3435382ef03da185c069882b04b51de626a86b50616080c0b28a9d0ef2345c663882b83562c7226ac6b505fa0c2c101828d0e8a06f441590d505560aa408080fb02ee135436986a705de07b44328025036e493430b48658a2a219448d89110baa09ac2dd86571ec5135617e828d055205dc1558145029203ec08090d50d6a0c2c0b281bd0d9a13544598a170c4a27fc0d592fb031e0b0c0ef92f30cee467a4ffc2f313fd285e14682a902ee185c5808025285a4734945809f14ad20ae101828d0d6a0c2c17e8a171a1a1ad417e830b0406285c517828d0e8a05940de86cd0c4a20ac56e92f30cba42dc0bb81d919052b7645986b50aa2) (q (ReplayFast.packedGroup 6 0x181c0e28da5039e36d402d8d63045e01640d1405b83a607140e780011b6a40b43038da500b636141b98d6680b71aac353805d1eca44342ab81a3240e37ca000d02d0c0e073c0e282e705d641c400082c100b6157489c8f650d5212c435384b51aa2018c1148d8b06ba35fc23880610d1644342b98d8686bb15e46c08397056108a66c184b1096a199c89e8473034a35fc118919d1b0d016e00081c51af604d46d14001838a073c83882290f32408c00085570aba14ec9664001a05a181c00081a9000207140e7902d20e21d3402d8d9f06be11341ae86270d560bb417386a70ae653c4304435d86ba41f46aa4627838a367c816874d1b5a446c6d1405b838a016ca74453b838a0cb401f86ab0d5212ac25a8177220614ac6ce8551031e36ac29d8d6d01da469202dcda10f4d00060e281cf205a41c411487992046181c35584b7096212ac0bb80010c4e016c196857908da42b48818551174a368c6ce91071b552e9689c81a504561f446b08d59220e35a202dc627039e40b483886070d561a9c02d8061174a069411892a91ba92e9611581a480b707143138001039e41c4114879920460bb41738ba504b215cc8818d9d259e15cc8818d9d1b3e016c6aa80650d561aa4353817702b6423406985ff1a76007c97983bf0a9a369a5d2cd9f00b641946aa4627838a073c81690710c0e189c5d294f31b3e016c6aa54f3a27201846ad4ba585d60b9c5d24d6785d60b9c0e28ba585861f1a313c2eb05ce071416181cf205a41c430386ab05da1a9c3138257174a53cc89c823129ea359aa79c6ab0d4e355411a94f51b512e960d28da11749189e17582e7038a0b0c0e7902d0c0e0bb4a7981a51fca09643138da1872e3682a7ac5750c1153ce11582eb05ce07141618fe4a9d71a546dc502d839e074c8168db520e31a7c6d9502d8f2e1d0c0e281d3045236948388dd1205a44f46f3502d83a607140e78797045236943a190711ba215a40308df729d6069c391875121761134816857329e540b66d2856900c2069c391875121760bb417382591be640b46b180d702b636142288de6a9e71aa43538680a9e341f412b54ef8a1e1a02a75c1d31bee07146d286ab0d4e08ac1188df3255315cc30451038d561aa40bb832b0aa614aa838c1d3038a36940e786ab05da12dc25882e7095612d40bb832d2206370c8388df7215a14b42a8818b1bce11046fa8427220e0cdc01983bb1a8e377487e839704ae358c1178bc8a0e3074c0e281cf065a1aac35482e705d605dc33382c320e214ac2a886911be9481e1158608a0e3369417682e70aea09646f98231174a0d8c5d58de708a604ec6c290711ae9440e1968da50d560bb425b86a909620b9c25582eb02ee154c1c990ad0a560b0c2ba82591be608c45d242298d5612dc25884ab02ee08a41968e1f0aa642b4a734e1f865a1aac25b86a9096212ac0bb8e1f215a14ac2ba91030d2a3722881d0910d2a37fa84dcdf92122371270fc54d0aa2387c2ae869b1b55387e70f86018d3637ea114c6ab0d4e4aa4a7592cd0c0208ac84d8d9d29d2440c2b98228a137538c35486a723ca1c8c3a890bb089a426c34a92071b91426e35391030d3e1a54305909b1bdd53b628586d28c031804966c55b0aba367a300c6ab0d4e387ca7385730c02182c88192cd1b8953ae35586a902ee0cac2a9852b0ae6539aa74c6951b59539e34f94e58d2a37ba954d2a929c71a7c6e752a9a5521a7c6f552a98ab6184484885870a5e4aa434f8dc0a5531a7c6f492a91bb5538634f8da2a13308c484c435d8e9a181c89c8da906ba367aa6fc56902863f4496a4e5f83f6397aa6ec067007e071404454db8a9e52f2a6cc5b92959535ea6b89e90b822712a6bc5bd0b76271aa6ac56b0aee076aa69c29b2371534602f845906c11efe2ae87be98ef0ba463b54cf8bca3b7aa66c0c5288108fe065823ea9970bcc2dd94aca7a71a9c9e9544189ba1304a2054c989ba52b2a2cc30f28b1531e0e28734a2a701948a9471f80c208c4886871f04d953161d983e6a987084c38e50bb8ad242ea3a4c3bf00661d243c944a9896612a422054c189d6486a372c4bd09ae1b947f754bf899a053aa5ec4c91fb552ee94c85d31e3b1aac78e43bd8912195c26386a30826135c925877d0efe1d9c7eb842d0d621ab416883bd0e7152e630c87b10f0552de3ad94b5892613faa59c56f06d552c61839220a41f032c907532589ae120427d433b860a4baa02bc0570675480e0f79324a2970c149014297852e452a984c073261152be015836ea42b249490a47cf89c21f3aa56c4c1206952ae1828808a44b136c91284fa9eb73f5ca544f3b85523f9c1534f279e763d6c79354a985e61ac2a53c4db09ba28121a8c54506a150fe062943ea94b136c26e894aa94701c475e54a1a486258a9bec0c526f9527ea32859ca93b2fbc06f80dd1c05525e2be852aa88b1114221865b2803011c1a74e51a88a3d2a705d401292e382c0708e50a68f0f7c9a3549b83e216c2a22d4451d59522671794891c8952662878370a92f037406f8e04a92b12cc2548444a44b48943be549384ca2da2922c0a72489524600d800d017d52360bb948c8e4f153c39340ff801a0a3c07f819aa66f0bf499b548f8ade11d28cbc419232d430e14890c2a90f0e1c7b74351808e0d427bdd4871ef60dec7c7548d82f6) (ReplayFast.packedGroup 6 0x440c2ba8d3320d20eec00091cd03ea154c0298d2f05da0b8496487ab044a34c43a6913a80a30cb435582ed096e1aa425882e709561a9c17581770646014429883870116361c856852b0aae15d445b804f00e601bc03483690596098468d8d211a6e34cc11b817117562e9c5d981a70bd219bc3ca48b780a20e1c1ba83831a5a000476d408b80a20e0c1c383751e4601a469640578002022a028c00100a60144697837528b9014e0bb85470c6901461c28de68003014c0288375209a014402b8053038e00046938dd106c30e246e7405180ae014c0e38d3b1ba201440c78d8880a3358c45b8053038e015c69d8dd10a62372c0e18daf1a4600b46b383611ade36840c68dd71bee375484887990f36408c37a92cf00fe04c41dd804f00a235fc6b491371ab537de35586a70aee35f26ebcdd30d5612dc35484ab1a7e0fa43a481fd077e375442f90b69b430d846b78d3b00ae374c45b8053038e374429881c31b5e1aac3548177033e500c02285771a7e1d246ea4d6f80a6070c02b8d3b038e37440008da086c3014c0e380571a76374469188b7005a070c00086ab1bae1e648118361259e04c421183bb026e35fc2ed8d6f2616062486b4dd780ae34ec6e58053038636bc0e38dd1116e42446c48dd5030e4ad26d0d30b1b131aa434d940f1bad358e69d80571a46014c0e18daf01c234fc0a28d629a7705dc0298d87031e06442a88d671a4636846c48053038e348c0bb8d870aa2359c0c8818f1b4234ea6c4c69b026236226d0c4ab096a110486b8da8916f359c45b8d229acf348c02b805302ee154c6b38d878d561aa419694969a47015c02981c700021aac35481771a5e349c196857d1a4614aa6bec6290bfd35a617682e721a2097202bc053038e000402b8d7d1a5d3586355872b0ba608741dd8d1900664b3a691c5511b0d015e02b8053038e1a2a02bc05300ae440c2bd94e680af1a6c45b80571bda348c15280571b41348e354940e916f04f46e048af8d521a9c2bd8680887f1aa435393f286c314c41c3912a80a70d8421f80530d151d4683d8f1a8d1704f46f341d19bee1aa43488df5281e0a9409b8d7480a7014c25882e705d612d40bb85470c6a07442c5856d058611bc35386d30daa05a409241d182ee151c31a81d106c2000435586a9220614ac6b382e705d61a2c1bd8751058622bc17582e705861a9c45b86971b4522de45b866d0e4522be17682e70d4e36e46d688a90b2a358412c8dff0462426444685e311111d46345837b0d521a9c340844d1ad21c8e87f90ba8d171aa43538d9d0ad21a2c6e48681089a017488f9113255d1a2e6ce86f90e461d443388dc086c310fc00081771a5e07442a386351a4e0d84881868a86c334842b480611a460bb417386a705d6162c2b6856b058634dc12c8d33224a08c43918baf115e2ecc3a8844d0bc60d82345c6351a4e348435586a90a561a2c69b805d1ab315a403086a90d4e4654340468b9a46348435582e70d4e0bac33382c31dee22a46ac85950d153bde1ba8d290c6e165a31ac6ab0d520cb477b42158c6a085289cc6ab096e12c42558dc91b76446e19690ac887f10fc838c69f0d3640b66f6900d8d52503c15285511b034f0432e443f9b0210fc6d5c69f0d3637b221fcda9087e154c3548663054a36a609e8da1826e35ca6c5c69b1bc5361e34d8d349b0300046bec69f1a5935ee09d8d1c9adb1a540174d69827a368a6b3c13d1b9d358e09b8d6e9ac31a9c8ef4d5985da0b9c2ef823104b221c21aec3bf0671014e02981d106ba356469d869506b9085635582149ab3074400086951a5d1d36355860b0c1a34c410ac2150e551a2e2ff8d3286bb014c0e882eb05ce0b0400086a90d4e0d7434593f31a6d1a2e34585790e991a2e19686ab0d521a9c0bb852b0aa234ec6b08d590d15358634d8e009ab31aa425886a7096a1a0c2394d3b826236121aec2eb05ce0b04000835d0d521a9c69d86831a6d34ee09886a90d4e1a0c6c5435d80020d742b98d370e9b04c46c5435d80a6074417582e705820d742bf46279bce0e04696405385d60b9c1608001096212d40ef805b0c4e155c2c5856b0ade11e40298d371b5a362c6ec900d1bdd014e02982e705d60b043a68ba585da0b9c12c86a71b5e367c6ea8231115d1d3617682e704b21a9c3a68d7b1b5211644578c7d0bca31e23a6c6a7224a1c8c3a8874d1b0e22bc1188d7c915f2eac3368bb28e9b1a9c22c94d118fa31e434b85e31bd5189e0bb82eb05ce0b0400081df0a8e016c35586a9220614ac17582e7058212c425a832d08f2189c6cf8da31b5a113c4574627865a017425884b508f2189c6c58d83227a35fa313c6a7116e22bc3368d37026637ba02ec05d1a5a373c1bd8dc080bb0174692837f1b7501761bb83851a4d016e35486a7282100060e2800106ea017402d91f90c4d14ee29d8dda8c4f0bac17382c106bb12c435384b5045311c4342405b80b60004114835d29c514ee1c18dbc86bb0df4a7241cf839e0de41be8dc0839f373c1c18dba80b7000402d81d3038a36946c282e705da073c01f800106ea0bac160916704ae36d46b1822f17620d746fa8657172243545d4435d8d52503c152812d1ae908a6000806906ea3c2a02ec00100b70dd48e1400183a6000402e805b1ba1017600081d3205a181c0e2911f1b49016e00081d3205a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c31d40058d4e1b4a001c0370b6a41c400180051ba200b469740058002151c0298d2707420da40028dd4800741c42da803700ae374401b8dcf000615b434b8dd8800700dc2a3800300021aac35486a702ee14ac0548daf0c6e213430785ff1ba902a62a380371b7600041b091cb108a0efc69f407f85ce0bac2b6857102e1015e83880530d15001601f85df000a000417684b105ce53749dc80891b3e356c1308065046e2f1c4bd8163018e2892016c03f00d20e5c02b4003806e00b46dd8dd300024b1469f80330672374410a8daf0006375400290910f32408c0cb40038002000c69391e703ea4b1469f80330672374410a8daf000a1a9c31181a707764b3c3a386fd015a356ca2b83fd0da5000e00092c51a7e00cc19c8dd1042a36bc00286ab0d4e038400190911baa188c0d3807f0776367c96786f1254901fe3118b00800700049628d3f006600143cc879b20461bec37a85a300fe07d400180a8867308546d78001258a34fc2a680050d561aa435381770c5e0ce469380e10aa2367c2b8852b23be1fc43fc87ff0bc637522a8c0e10d561a9c02a92a50dde181c88692b31ba90ce6000940c805b001400086ab0d5205dc1968053005a370c6f892c50a9a08546a38d870a5636d40198da50aae15d46f982310aa20ce4697455181c20154726402d8d561a9c01685751af900b601682151bd21a648068dfa86730e5ca2e402d8b3a00b419c800500021aac2a88df9258a1cac8f3855b1a9634cc1ff80e112a5154600290910f32408c2a885a3800a000492d855b004e4b422cec03702ee37142a68695227100b60028177005a0ce484d854d1b0e387a19cc32d0d5612dc25884ab02ee36dc2a690ad29d500b600280010f32408c0168db7258a34f40198197a59e0eec31881a6805b1e648118005000200b46fc92c51a9600cc6f58741220e168a016c799204614c400280010c22065c57b83970aa215340d38d61077600b419c4551800237a43a086990b39065e19686ab096e1aa425884ab02ee065c2bc90ad2476154430041978f2e181c2e1832d00020bb435482e109620b9c25a817722c615f422580751b0e48ec0cb9037044a485408b84728b87000417682e10c6208946d392c10462447469845b5806e372c0298ddd1b1600dc6e580531bba0cb435584b7096212ac0bb8551215a1a546f2455b8d56520a214c06701090d762bb86088427019ca6341a78d564b4a01bc0371b7a0d742a38671034e03e401b8213000a00040bb842927821aa432e442981f21aac35484ab096a11246f184290856170c58988470b72189c295435d8ce2069c07c80370426001400084ab096a0d742a884491bba156c6f1842b16262bfc2dc914886bb00dc6ee855b0ce214dc01b8213064a001400086ab0d521a9c0bb866f23961bdc6a0860d077e0d746f08b03108a210c58287430b6a14ac36f85730cd23792337c55b0ce2069c01b80050d5236c4309866e8def14dc2ad85870f32408c1ae8d408ce3069c01b8213000a1aac3548ddf0a9a174c305862d1bba156c337d149084610ac32e8de28c770c8436a442995ea195c57c41a78852069a2e1cb030cae2bfa214c037000247746f1869d1bb50d76019835c834f35c401bc0370d3e069a01bc1a7006e0d540028001096212ac25a8dc3085211046fa842715ea0e9c2e184711b0a11445864429806e370c0d38355000a00048ee93c11aea10a457a83a7007e45c409a8d848b8700fc00091708b370fb439c41a7a05a1a6c01b8de682e30b0c56c40378a8e00dc0b881a70d2237b20d3c697006f170c0d38547000a00040b8863b005a00dc2cd8db9005e37bc70092c50c5e449c6a692b90e9603846d686f7254918ee1aa86a909621a9c25a8dc90ada419c6ac8d9c806f151c2e18001006e166e2b6863a806f16cc2cd84b50956151c0b88441034e00046dc8def1c02109c31d856b0c4e183c01b463b8c6e1662313c589162117a66fd8de90d1e00ba2e1c63b0d4e53b201bc0050002371c6f58df91bfe00b429b86710e9e408c88380370b4737f48ee8d788b3b35dc8ee8dfa8b3700047e0458384622aea0d3c0011d42151c0008637034e34d42cc856d1a5a1a3c69b41a78a8e05c600086a923ba3602002c375000a05c40d3906900b90da62b5859a86c3084c00084b709560854a6183e88427000425b84ab07c64b141f041d186d2372a0d3c1a706ea00042cf81d10e3a084c1b091cf034e0dd400085470b3a15ac2b6857102e2001425882e705d612d4161846f06d22e946ec43699a520dfc6ed4361834e00041ba859f03a24b1425b84ab0c6e0f820e8c001096e12ac0e891cd07c618bc1f441d185da12dc17084ab0b9e0f9c31d8224834f069c0b880051a5e37441bf8626834f00140b881a71a4e0df469641a7800a0e041b0417186ea000404640519b7a376c1bb8dca800b0dd4028800500025172028c17100a601446e184b1065a05dc25586ab096e154c85681d082e301441c48dc10d2a12c4196817709561aac25b8553215a37ba045c5a30c1a170a002c0531a5e160c694817100a2349488181770aa6361c69083750aae022c3ce8607000a06a20b8c17700a234942a98d871a4205c488185751a6612c419684ab0d5612dc8568d370aae00041ba8d292592022c69887a10b461dcc3218d3523ba347409d8d2c8117) (ReplayFast.packedGroup 6 0xf8c1cf86a711ea239c47884c10b66217417986b30f863f348a5887904f60bb457f825c873f0cb400c832b073e1af61d285950e691a6625585230a2a17549448b048d170e8435383d5080a1fb4429840b065e0cac29185150fda175425583e9014a0eec35383d51a3a101419892ab00f2217c0b28145108e110c3c784bd09fa1df43c18fd31f9a1c0c3a080e901c6098c34c868b12f6183c35e485f95fe0bb417380230022097415e826090a721744788d1b11e91fb657f82ed05ce008c3f6827b04b91fb668e83a10d4e18c431e8ba5178e348c1cf88f70fda214c43d8931243a222a429c86b10be214c481c3af0ec30c142f680c90ec121ee2e08903243a21ea3f6c7ed0ffa17043ef4d2390ba23d44738879243a1faa68ec6371a39109e0008d951b22109c6cd4d1d8d4e0f543694d1b89b6532c476497b8002008c196832b1b6e374c6fc8d971b8a37c4308856112f53436471885d0b8223c25e3c02305da0b9c12e8df91aca36dc1f8823510f92e961968dd30c7a0cb40008d931ab6008c6ea82ed05ce09746d781fb046a214a4bdc37912f52bfe00c801f15fd2c463dd86b28a0b004400f80bf00020cac1b78dbd0a0a3502586c00106de07ec6d848f7921623dc2e08860960b148c28a85db0ce2377a463c2ed118d2be66f083f11abd2b6656c87e1018e202256cc0cb01921f6a011c023144b0f54202402395f2136c5128ad90046177c312884d09fa1df47e686b90cce3eaa35ed25d29561af2580c109029d2be6011832b144a0cb457c862507452bfe0b280d295f32894011877311ea05d401186250b852bde26c890e95eb136c35c4ad980460cbc1958a250c4251c2512c629004525ee29880392029254e29185150ba9248e26c84f8922b1a5430a46718ce224a443485bd12011e3e3c788248fe720d43f987fc91ff174c11248d389ea1b72465d4b909fd231e000822091830b3492c4489891213fa011c5230a3a008c2ff48bd89b6137441c487f80020bb417082730441008e01183d50d4e102c36288428fe72464994888a8f1f21fc3f985871229008e1ea85230a3a1454196832b0c06477c45e83a5074616640e681d50dba0f54202831707420cb40118019003e05940698d0d0d820484249878e917b0f5420291df0d4e0e842ef88e709b252d43be90290d8a22f40b288430fd6206447188b7818e485a3c7cfa31f063cc43c78f048ff309cc31d46998d321fe244fc1371d912226063890a8b870cb419585c324ea0de41c08e2c8b870cb41958f670b863e12433c4f90eb21e0a3f4c4830222516a3b9c6cd107e1fa436688c709b213d4249816d0ee612ec0a684d309a213e446088dd11961dfc32b8fd7265642ac42d85b327ae224a426c4c1097e2402423c4d909ba2082422c0c9242d1fa636687e89087134c7f947ff8efa52d23fbd04329691e7618193988f37056499d8795818a21f23b9c6a727591bbe197832b0b9e1bba3a6c2f524611d2e97191208e8703040aa47418fb61fc484f87e08ddf134c05e83e88a071bbc0a685028ddf134426988c107aa234c46384d911ba232c1ea88d30a2a149c195865d0912195c9258f7d0efe0efc908450389a2237446583d511a61454293865d0912195c73a43d58dde140c1ea472b83a6067238ecf3507e23a421eac6f1099a0f5237bc273202d1bd6481924310d51bc60b586d48ab300046cb8df11bf235242ac8db68ddf0e840b588bc8dbf13ac2374699905e0314444468b9072031444646718ce223fc2e088668ce316e42dd885e87370e6c7a3466f89d611c231dc30b216114160ff85048c4f158c7b2448f862634321d0c48f074116d60fc8e728a0b0efc42f43a186560cb42828623074218dc2da449189221f322dac32b065a14142da86239ef60dfc1c483851ed514161d085050c6e188c313462f89de12e2311c32d0656188c306c37706fa38c21d0c3a10c19189e196832b29111416195832d06ea147428a85052916165c72245058a2a14741ba832d0a0a0ddc1c185971c6d14161ba832b1c5e0e84282840c8c4738ac1c18e368a0b188c1d0832b065a0174282462386560cb402e860d0a0b0cbc19885048c1b38e4196832b1ede0dec7c14509a43252a2282c5090a0a12e2300d11f1fa214f22dac3750a3a14542cb43a187420cb419585b48b870e1c49145b59c5a168e1bb8e3287430e141d0459d851a0bec91a448f86ea05d216cc48f09fd05d600c8011010d05ce0b9817505b1161e18194cc8ab709d473b4551818e28ba281c32d003200441958403074a0e8c21dc595010910163fb81bd113d0f5635384ed1fe50e86196832b06fe3d9a1cfc3ff26b90e6e7af84591de10da62d285a904b9069611881a486c314cc2c3421585e616ec26086b2834f152487341978886489c22241718a7205c20c1c3d50a920d2c21d84370c6252ec281840482e307ec0c140038f7200060008ddb0006440c34b869f1bca15b46ee4001834e065c000817123ba085219cc1bd12ad08566d48d7a834f0004001839d0119065e2858001000647340d3800102e24774001819720d1069e17682e107ae0f5411286a70c7a1b4a0cbc39d1b5234b20b8c00302e20e6c1ce8dab015105c6000800305c2154c8e682ed258e1eac11286a7015b18f4a7640a99bce04f469740578d3e37a2029c4f50da500de1cf808c805b)) (q (ReplayFast.packedGroup 6 0x14202dca7b05e6283a028c6a70b06014431286f080a3160c28587cd00b60bac17382c30a3a045c08e87a70ada019417682e100021f3c10f86ab096e12ac353825920ca1d0428b87df07ce4644028881511e621dc18888e48e83004417684b701460b84000821f0d561aa417580250a5601042a0947b00a236c40fc8b3c8b0700443e6805b05d60b9c161851d023a1e9c2b686670f9e1aac17684b70d5212ac35386d30c4a18b431b825907ce464402887410a5616442c147418d4e23ac47988ef10ee13043a0405b80ca12c425a805b238e11bc093800d010d1f363e682ed05c200043e7821f007a1f6c04347df8c5a17523edc017002a00f435584b70d5212ac35384b5011a1f6c0848011163611042a291910a56162c2ea86d30a160f9a3edc0010d520b8417582a928f6041432e47cf8076021c03281450f9b1f3409681351ae51f366b5813b1b0502a63e680a91aea04ec6f340a9815200043e78f3f03b11f3e04680a88f9b1a9c0568ddc8f37021c01e814e8f2b019489f4773846e01643df46ed9a520e246ed46db965625740638a068b372c346ef41f9800207e42cd8d9683f307ec0fc8d488393184c29b803903f607222cdc1fd1a71160e4fa8afb15760c44579442785da0b9c12c800105c208846de8de1084e376c1c28d28884f2ab421381fb0b06369a213c4b5095611040008d8d084e08c45e4452780820b2228ec6a90d4e15b4340451580d244fa137c0dd04dd143602090a68a07105422044f780220894110809720b112ee1868cb689130ba416f82a684df07e413744058022153495643e1801a43da1cfc01128be2c1a196cf9d1cda0efc7b74311a2963f3c84f416f82de14fc01c850c80470a345ba401f89c21a9420984bd09ee1df47e6876b0d761ae422d82d50b35006632b84c50f9d004651284930022007c17e88a7051a008c1548001073e00642818ff28047004401188dc803313d428e852700320c44278868102be0b12011c653003e0044453828d05fa008c27a85150a4e130432e810500320a9c19681870efe3d6c42d43d589ea1b5a1d0c4f50db50e7e27a801102d90cb61f084fa803310143b980188047004441f401f8022224a00cc6dd00230594196801107aa10140118019003e1f6c3f880d307921f8456c830328821ff2198c48324fd0cb6196816507aa101426084bb0022008c00c801f01a60f2419886a71fe613bc24984ff0efa3f4c3f9433182ca0f542028493091213fa196c165073e00441ea84050046006400f80d3108e13f41e4877d1fa63f341d08795065a20bc404882104d2179c1908e9c865b13f43be8fd3065a0cc43cd86ed0606042c438920b110613bc965479595b21e54410474189260cea377c309216919c626d92328a470c14a674505861609cc808439f873e0f54202877302ca22f427e84898efa3f4c7e683a18022008c00c801f01a60f243a083a1121e223484f883887430e84410935b10f90e862a8914b10110e7e00883d5080a1bbc426432f89b613f2195c215011352dc3e6401187aa101400887730656521404483a102ca12243bf8fd7073e0ffc40e83e1290a124c282832f0a4622243fe432f865e1f7a291c2f32486480447c439f90ba23c4a1588e880230c840b2832b07aa1014a4284890efa1dfc7e98fd700221f7c434880710c64804166933b10c100461ea840506565214244839f00221b4a244c4fd0912137441240118efe3f5c3be8fd30a4614542ea8011003e20643fe892904d61fac33880bf1cca24023f5c84309de1faa40cc21505e6480448947ed8cae52a23f5c8351216415c48c432b89a21454293832b06621104221878f820a197a37ac4c129511af619081e0865f031c4304175818a4a8a044c089065e0cac0ba85d789a60f8a0bac1750bae0cb400c832b0d7a0e8a34cc3072501175e19780890656254ca3845c385e62fca0bac08902ea175c05285c310ba23b43f58165103209ac34c83d5296a101234cc7830d321c0c9e888788d33008c3c187031152039442080c10d1706ac7ee45c38d1605d428e85150b2e170a345c08902ea175c00c913e8baf0cac4a983e487c3136c57b417581120cbc195947107c205d431685c287c30f54202877301120cbc195885d11ea23c426d84c105e651c42d990348507130427e408985060cb400c801106560f8434c8f871ee61a2c04485d68d170cac1f086991ee60cb47c3868b05061bd40e685d68deb0f8434c832b1ee61bd41b7853f00463eb41968f870d163ccc030878f03aa3d3c118910d0e421c647cc8e7121fa3ac412d92ba8f1f0cac1f086991ee60cb47c382830bad1bd61f08699065a3e1c1958f730d160a0c8f485d79c7a0dec2eb46998d16148c28a92a68d17148c28a85db07c20a0c196832b1f0e3dcc7d283790baf238c42e8011003e02fc87187ea87c30a0c1d08d0c85070cac19683a305060f54202832b065a0e9429185150bae0dd428e8011003e16640ea80bf09260f8221dc1ff03f23d3a1f0c02306563dbc7ce8f4b1f3e0f847364283865a0cac14183a487c314dc3a44283802200641f0828301090f86008801908760f82282d27709f60c1c3bf89311fae1bd21f0c0230a4614542ed863e873f0f5420285230a2a0e7c2ed83e1092637a21f0c68b0a0a0e7e01183d5080a1a2c34c83a105ce12ac195832f07c2) (ReplayFast.packedGroup 6 0x4b8c0b583388ab3101405e8623080a087415685490c1a0c2c08081e72622174c2d285588c1b101418581e705ea32840808fff26224c042138559816e14aa202c10103ce0bd473b821f080a15640c9854d06163b1428285a50ad61a7a2acc10106160bd40f3821f1f960a7473b86230ab1168e0de89be8ab33b04318885a880b0bd40f3821f03260c2c0808e770a9a3fdc7f48ca11ffe188c98893430c1a214c40c85a50c42101437686f10d3e15ac42d884d075215643e285a313e9216e28593710815214e1e4806d0a091f1618581e70c1a4d0c73b82f5043e15347fb9069075218b495c87c50a09213618581e70c1a4d0c17a821f0326040473b854d1fee3fa47ff93110b921a7c0dd863b0a0a1bc4376856b07522132311c1e702020bd4185814527220bba306c06f00ea095a2d1c62328c6168c3068e2a909b0c2c2ac89f5108f1254a3145598e162b82080c2f505d6000415382ed0202051410f410182d60bd41758001054e051417a82eb00020a9c08082f505d6000415380fb05ea0bac00082a90d52156499b865c8e93097449286f08ab30c2c17a82eb00020aa417684b70a2e51ec32d854903f205943a49343004a021405181d904aa15623a4c00105da1a9c0f08ab715622ad44f684db24962c7c3be4559804e0dd41758001054e0aa435481050cba14b42a7947b0a9215640fc8749092606f44b647499b6635146e087491bd5210e264833d205e12cc22148418d46131437043a1874231523fbc543204d0e860b28a5902d631fc4d383a1190e31ac3fb85508743059452c816b18fe269c1d08b53106a2ebc26e8321063a1a9c642849309820bcc27d877d0efe3f4c7eb9243295248046318653180a31cc5e68825020a4cdc86a82e90a561b149048c6b082a031c9058c788743059452c816b18fe13744d38321063a0e846438c850926130427d877d0efe3f4c8148fd726fa2ebc602884118e64804166928118d521060f392e10d4e4c4498d933718c614ac2ef88b718d50e860b583a118fd20fe2a890431f8d20e638380e6906b1374417c7f726f9209600d80150f99208633c8673039d207626e937c8743124c63583a102ca269c34c8a5887431adc1d0470f9fde1c3c976481983ce095c7fe8405043d20569f78e8a9013483c84f470f8ed21c3a015c02b00aa4b0c0d4420f841e086c17740ab8ada19340e740938126036c055915c900f01bc1b647fd8b4a15d40e747f3a8820b34a5647f1897a13ea3f5c34101720f8a3f0c4eb22ed06962af81a48fbf1a1c8d186808fb7169c04d83b8802300447ef47cf802251623e6c01128e51ee600893528f5700449de479980224dda3cbc011288d1dce008939e82270044089474180222c1a395c0112629085e00882168de3004494f46ed80224f4a34fc01126e9198e00891ae8c6b00449c0455d80224cca29dc011247914ae00892148a4f004495644ab802248ea213c01125e50e1e00892908703004494d436180224102164c011218108a600890b6839f00442954025802200920e4d05b0a320ee20c2c3b92105060e034917480bb070c3dc4057807e1caa028c4c109b64bac27d82cd28e900d626084db162100b6020834c804f009c028802d0d5212c435384b520ce539a016d04d004f01442c0800105da0b84175802703ba00b43768057006a061468f8d2d1a6a0e0c692854f1fce060c3d582a71a623464113805c830b000417684b705c212c425582eb096a0e241c38d951bda37042a78fe703061eac1538de9044e4bc402ec1ff154d015e69083891b4500d600082eb05c2194c154858103ba0b9c01a8d2d06fa017469387a705822b1a01ac00105d60b8432982a907120e046ca8dcf005614f402e87170f4e181c8108d82805b00b402880010d4e0b8417594e71b56015c01a81d080af3f9c15390e4806b000434f8db31b2a368c6e0855d0392015c3188dda805b0144016863d0d3e376a013c001039e0b2431e836f039e0b2401a80510452018c8a794e10aba182c29983610f321c6421380270309109e00082eb05c20a9c17390a705822ff201ac051039e0b24114862b0c66182ca708001006a36646cb8d530a5e1dca01ac55d06c21e643cb87190c0e109c01a90211a9e45b46a844278aba0d843cb860700b206a2114c63d0a76010485382e705d608a2164c00100a216040ec808c839f014401682e705d6073c114c2c129ce12c435384b5087e08a20e7c0010b02076417082eb22a60a9c29382c91596073c3d384268593454c25a84ab0a4e110c00082eb05c20a9c17686a90cc6152411082c9007607e455345e98d5212ac25a865f0bba153c22145838bba4394221442785d6000417082a900b902a60548427167e16e45a144278b8216ec61140a9984a2d142de8c4280bb0b9c17582c3158d014605480510c7200b2028c0a900a2017203fc01128ca4c5a02ec6a700fe01742c881d18daa05ac369405d8d52074458d807f0a8a15042cf86250c6e36c402e904d084d017600082ed05c2088435484b10d4e12d402e858320ce36c400085e90c6a347c09e8d948c6b07ec59e4583884e36c203fc01100021aac354807e83a3004400086ab0d520b84175947b00ff160c31a852b0ae201fc0eb859e80ff18dc0e8858b00fd160e28f949e8a3b15043ef41f9800207e46c78d3d03fe36da028c0a92326))) (q (q (ReplayFast.packedGroup 6 0x139c274890c90f7131443d442d8cae1314216487b86460ca419386a30cae47f439e487786520c94088845c90e713c490d443585ea42e2219c433093210d2435c86b01920314542486b97b2031c5184863828a4dac084486184fe062c2c881e086730ce41198ab915ca0fac57848578a3e058a424c1bd136d02660b382fd02ca212404c828d10a34cdc08282fd19060834153484f837a2792424d1a30dad026699b8105051a0bf453b82a700024c8c04c883d0226465a41ec28d14ee48ac012483b83ce0b74149822110ca011401243cb9fa63f3443b4331818e0cc40aa40f1879603c483a476187d6126c3b0482184fe061c9fd4811898e0cba21dd481087520061388ee68ffb095404b93ae8fcb0c3c13b92668fc70c2413b92fb24d206ac17486671aae09621f5c3050bda3b7a14dc27105360faa3eec4bf065d168e2d18c1c8f9f07b405147b98276383a3c8c2e320011dce0e994568e8315242d380d0801f003c3fe472b801e208231dc00f0c7513de00784f6873f003c1cf4011801e0042378c00f0f9d166e00793448abb003c3b9453b801e446a089c00f022514a600787408a4b003c3954217801e085a28fc00f0de112ae007855c884f003c29d4387801e4e1a1c0c00f09550d860078426839f003c1c3417d801e0e020bdc00f06c105de007879081a3003c0e74025801e0092010c3af10c1003e007817702f6034401082ff043e523443d817c8a2f13ac81b417d801e149428b82ff017a218a0bcc3051fc5034641e8165100220f4427800f0b360bdc0bd888910a20344052816b017a21243ee885702f20cbc435877d10760c2c58f40d1801e05ec0bb8f0f0b3500762dd84c11fb1003e068800f04f222d200bc4dd2995003e19086d50d4e034418b817b003a005c00787970642223a068c321116e1b54190887310220c840be88b70f720c843f285250a3e145c29480d111aa149428f86031186142c87047b9902244bc17f87e282fb0c640be851f0a2e1a9c29487b9111d22de408828104fe20f242bc4c111f5204619088b710ae1f9440888d910e620747e9877d0f8a230a42bc2850fca215c43988cf1186487436588de916f22dc0b28872916f22dc0b287e4916f0c8442b88b702961f8c46f921d118522de19082850c7a18cc42b801702ee007406a88c30192393c75881ff06dd22d6190883c91630bec8d148ad83164d8a454c1df007e076215cc2b905660bba453c57704aa44a2451c29324bd228603a888a913742a41af44a3898e0ebc25148998b8223f2432c2751ff910ee21d8e608fd70c4c43245d5899e1752107c001041d14be26987ea80bb000402e408b8a5e022a44ac2e318ed08fe133823e91270304a4e488d800246f2445c0011d8902ae0be80aa910700f48b84623862e188a412c00d10491f6e18490768a07132428146358a86439a172c2e50c690f4e1e987da80af151c02b487d85c2231a438c5c9265d1b0e3618682842f02dc10b486f85fa2a0a430c4df276918d617686348ca30a5432842338982218458c823314062564584886d818e50c49064861898208cc5018959092e126c5778861164213bc1868b09018e124c27f877d20522b7c1fb867d267d21862608233140625641838b09109b124c940423389820594577422d83ce34520bcc87110fa220c17b8263291a05ec0bb821f017a2184436886f109a22240bc816b02ca4a54116888b113508b611682331aa9222e28b85250ba622540bc888b114121be29285170ba622240bc816b02ca4a5443788b5115a22c4182888b897e222a430c26302f605dc17b821f028a2182444c17b02fa1a9c18682ee910721c40bd817704c6222443885250a2e220c05e85d304c620f443dc00f002e21ec043859521e1222e76f8231046a18c4748488390e205ec0bb8263110522267e4888e91073fd4447487d90e2149428b817902f6005c0bb801d04c60bfca46821f017a174c310825b04b20c54069487b82f205dc31681da90f30c5c177487184c6166c4384877945e08d492e487184c6008441e486b903a031470c486182fa05dc17d82a690bf13043f4428389ba0a0a42ac4c109f520c611b82351e49202e17e94be8fc71a9c18c8ffe8f8b124c2608922804343c42cd817902f600840be87c51172165445187e30cce202c7738fa901823c6c0ad867d1022456446f480b8b36217c3f247e38fca218442f47c5a8ca003c00b91548b370c742cd45d587fe4cf22cdc7c50baa166c43584b10d4e12d40b2889b09822284405849309b62dac27d8899260e1df22eac7c510d6166c3f186a7125a24740b2883109260c1c94089068b37215428b87c50a4a1b442ea850b0b35215642a886b8f8a0b840be8177054e04147884869873a111a431c5d3291921860bc817d2189217e46a887304d2149428f8017003a035430188c30192506242ec203028a428242dcee31dba3c5a429c2db0581213618487c585f23ffa31dc30f03ce097417f82ef05260a5440c80b1016e0092311c5f90d9118360d590768ab32fbca4e8e0901c2393a202d4d712ca25bc2dc89708203101405e81e702023fa4202830b1f9615647e4804505ea3ffc0ca8ca1262214ac213930d0c1a13d4311840b01621f349a1869f00e21f1c31d469f8d3e386c09b8ec68d3f04b40988e108a4f097429382568c1b0c2c0808fcb0ab2) (ReplayFast.packedGroup 6 0x4bac3bf8691079507de120882682eb31ec6838b1880471f640fb8823060e05d40118c7b0982124c4194023861220dc179823905061df40118b9884730c1c0a086a526b603140f291590cce08e20bac175165d20de1838b8317d607949ad80c527d630ea419d2bf24ed20b6249928119e9208e26d8a97142a290c24984c105e613ec406877f14aa2a2c7eb828d21aa194c37a43cb9fae1bd20bacb83092605d450a41f781b61a944118141060e0f2c4408beb165e0a0c24984c105e61df4a2d922525d600d4086855f0cd216dc0fb85bf0eea0a2c39d43cb84ca0f2c5c188278efa0a0a411ca1504ca28b240fc6ef29461f6a0bcc5ed02f1206e1c0883a902f139c2f380cb271e427a409c2f7234612ac0ca937e901f079c8e98ee70bbe030490b412781e6049a3ecc7d913692036900901d24951f663ec81651285049e038812690070d8412e47d99006276c4da86cf0fb1200e4ef880d1302200c3ec86a713463fa44c9480d9392201618180cb2881200e4da816b13b6137440189dd12d6532c4ef48038d9a1f664f087d913020c444e44289851a0a223fdc1e7061e3fa43858ca110fa06e41c047d98fb2264a3f8c0fd04051f663ec89db02d626d23ecc9e102a213d40b687e709261f644d184bd1a0e0a3464189d28fb30c1ca2d92eb0fb2268a3f3c27302011f66333810b0ddd1dc618480228edb15e43b646e18e561b823b7c67d0ddd1db681b837300de45fa3afc3130cea1b2239ec41b26f511de20a84f308e510be33e8622885b026c01240db81b6203a1e1d05307f50e2e2298f6c82c713c40e78162865307ac0f491f4864f02cc05c8024864b12a41f140db8926036a16bc36510e505e60f2817881b710bc16b880f07861d7c26084db0d4a0ca419388030e7a46cc26082d109f61dfc7eb86b10ca61e0c3aa87670efa40a406d8165064610b4411432389a23f6a06dc323064a1f640b281450716205c6df8d4311b2207c06d84768e7b1db426084db0e7a13ea3b6c8c90d4a13043af84db06460ca41928327236613ec168877f0f0600d47eb87550d62194c3b688bf023222ec1c587e68edb16cc26094d90b82235c42c82ff0fce1fc4052886510ea2354462475f8d4a1adc3b688270ebe221a3b6c4c11005116e68382328787236c16b816510660c1c3b687fa85af10bc3af83c3123e10bc1e1845b05ad1b860e7938a88b724243b8845b10cd0b5e21783c311b6059441987fb10060b5c3b6445b818e1b8423b43c38ebe0f0c48b88cd08b622da1e1c80f0786116c41b816511c10f0e407845b101e215440983c30d9a20b21e1c80d0786208c3b7842c878713041918327266e0294a5a877f0eae3f5c1e1821510364c6c402485590aa059435184c109de1a9c19483271122232420a8105266e231405284d91f8e46cc3f8877f05a222fc7eb93ab2411215621687690f924804168887b09b205944624829863219f49f6480f8ebe2272401c329064e050426e91b28feb107408a80fb230d1dbe88084fe88b7137422d46e18eba13fa23bc325064e13641fa445b82820c9c19486a309821b843bf8854885f10bc22d84770fea200c3b788c8900710bc22d84770fea1d7c0b647f58222042c0b28823101e1fd499b880c8feb135c05287f1103602cc05c830906520c9427f877d10061daca178667058a0b1c14981b100491fc61918327097e1fc23b8c4c10ff511de23b845a8edf229404c889088ef0c9419484d708ba1dbc3c094b488b71d7c23b845a88ff17e48e944778ebe138c43b87710e2a1fd490580c7120910be3af847f085e116e414875f02ca2342217c45b0646233c6df845b119e12f42708423089a0c9446e8dcd08ee10bc69548dd88b6233c25e84e1064a2364217c4fb06460ca4192877d0efe1dac3b3845d025610ba46ccdcd072634aa23bc069293211da467c4bd09c21a94194832723651f660b287d890cf20cc0b288da8fe3219c1e1445b88fe116c3af88cf0fe220a246ac325064e032427c875d07e9233e0b288ce913b22743af81bd0fe9233e46787f189ae1cf43f848cf8ebe234239ec77f0ece10b222dc75f06520c94193891f125e20cc26b87f10efa40a43b5845d08b6042c333917f267203042ef83fb121111fe3af8329064e0504271811110ee11fc3b8876f0e2a055c16b873d097a247a45bc165104d10b6191832908591d7e0b5875f11761f9c03e8495116d231e08f82c691874e342cb48b78a1622da45ec4eb220922de1918325116d22e601384b8916f38e47c1918b1edd22d61b5836d0a1e00241a7488f869e140a444d09523b652fa3b6c8331212031c3b648438e7e1ed2420c6530d6616cc9b9475f8ebe05ac0b388128edb0c9419384e720aa056223fc4e302820ca4193847f10821db23afc75f12121d7c46d86d1124e210c49780d90ff5210e3af86cf11b51d7e3af888902d61d7c42188e102820ca4193888f10822324082889090871d7c351814106520c9c470830710861b84447c70d118a15443f34843899a131c26288bf1192210c9d487c327122332421c8c9108622fc1fe833d040602f422384b310b2194c9cd82f32729210e4648843117d1db63b688768ebf1d7c27386cf11891d7e36787e70d9e13b40a08329064a0c9c45a88c507ea4b743af810b0222210445288cd111e232245ac0c71189223e33e91049113)) (q (ReplayFast.packedGroup 6 0x130427e901d248505a613f9334825704ac661812b02d22a5c1e58d1302ea208a1e5c6cf0045089e354907882df0c5c35381e7264e09c49b880bd05fe05bc1138513194201240ce416f85fe02f49b882ef29a6089a06dc0db02dd001e06d80068783036c3ba42458192179c12242cf80fa039a14dc5b9078d05a60b48022848b16e4134904f0c320b3c1668fe081770c542e782fb03ce09d4980855b194221f405d836126221d22095c02302d604aa11cca2f1c2a038a095c2390046299c095829b048a32ac1e087d914ce1b2c662830719564cec38987d70e1a3f5c1168b6105e6100492e85df2402314465a833d15d20c3c13c859524e606ac12c934107560e8c83d81ed06ce020c01243c18fb21b2c662830726761c44381870d1fae031c1168b6105e613a4648807d25de038c0fe80a50d6613141e043b181f20ccc219429b825608e4011824514ce1b2c6628c9f0fb232ac9958b6105fe09d460987fb18a1091609582390046299c5de8cab06221b2c662412b804608e40958cc10fb2299c1d88cab01b2331435383170a1609142d985bb16c20bfc0f380bd26e24c9c11382ef05360f92122c7d9004608e453383b1025632ac66080d9198a0c5c28583cb09da1a9c06384e7084a0cf424e8b6104d61ebc2ef908b048a190c2c0861d0f5a1ed47e986eb02aa04cc4254643874615e49a042458fb233045b0826b1956299c0638ead1e9641ec78d824518a219ec609449d867a0bfc0f380bd26360bbc85090f5095217443244425996a123432b8f9d1f4217742a4910b21f63f2a1e5ccc101b233142768c910b0a12547cd8f9d0a82230a1d8c023047204ac66087d914ce327c26385b919564cac5b083b124b21ab4166865718264cec65a93370e1a02949e543b1818e139c3e19029242e31442ef91d315d104ae66087d9177a09a45338303018a13340958c9f1956427c27393cd0bce1c4497780a50dd21ec403e83f70c3232441d685b307fa0f9a095ca670fb22ef413484c70b720ec4052812b078332d499b8c128763031407286ff0e023f4c3ab91ff26f904ae18180c5091a195c35687c30f921f2c7e987690e064df40a980e7093a04ac218423982ce008e11c8023197d0e1e2e780bd17ad08b613a822c85a3079c13a83150d4e13cc31185f9278e0bbc808864d05761a1a011c6430472008c3ec8cab07620f2c5b087c50efa1dfc7e687571fae1d3c66087df198a304c26c84c10d460e1c64f85b929b20ebc94386ad07820b440528739266e109465a4387862a1a9c98881e705fe328445882ef09e602f49b884d326362f34a69940b0a3e089c1da83b322fe17443cc8071070d1f7e0f384d924460b34a5694d90b66327c993827115d11d3e1e58b6118261bee13a81e705fe0c549808ca125c20d8412e874901f64c4414784b528a90f2e60984c105e61f143bf8fd70d62194c9958c9f15d22f34412851f122220f462843b18fb232ac26c8bbd01921f143be878320521c0c3ef8b61105a4e14073802900f201f46488ae9106633042f383cb242e0fdc1fc90bb07621d3c37d80ae9067165413f930b182520b63ec8bbd15d2098c65587df16c21d8466287c50efe3f5c2608c13030e314419788b0904f02f49e747df8f8a1e0c381877f1fae2ef406484d909820bcca65944d24c252a43598cc1270a039c64f85b3014a01f46488bd70cae32d23c6c0a5266d190e11c8cc2803b0bcc00e453599421f7a1e5c7c501921df4397823c84730594011c02302d9085e42086b083ef036c1798307098213f476f877d0efe3f4c7e68fd70aa24bf4a5486b30c86157c29a85b70f19008e3ec83cb004608e40fb882d042e209c190883309ba2c5ca65883709ba532c3538ab31fd22b32419c4dd09820c2c41994cb09fa1df47e98811106f2d3c0808c00906713042498c790356123c060820b021651b461c482789ba3444a658b8504e6040461e421795320c8454a87d913fa085c1358827142920b654b8d1306422c6426e830b296a1df47e98c7b102306ac24780c11a0107de11c80230fb207dc408882d064220cc141877d1fa62074560483389ba130417c82830efa1dfc7e98fd7103a2fa45cc94cb165e061c5d5832f234520b62c38bec90232a5454c8321145a09a44fe8217861a1a9c26082f9296a1dfc3c18fd70f62085450a8a43030e0cbc7fb82ef04420a3c2d98bdf042d0cbe9bf84890ca605148fb86ac8473008c11c8811065e1b3426e84c104f60a0c63e877f1fae30f4080828d170a0bcca54880d0ca6435468148118d9a344a11cc02304720cbc40886cd17d9204626087d90fbb031418183eb892649da197c6cd153108e63ec81f7952e2fac181882c80471f641e580230fb20fac0fb827303ce0c2c11c87dd163e1df419747dd84e6209a0fbc1f709821f74197877d1fa64d6c2a88bd4865f130419747dd945a148c54a43eb80460a041f581e7061608b43ee8833163e1df440887c519a920ce14088278202290a3eec281045a0c2c0f38a9719c22c7c3be87dc87d71f6441183eb106620dc7e98826906f4d6c5d5483385061df47e98fcd26b6295c97e810b0cce1bbc5cc43eb9046130451683eb1501208e54b8beb062233d2011c7d900460f2e0de8c3684732a5c68780d919e907de54b8beb27ea343a011c3210046208c1838175098207dc5a784930506) (q (ReplayFast.packedGroup 6 0x4dc2559c27d0012062455949fd815a250e05b827d0a6302f410ec4931c1502b60a680b709ea14c418e827d05ee02b4203808101062afc2058631043a088c17482c9038a045c16040ad863a09f417b840b0d9a18c431b886110fa20f40ef81b30362241c55f80ad10430ba40f582c50ca319dc068456588361942298c0b704fa053429886370aca250c318887d0d9a13d418e82f7080e020404189fd08ea0594249882093fb27f4479d3d7028a23ca4feccdd0bba0454249882128fe27f208ac4f10229250e1cb80692062250a2b2c0b70a62053431b827d09ea1af40ef91d520621592560c1c108e114c627a840b0299045608a82c90a612ace35e81d70b1a4122558c2c7058a0a4c0d880b493c313bc18e827d05ee1af40ef930b03161f0447681b513c1299e8188a6695332afc2ac482199ba199c41089fc90cb1b4c277867d08f21bbc4324a838d3618720a6cab1029a2a0c0a2849315652a0e05b827d152a00ec0a28065010e165417b870124721774760421da74e089411391d5120105360a680bd156108461b281b100ed05365418375089a2a640408ab1157e08742498f83029a254c3918f30829b124c75680b704fa3d2c5418a9901022ac455f831d1bb60bdc0b28701029a411c43593bb05de210410884ef1f3a18143dfc60f1f3d14c69f1864f08dd08765418a9901022ac455f8375016e09f41b18393073240c4a148493043a3ab47a58f311ede3e6c7ce8059045e14c430987be957f1c040a288a3822e228a55dc471156b13bc3694a83816e09f454c8a83155a44fc249811f028a2ace782812d1dad2a0e54c8a83016e09f4559806500ce11d424991111d5a3e7c7c18f2707e22e9a559ca99227e2ac605b827d155b124c3cc4a99816e09f454ac4931ca12a0e05b827d209a299c53fc06920c2250a533c8e70ade077a328c6770ca1239e0ef88e703ad29560ef81d70a8e3ec2521c2c909ed28962c18444942b11d420d90c693fb2e443ee833b149527d627787c1206250724f0c90908f126060628980921f2784062890e93c32a240648a34801b006c006925302c5277e71c8e6d01c23d2a4eec2ef0c9e4ecc239442b88563d724edd1c708dd275e036806303bd274e0c481d8939309cc0f382f7243e1bda3dcd439027a1ee24dbc50f235526d671481351c2d268e9df846e9327264c86743698616079c17b86f7123a0da42e9499393263e943088fac9327183c3098fa69303031c5ed497ba3e2088a4b5c18726fe3fda4a9d031219a11d24a1d2bd03b124c603190ea925f032453f492da94e13e43be9029287e27e44fb8ce7140904e609c8ecd01be39f2494c1eb004a0edc489492791021562492c1371cfd247e19080b6923b08942a6821e9233089c2e44917a1f21722327c4b50c9e0bba489c0250e02028a487c0c717b9243626084bf17a1242e5d9883f174d242620d864f27760342483c11705920ae20b4c59102d124161c483831c592406318927d070123f68a589bc91d323f44748a6291fb031c0648a2291f70e8c02083a89117096c445863e91f3129c98e48f7823e045c05a48f583d60342479c2fb264123b636088ec91e310542378073220923be2e4934e91db21c439543f589b20ebc1fa48eb8cfa0b1a217c4ef085d23a60628bb888573b3c2158f4291cf151c2cb48e5808243ca42ac41b0b9102d642a80b50049238e26e84d9127d23864bc909f136121e61d483a50a8a0d4a3fec1eb0449046e35381e710f102de27a816d02361ff498d80b68ffb1ff41ea48dfa66e2fea46ec59504fe1b0431f48dba7761caa46cc62b2671235e112822300920b222c3cabf13f6161c58948d5a8923c12468c5ab24f5046e249811a919f047c08b8024823713d408d816c919341cc462411b87aa046c3fec4ef05fe13d45fd8f630cfa3a6c561811d058e1b7417487fd119218ac11248cd9832195c608411b823633741ea84f509fe1dfc7eb88290dba232462b8ad7030e09fc1978fc89193171c2e6872b0c424ce208dc7f507aa0c6435382ff09ea02f49b88bcd023645fc36e85cf11924f5c17782c900da19ec56b42d785fe0bbc9dd81e70c1102de26887f5020a4cdc05b82d70e0123261749312918b0a3416545c98ba21724068485590aa009245fc4c1097a275a45dc22d01ad22de33f8677217d22961da817a913b079c138821e912310341f1c3e325ca0f9a443d3a1286e106c23c4881828a1a7a43dc67f0afd21de93c85b090eb20e427f48738cae10c2433c001280d02b60568631044902de05880b685af105416b944490cb129c20e8b00874f41d401e83a690af0c5442b485989fe1c1c07441cf839212e208dc11b02b6073c42ac2c922d102de05b81ce9077079c138883a9083006c20e91f4907b02dc0c4822290770bfc9db48378ec229fa380c0b10e0120ce1dc85210a321a0a416c1e704ea087a411c0a528091fc610f82230a8247ba3efc06f00491ebe1b0825a8f5b005400481088f3339b47a580dd1d591de62498be68eeb0ff419e83a48dff029c37f474f836e400a3a4c12704ad1c0605b80248dff16f41e346eb88321fc2343c0f52865081e05385bd040d192e32580f5084112760c3828d093a4c8a2adc187051a468c24ec48924564ff40f480fb004910ce26c80c90bce485a212c30f249d100615d864d0ef10f2ea0582ee82eb) (ReplayFast.packedGroup 6 0x9cc17b83c90ff220640db8abe8c7709cc3fc81b70c75084e05b80ad04e60c2c0f382f7020218bc10983c90a0a478c9e4907b0dee087c4e4820f038e478414c86311d810a664388052842718bc05680b704e6040443881e705ee13d446a8213279241ec14c85132016188431286f7044242344eb819c842713d405b80ad10e209cc46a862f03ce0bdc3fc93a30da6188431486f70442051410949ef83ce06b4456870121f208a2109c2130d3d235645385f70da5229e18581e705ee1d1417785ff0c4221fa438c0b7015a13bc43888a71ec617f4463c30b04e6079c17b82270b924c9a453c871016e1b3435380ad061609cc0f382f709ea040408d864f02de134c9b880bd042203bc82f925510c6087c1da84bb023205ec95084af035a2952441c4ef0d8211ca438c0b709de02b4185827303ce0bdc08d887110f73d8c33e8227052614a448e8701036e231a438c0b705ee02b4139811b0d9a13bc353830b03ce0404327862f103641ec14c93b30a26148425d85d324de1bda40dc273079249bc1b4462f82ca02da298c5cf0da50e7614a81b910350846353862e815b02dc10880ac872f0bdc037836305921ff448e821d90e21cac25d40ad90f614c405680b7043a1b341ff88a6843b02dc190887b0a6202b427a840b017a4dc436984ef043a0e741cb888308ea11c447685d1277d21ee43d9065015a459446a492d8a8231c243dc0b710f602b436683210926229c05e8798914f124c0b28233114d1ff689487fc90f702b443d8079016e27d4052816509262164383886b04d22af406389ee914f24b445349f5816e0c84556497b89de3d8a4a9c41b222d14c605b82110a61250e04f927091ab124c46a491f82623c122d0c5130b41235e112863f03d64aa2298c0ad011a13d443d8407123e14c2453cabd158a20fc4f7487b923e2a52432c18925bd0aee7f2864f05751c1e27f870701c51c7e0c4803b043e0ba456186d28bd3106c341411581ae045427bc27d05ee494c369811d09e23d8c33e8ac3058e0ba403688a709ed045606b827d022a3f9418e82f70da613c489681df03ae16342c98187121212c6476847285774ecc23c40ad815a02dc108c16501ad04565338fe508ea4b9c0ef856d11cd02b60568211022a0aec04080830dd602d215dc0b704fa045425885cf214a1b340568211063a0bdc0fa80bd010e4f5c112801300ca019c1748163058201a4033860b10ee48bc314849305763c9c74c8ea71d761c7c74944b1822a084405684f5095f133c55a8449882a23d443b8086822b084405680b7063a09f417b8115095e05a404080830b2a2afc268814f02f603f446b81e9125218842e68227274e03440e2818586c621ea0b4c415063a09f417b818509a24bfc04381b10cf60b040b482c705d20d3c45b86490b8e11240a28224895f045410880ad082a02dc13e82f7095e02040418abf09a2053c07e88d712524a642e944af822a084405680b705ee13d40c292ff010e06c416384a58cfa1b4a0c2cab322da4d5208ac211015a02dc432831d04fa0bdc4fa80810b2a061425284af096213c408a895302d207640c385e9028a25ea2f4c14f06461c04324925e822b020c040941b208a411c91c814f251e0bbc1a1820d022a07620c2c9f50d9a10540c28473243613444a1418593ea0c7404082f709a20594a0d9045208e006c91c8323251e4eec2f4818493eb105497f808700ca019c034887702d211d4252834f0886110408290e692f705ec0f480a2928715e41c9902b088123d6020803d0885219610880ad016e13d42c1c6d311ea0bdc13e831d0da613bc4328877010e10544fa86a71286051420a846f05ee105426883230e0248e42c1494387320e4c0ec8187031608340a28abb05dd23d6277887705ee09f420a84d1029e03f4a5d88d68ffb1ff4301487780ca01a490d4865807600240c487c110c3088c9ee897a8423250c108465f8ec22a9215dc65f09822ec2108c0ad016e0c7413e82f709ea2194108886111ea165435e81df000206240d981b1120e2a6431886291042089c15d887701a123d625484070ab112a6559802710c212a40d9904d08ea19dc47a82ba8953218433d82c703be075c52a82c121ce18b4834820d015612a42d8421184fa27f4205827d0ab22acc1088abe8aff06cc2bf49fd881e15644fe86d29567047c55f49fd89de3d8c55f81b114a921960568415016e0c7413e82f709ea219455989fd10c2165435e81df261600048188115243611d425290e7088a051410e465f9216287a08ad031082a0704038846f20920454252851b208a197c22249fd863a09f417b840b0ab2249e20a86d30d4e13bc4fa81df03ae164c0c3820d05de1924493921b220a42bc92a8446924f10540a282b7088e42bc237486589ea101c05b827d0ab221944938861069e27f40564abb8c92111a4fec41509a20514221492784fa00240c486bd28fa075a432c0b7063a09f427a840f124e053636984ef26a2077c9c688e6815b02dc17b84f5029a02b455d89fd017a4dc4566803d07fe0e5c47b8864959b02f420685cf27ae1eb48a74acb8da62b1e2778f630cfa2b1c558c8f715612b1e0c490a529aa44a255dc0ad029a02dc27a89fd158e0ffc1cb8081010602d40b29371083a411455d4ac793fa02b40a680b709ea09f405e840d0b9e42949eb80870f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13640ba4191876e526a0c2cccd178a04065b49261194d03be0c885550082076a056c1d91e16077a022c1e705310036077800d045a02dc07786cd001a09cc0568045030a0594080830b04e6266c9e489370e16341c0db908d1391061618582f703ce089c4384045816e00341398101016e02b400680ef008a0304366816528d2266c49b830707d5011613986cd06160bdc1e487f90bea17dc31088a70dee04040f38221008a27bc9e181be81df02dc0068273020213d436980ef016e00342778f630bfa231c07784ef1ec602dc05684f5001a06140da88e3082a51a427e877d1fa624dc353830b04e6204497f926f139106d6369811d823a19f423b40ef89ea1b4c0da8185016e00342678415061609cc0f382f70236084497f9371017a0ed48dc80ef139205ec28d8119268606b447341b5816e003431784f5030a1b4c27786a7082a0bdc08d84d11036084483d88d1276612ea0c2c0b7001a09cc08080b7001a0c2c13981e705ee13d436984ef023621ec27a86d3016e0bdc00680ad04e6124c317811b216613bc353830b03ce193c0c280c107921fe436093a308f2112c109881a830b22fc27f877f1fae24dc1f582cd02d31ac44d440d59312252c06589d0801b02dc00680d5015a0bdc36681850c5e05a40da8309051a4eec99b90d5157e2acc32d8365116e11d20b4c62f030a02dc00686cd01aa0a0405682f7004e06d4184828d05de4cdc98d885102d212a20dac977135624e418889a0830b02b400680b70d9a18bc4cd893712ea0536188898e822b15bc237403f807e053206ac185015a045431780d4830b02dc006828105ee06140da862d11e506d60c3930b03b2019c0d8942128520a3455f82a71fee07a42ae41b1830e4c2c0a681d900ce1f34058896a830b02b400684930bba42cc0c286371f41061605688bf092604544cd90b3030a199c2ee81899f7e3eda0c2c33b00a2261a0a6c03d0912472208ac00d0d9a02da06ac94d12aa256c1888932816b01041a9405790ee23d4042400d816e0034056894d12aa256440281651265003605b84f5001a015c27b80d680af02d40068057016e13d406b81150106018c18e827d05ee13c454a925301aa290c04b8531043e3fdc1cb82bb041d02d60068057016e13d40c480d704fa0bdc08a80630e3e021a006c057016e13d40c2800d061202d404184a5156102d602b800d016e09f418484f5159500360c2814d00ae02dc27a8083010202d420e831d001a4dc407d904501fa1b4c27785dd14ce12c20a6c057030a02dc27a814d0da60c74818827d05ee13bc9a887c113c206d42c981c70b0608720a6c057030a02dc27a827d03ae077c0c5858d0da609f417b814c830b015c05b84f5030a06240d884af010e00f49b844af8da609f41848ac68313061402b80b704fa13d40c4806723124fe404384bb0a6242920c4c4f50da602dc18e81852062015c13e84ef26a21f044f081b50311061602b80b704fa13d45568185095e074c29880bd044512be27a80b700ae2ab413e81d913a6061c0439371095e1eb20c2c31d04fa13bc0c2938d0cf2274c25d8575010e103e0328474830b09f40c281d90313165c05e892c830b09f417b818b029b23b425d80bd0ff9015e31780d7016e09f417b814d061213d40c486730106020455f856900ae071410f82e905da241c25282c480af09f417b830901022afc1cc88610316061c02b840f0c0a061406845698ad24eea207c2f70cfa103c8be851911fd19ce0c480b704fa0bdc0a684f50d4206cc0e286728d4313d40c480b7029a09f417b84a522fa0b1c43290a6873319dc8eb4189816e09f417b814d09ea0e640d981890ce7160c4bd86d28b0723543014189836206cc17b83090002062c0c4890710420e7417780d10ad30a4c4944399816e09f417b814d09ea075c0ef818b03120e642c686d3081f13bc7b1867d0ffa2acc1634399816e0bdc184900f058645f416382931566047c11289290ba5053631780d709ea05341cc81cd27f2102c7d54399873202dc13e84f50816103c1ba844d09263ab47c18f311e9615a485d911302850e6605b827d09ea102c0a6840f073207642c181870926177486d8f9a881f18bc0a689ff09ea02b405b827d081e19cc249847522222202339c0b704fa29fa0a6c14d0d4213d436984f5016e0c74818840b09de1f049a881b50ce6071c1d44673816e13bc353862f09ea0c7405688e304fa0bdc0f087f10b02164c0a289270ce651bc44346a1816e09f40eb8187015a262a339c0b705ee0c7448480ad09de51a427e87810dce2a6425d86670ce6236c361849321661a8254cd26f0ff9236e15b88da91032a644bb414d89ea102c55684f50da613d405b814d063a40c413e82f709de1f0423a81b50ce62ad484388810fe12ad600a831d04fa0bdc35e930b03164ecc9dd90be829b0c7413e814c955b02dc13e81df03ae062c80784f514aa12ec3694a999e4e3ab254ac0632695299e19f85d10316164c2aa45e98bd211d24fec4d9242d27d68038573221d23560f59392873b0c241134299836e0e74177421383ce47ac0f38777035a14a487c80b4815b02dc056827303ce0bdc1858213044e04040b2887127920a6412a81ab23c6272214cc0b7015a084c13981e705ee0c2c11388710532059428286210c521bdc0a2908d2686047c34f48718616) (ReplayFast.packedGroup 6 0x30c4188b790c2a00bc34686ac81b71b3425f84dd09fa1df481483a112f6177c0618b7702ea33ea061c0c713f901ee00384f502da137425f84fd0efa3f4c05b807b02ea0c5c4d48959012b09dc408407b8d9a1adc00684050d85001ea5a8523001a12fc3bf8757000e01ec8d38095143a2a8c05385bd105d025603d80070f061ec4381877f0eae1ca425f80b70186025405385bd04d64904102861d01d205fc2c0807914a227e40d581dc812b030c05b800d0a46001c3be9029141627b413b8a11012a178c1cb40c3801a148c3bf80071fae19ca04ac1ab1dce096c0f7917d0cfe17fa03dc0070f061ec43be8fcd0a4600344a38935129624fc2de90050bc62452003c4f502da1b9c291800d016e030c26e877f0eae12fc115800700f631bc39f83af0dfd01ee3c187b10e061dfc3ab807b014e16f4135924101ca186458580c10bbe1a2a03dc30b0efa40a47e98b7b018e485c0aa85df02162adc13b81ab273a4bea003c4dd0f061c0c3bf87570efa40a47e984bf19fa24ac5c683af2676031c90b83f5014e0b4c0aa80e30ac20f1c04a810f021a01ec2f787a9000d030e3be8fcd001a02dc92e92fd0e3e157c3be8fd3145e030c52b810d021e1dfc1d085e10eae1ca425f80db0e7d20c65bc85b916ed1b9e29186e68e8706ac93482c302161d0c44a471f86420902373c4dd0efe3f5c3be8fcd001a1b9c1e292370e3d208ea5089ba8a4752d427a816d016e148c3bf8fd70efa3f34411482fa4822a22411c00d0dca124c26d880109b609ec185881b051a1d6c3f181ab094a29dc08b811f0cce009457a81ed2075206e26d8a090f0a29223adca0302ea27b2291c4f50a4605b2385c30f2171148e38580b709ba003440d88210eb6148c146877d1fa6031c0aa810b25f62c849958ab68a47148c0ba8b7a904332240ba8b568eb71dfc7eb875a903702dc3be8fd30aa209ec26e800d048231b40ba8b4c8e1702dc13d877f1fae1df4006870b04821b9a400ca0b02ea296a3fec1ab22be3b9a3fcccf124862dca3c0c00100891d6e3ad8c468e7f1cfc5ab475ba4862d1a39fd08f169900762f382670039125e54d8024823b12fc3ad873f24a102de24b890d023a003424b8b29016e2f3ca5a877f1fae08545e840b7823a125c05b87810d9a2f4a3c0c11d092e25f405b8165144e20fc5e544978f0202dca348165092e20bca2747f382ca29ea248c49104291f0626d880d149e29d451e87ad820a1d323c0c0b7023a00343c087ad09ea102c0b287c0876f0edc2aa89c48f83035c53c8a73127a283c13580c906423a5a3d6c0b7023a1e043d681650f811fc6179880c8f831b3453e47ad8f02047405b816514e61d8449e4781823a0c0c1f587dd0196270236dc6cd19d9148e3668cfe823b047429186db0f02029c0c28bf50b7a52d43bf8757250e2f6a0c2c4bf03091e0636d85230f02261a36dc523023a00345998b350b7252d43bf8fd721562c8c3298657165a04141914523816e047429187ad0926029c13284bf0fba1e2406481650db51eb6291800d0926059427f877d205212fc3ee8a1908662842291c523001a1014361878113d227ac13384931196177c4bd89a88f03022492146c3801a12fc4b88973296a1dfc3ab8fd72156195c4af8969082a134499b88230421148e00684bf09b6148c27e877f1fae0f143ee81650ce50f164f4924312dd047608e80b7001a1b0c1e286cd17f22cdc9958bdc878b261c4ae817509b225fa08ec00d0d861adc08e80b7092612fc26d84fd0efa3f4c1e2878517b615440b28a32878b00340b283c4823b04744c3471f92ce05d44e7470b9352490c4b046e793d6490c4b946c3816e124c0b2800d0d9a13fc3bf8fd70efa3f347e986c3213e452c372caa524862872361c6e511c61b0a372c4bf0fba284436dd261150d1b0e4b38785139d1a8626c84db151119ce55092431431193e5fc9243166d18be67d924316ed15a62b4860d90623a5c1188e908b07160c1dc41998aee4e92083c65b020e0662302c5b90b7a286a2fec5b90b7a2d522f2cac108dd16be0988e28878b1b6c5178a0681b719a4053826b0b7a081406d83c48b0716bc17745699ea23cd41178eb281ab243c06a455b8592244a24ec2ff0939128e17d855a840f09ac103429b898e0a6a049c6a3094500a6014809285430a84433455589b2532a298c2e910a110d6184843489ef003409544b18726462a257c0630e6912a60f38800894b0c3c306447b89ba1fca00fc47b003d122624186e488ef0bb49a443b7801a25920f5c1e903d60ee20dacc5724862d2205bc0b7234d04764ae897d023a26220c2c1752486170424f91f2823b136c0ba40b7823a326c2498cb109fe1dfc7eb9243016e2d7208ed44b09b206145db8ca509fa1df43bf8fcd1fae452c65380b7023a2d6c3f68c9c830b1364a2583b709fa1df47e6800d036a061447e421389b205d459d411d823a084a1dbd44b09b2124c27c877d20520edc10943c9814e09949c243b789e23d8c74d85df072f03044fe42bb99d6085467642138426267214cc9cd12fe17944e84213801a084a10ec21d178209ac593421d84d209945b241bf964e029c5db4185830a06fc3b081b4837f32c40df8bb884272d2462b8c4b24c22e8a107c265169106d60da8bc2838f524c5e241b597722c9c0da8bb6837f326c9308b5c836b)) (q (ReplayFast.packedGroup 6 0x13e43bf8fd70efa40a43518619057e16e421986ad0ca61a2c51042bf875e035c26b84bf10d628c46ae921707ea46cc190845708aa18347448eb7057e049230cc4bf09ee120c26b84f90f061ec43bf8fd714522a142dc826915061ab227ec4bf0906135c27c877d1fa64ca43f4920b20ae0b3443594d917b50da6022861904e60da451f84bf09ee120c26b84f90efa40a44f8880f146d0da613980450d9a12fc27b848309ae13e43be8fd30d4e482c82b80c106d218ec05283a109fa31b230cc6cd09ee12fc24184d709f21df48148fd30c3228fc50f8433148d1866994920b018e2e5a27ec4bf0906135c27c877f0eae53642dc82cd24821fa451f43c58c32001c1e287d9090612fc3ec84d70d790f160b28619078a13f2327c11112710f1625f848309ae13ec3bf8fd7287a011436684bf0906135c27d877f1fae1df47e987e9059a10141e2864f0d661ae44ac8095861a025235ec4fb0efe3f5c41146198c321af4361899c81570c64279938d2672418c415935701560aba361c00702ca12fc3ec86c30fce25da361c17512711af64c68619008a13f40b286cd134e24dc35cc4d7097e1fa416694d91351186602286a70c323fa430c80450d4e12fc00386b90fb225e40ba893b093a25420c9c1870d4e0bec99181e906260a349dd8195032612ac0899339119245fa35cc619008a13f4366868b0ca6059425f848309ae13ec3bf8fd70c9e251c90989488d170c4c35382fb051a0bbc0f493bb27fa204c3e686ef00e241da327c4d7097e1fa40ba82cd130e53644c24619808a12fc0038619131a1a9c31d87d90182135c24184fb0efa3f4c9058165126d186600387d9131a12fc0b2893702ea25d230ac1ed0e1517f61468187054e2a7c89045ef9076147c25445e1a9b22de2291c28b078113f600387d888b7061c44e43b7851a29dc08992fa837f2d9c1de8b5e830b06fc5e18185164d02de59d8785183101161ea804500a6059427e80070256116c05b8483097e135c27c877f1fae1df43b58fd30dca0edc088920b06620c2c13d882101820a34291874324e6199c85e845f21aa1fe2291cb210f0a2ada27ec007025602dc22d8165097e120c26b84f90efe3f5c3728111066230c222dc0b712e6001c095848309ae1e144f542818cce129205bc007025602dc02984bf050213f42918165097e1f9c22d452389ae120c27d877f1fae0be43f3828d02ca148c0c39121054e194c07c8145020a12247fb832f1a15148e5628175140913f6604848309ae13ec56a877d1fa605945259329241603042548ba0816f12fc003812b133605944a581750fce2622022c16509ea1b4c25f800702560e5c26d848309f61df47e6804510020be405b827b10360a343ad8a770fc606ac25286670d72177c12d861721a23af499b9436816f12fc05b404582ca014c0038281025612fc26d848309f61df47e6839709fa0c2c0f3804514b604941de877b14a628dc2ef933725fe465c295404583ce0c2c140877d1f9a0be41ce877b0bbe14140dc83810dee21fc058804489fb12fc09580b789060e5c26d84fb0efa3f3421780b7060a19b45198a1f1452014400f828d0ca64354515447b800e04aa1dbc4bf076e1b9222dcbb302ea2972217d40914410f1e658924316b90ede0ba864e872f0c1c3f4433b890e0816336833a82eb0c0c3f440b79dbe488454085ed1459016e2f19118800f003402d8007016e312c5ad849309fe1dfc7eb8ca5021f0bcc9008c0d0132327205bc4f502da016e0b2800d00b6001c05b8a79141e124c27f877f1fae085453d40b7800e016c0068175040a137405b8b4b2996319205bc00700b605d41cb80b7001a081426e94b50efa1e0c7e98703021e532c1358cd91096031c0988154821f52d43bf8fd716e219f45b7810f094a2aba1cbc9c1076e271a102c4dd19d633a45b686a709de0bcc4068cdb18c61054268897b184612e4849933682eb003402d800709b605d453c8a0f299629ea0bac307000e016c05b8175040a52d43be8fcd2446116c62f4205800e016c1838175016e423c62f8d0715f905d64e2884d19ad043e10a8b3e80b7059400686cd000e016c5b886db14fa124c26082f309ba319c27f880d0efe337c7eb817480b7001c05b94b50efa016c260944f072e319202dc00709b652d4006860b016e08ac02d8a4f040a267a02dc77f1fae1df4003800d016e09ec087805b072f09ec120420598ca22ac0fb8b4a82eb52a461386530f59016e53d805b2952047632987c0821f1df41208a0e81133c742ed40078112030c00340e58b7a3322061c4f51759022606180b7085e1b3407281f50112029c0c28c568113022441140e5885e1b340068b488187030c00340db89b2136c65940c382ca0f5203dc2790bee3a52003c4f502da030c03d8007001a1b3406d860501ca029c13581850926047442c87b50e5a280c03c861d040a16040bf86bc81cb0034003807b01861b3406d8493296a1df43bf90290eae282c4bd85df1422181446589fd01ba4a1a06dca19014e061455040c380f60034a5a877f1fae50f203dc4f502da137425f807b09fa1e0c3d8877f0eae001c00680db0186029c2de826b02ea4a1c30c85df12f631b2061c00d000e01ec06d84dd097e13f43be87830f621dfc7eb9029018617f45aa847b018e2d32061c6cd097e19f44bd85df0bb2) (ReplayFast.packedGroup 6 0x19d446c8e98841f120c27f87830e06181499b80a5041e4e12302c60500410ce626b8cb10c6e0ce230cc4f50046124c414800709ee064c2709477189a136427d877f1fae18144dd89630fda26ca302c20f019251dc26c84fb0f061c0c89684d305fa081430682cf00f202940a7860503be16546244605863218f4319863907ce4db415081dc89c32f3427986a7266e138462980b30cb60ecc37041938c3218bc24184d7032626ec01084c126e24c6c27d80f90c0a26ca0c9c62f0c3218dc241844d01922b5c0c9867104c6209c010467183ea1e2443a80a50ce2088c3188f4a8ce318f431988d90c723ab47ce836f0eda3e6ca09853921ba00ae0158f308c6f120c26b8cb1004213049b8931b09f603e43028ca88c3318bc24184d715ca186404c947709f61dfc7eb94228c3350ec30c462f89ea008c27b882928762b942498619933a032427f87890efe02947eb9337284513e63368c508903120427c4205819220e449140db82ca036c102800d0c5e26ec24984c1060a48942f686188c5f00343b08cb10c33136c19ccb5d189a0bcc04c880d195108160958493040a130425e8c57013232ea06dc165199a26f401084930672003406d862f19650ce66668619199626f427a928519660ce4251862f96d2071c179860d101a029499b8cbc8c331304a5a84910efe2da43b3937109ee4c6c07c83c51979183606487888c0b44041e244898cae12222f7c4b7284d178647780d089fb13dc4af44f98cda4baa270c415020a4cdc2f98027241112fe07c93708947173c9f4449d88f638e2123c24722b511ee48282be88ef012c1a7446180e6048a22dc57301a1115e243877880ff034403f94148427084c82d42dd85ba214a202c3071fa63f345178a570182042c93986bf080911562428460886710541084427a2a21d7a202c30f0ff90fd68a182ca8477078c11d917c83330c4c83b90b503321b221e4c72b0e790f1e270866d08be406c90043c5882621ca1dec0a711310ede8ea878686d7137c935436985f61fea197d3c922cd0aee15d836a85a311f476842af851a0aba15fcf711f360e1471d42bb900e084e2ba810fa09a096a054c2fb08b5008605480211896059427a8007004602a4010810f09063194527899f0982082c0638c5e823b00840548bfe821f044452740a98152084c04c8cdd000e0474047812b264a1dfc7eb8021194a043c5ad84a315c5087608d82930bdd084e109811d82ca02a68d3808f01520bf48d1821d004211ec08e8a7b14f2513c992877f0ece3f5c10a8a0f057629d42fe89f6857714c413e8187065d047610e8021011e02a423d920d023a1df47e992ed0606482c088848309ae0a3400384f50576025420585d91f3a3c14190886f080a0f848b8889285772f445e780171651047634587e70ca61df43bf8fd31fae4bb41668303121a1ac45e840a9811e008400382bb0152512c0038021011e0aec08e80a9147a4c943be8fd30042326c82b89ae823b327c054c12b0152513c08884c109ae0472054d3250efe3f5c3be8fd309ae1a9c51e87e902ea482c16680c101522f4404a8b0281531acc054863b17290aee0108c0d043b1b34047411da8d20cc466c408f804204746538021023a319c0038021023a338c0478ced09824c943bf8fd705762dc410e816514f9087626093250efe3f5c3be8fd309060444976817504160b345e980c10d6609cc2d9887d0c75047604784f50db20594010808f000e0474260944f19d2338408891190bc6336208ec021011e11ec1cb8a7914c20e5c01093250efa3f343388a2714f61dfc7eb8215141e1f9c51e408f8042023c08e84c119d9084e0108c0c811f008408e84c1194a0474260802109321fcc003802119c2120c08883070cda023a08ec021023a329c6768021184e0594003802119c64c943bf8fd709ae29f463387e9051a0b3440686b1272e337a08ec2130042001c0958483264a0e5c3be877f1f9a3f5c08e8165194a312c087940916b61bec5db411d94c229ec910866d059a04740284213800e00840958397181a059451e420783da00920dfcbdb20ae261a0dac55d029d06160888a4c816f087495b40458c2e1572010c021040e0f140228007057e04ac24984ff0efe3f5c1e384ff0f061c0c3bf8fd7042606140da84ff0efe3f5c35380b705fa026499181bf03da490c1db8aee816f135c05b4213879206fc5b38213013206d2055c6f30c0615dc3ed4021857e0f141038045000e234c0108bfb18ae0bfc1688ba3097e13dc24184d709f21e0c381877d20520ef462688450192177c56b827f189e061c17f8105266e02ac0528cad2615008627b86a70042026424e8aef077a2b9a010cc1905fe0b4425f84f70906135c27c877d2052303c5c988450192177c0109339084e0da460588dd15910da627b84d7097e120c27c877d2052303c17f82d1172621142ef9339084e13cc18c86a70c7a18dc1de8c1109a24bfc564836922fe11dc9f14369a4a6275c52142bf82ca081e1e284f502da0afc1b485d9097e001c095848309ae13e43bf8fd709ea102c10386730c0a3e72103c4bf0906135c27c877f1fae1ca43be8fd30fd2415c16982cd0c5e081c2f043698d9a011215fc3690fce0da400380450d9a12fc27b848309ae13e43be902909ea102c27e82bf150e2a842198a32857f12fc27b848309ae))) (q (q (ReplayFast.packedGroup 6 0x3f5c198828d09824cdc86a80a50ca652a450c893504d21834508432b86560cc698d802086571304992877f1fae282c10a8a5885b30804010931b1542120c50d8267266e02944a4860d150d08060108483041e4c943be877f1f9a1d9c10082d909ae5024549880d078a0bcc07c937114390b6619d8aa484031b3427a82010da508fe3be8fcd085e2972100c02109060bd426b823f09824c943bf87671fae0b4416c8201051a0c3417a844d26e202f434593bb01f2207c32994210c8a3fbc2f0894104fa161a100c28d14260f1426980f90402468a16cc02109ae1304992877f1fae0b44505876726e203e452984c109060f12168c21505e60f0211fc2f514b6083c54893250efe1d9c11f85fd140508fe10793250efe1d9c5488413051a0c3401082f5089a134c8d185ef1406080407c924705a2194c19982a9031e207c25585a9265908060a793a10a423c62075c4931de10076095801d0326008c00f823f003e008c36680eb05b212fc26084930606137493b84fb0662080406a42d9800e13749be8fd30efa1f7426082d906720c441958cd08673333c195c1050be503ae01186cd001a126c19580eb097d0cc6181927701962682075c0230606007c2499277019603544b387ef05e603aa195c6cd09361f7211fc053000e13bc353823f082a314c99b810507a240f211fc00d047e1304181833106560faa198c4c10fba201400b8966847f003418184dd091205647e9877d24963424678823f16fd0b3e49a894111c61fc2055ca850922284200ec1930046007c00e8023003e001c3668339001a02ac17984c10d42124c27d877d0efe1e0c7e68fd70e0652a4406865306620464167893f14de099403e878d10b10b3e8a5894b01aa29c413282ce815724d4508876114390076029800d0156282c277830d0d4e003400382f5003a105499b810518a648241d985ef0cb61964249872b01a20a7427f8321097615ac2bb877f03b23f5c5008217842a280a00ec493042e00742488a84803b0bcc26c801d078320345474217954225245438a9104ce085a145d0310bc90796037921a81d70794351830309ba050427d945b25d6489401a877d0cd619a42f585bf0e760f04075828a897f273c18889ea8937130425e82050622342a244c0cb018a273a1fcc0cb13610ce6543865f12910cc64a0883715250cae43580cb1399083e26084bd1521081626084bd19e106fe24181be8047008c00f8a1f040a083c5cf84c10d9a2e845cb883f12e9083e011820f1732008c00f8a1f022213745cb833112e9083e0118b9d003e287c2268b9f002e13dc591420580462e4a0dfc1bf20ad008e00f8023032508063b8877c837f410c4914023804606fc10082830efa3f4c10284f70d9a2dac06a920a840b0804141877f1fae1df426e820506120a345ba86cd09822cdc17994a9101a194c86a8be4840b080426089770d9a242a100c493130e1b345fc830725022f6a0dfc023004228cc0df8a0709ee4c6c9b88a2b01f212220dfc4c109260bd417986cd146a136c27d880d14421dfc515828d1fae041428440238042008c27b931b26e2124c26b832b01f213ec3be877f1f9a1dac3b38fd7037e52c4100832b02221fa416682050ca61a443458fed17c908167f786b117c508065d883c5175106fe51983c51455008e10284dd0926008c0df820f06120a345ba877d09fd06fe59b8bf729962fe2011c6a7040a137417a84f5092606fc99b8105014a0ce40118111041e10d43a691b103c6194c0bf82010982261c1988bda8403137427d87e90efe0b343948fd70d62261c5fa8b3504d6080219cc2050156083a0dfc493040a137427a832b09f6083c3be8fd30156008c97682cd037e203419c8be0837f13d40df80228673137400b880d165902ae35380ab12f50cae26084bd17c5083e5d88b25002e2eba102ca3314620cac50341b38cfe06cc3ed4193803e469a06dc8e912f1007e0b2801f01b62e4c5e184c1177213640108fc70efe1d9c0c9812b09262f0c2608ba301322eec40683c5097e50b20c9cbc3001a50b440684e11775007e0b280db17262f140c9812b174619b404c8bbb003e2ee20c9cbc5001a2c9c5e184db05e620345d180991775047616781fd0e0d03c628d8b1c81b7036c1fc82050c0a003409584d709e61a9c08e848302ca4dc405e84d3041e52d43be9029182e303c07885e70936064a107d37101f2059424185cf181e30643e284c10efe1d9c56483c504fe30445fd8d15107a03f4174922b059103c660b826909ea303c2f3820f11960eb42d983e707d24934078420581b618140b280db040a2cec60b84930922306210bc0c9067108160b28b3b025209940b28c190982124c08e8c0f09b23f1c102880d0efe01f46088fd718160ffc10b460582ca26321fcc0db02ca0fe2210c1d911524f921fcc98d181e1d8460d43398bce1364925877d0f061cbc81487b107f208f430d85850e450c660c7946a81b7059406d420f83261d74491419381920fda055c0ab0b5a10d207dcecd026e389a06dc0db09ea1b7430c8339032603ec251802081f7135c07d89bb12c60bcc40689b30132267207dc483089a0bf427983190d4e032427f877f0ece083c146809928ee48ac01084d30bde12e407d826516ce2d7c1e280f9110a48c207dc09905fa468c3c480a5029e03ec2ae8421013a) (ReplayFast.packedGroup 6 0x2f340319337190602cc46792fa80c7001c008819314b6286c501805f84f60a345e6830b05ea06cc0d584a525f60e64a1b8117119e05140be891103f207ba029c4f5000e05b2022d24b264a2a2a008c011004100a628085fe8023004427a8007020a4cdc0c9816d000a1b4c014812b0906064c00884f5000e05b499b8105000a0bd418583210da600a40598bcd008a017c029840d1dae04b409b8f0500ca38e202fc025211a465c247812480a706b404081df0656164c14886630cb24352022c193002213d4003816d266e041400282f506421b4c014812b179a011410b4029899e1054277821124120ecc32d86590e5614a425d4011800e13d48978053032613d4003816d05ea2f340cd8011092600a2018c4ef08e611bc108810b06aa0eb496e4011862e0a3424791a30356129433d81ed002250da014c0070062049409584f503362f34269805302da0bd40c983170052030404c805f035e41fc94e85350155017e003907b09ea05b417a8193062e1a9c02f8063004a081c0f686c504b1017e003812b01820264003812500be16bc07540ab80be0e6a04cc8bf05520444105405f89fe1df43bf8fd31fae482c26b800704c2282a014c007006204940cd84f5179a05b417a8193122200a40d687ab00bd00a627a80070326244401881250256066c5e6805302da0bd418b825b04ae46fc174802900be0204034840d0131017e012855d0f9a03dc32393a08053064c029825b0bf61b140188007024a04ac27a819b02da0bd41dd8a5503be0dd41e0805f028a382c01481110551017e0c98053062e095c17484d709a6053c155865321460f3472888bf09f625843bf8fd7295226a2018c05309de11340cd84f5000e2f34269816d05ea064c18b86a701f603043e38157035a41fc12a908d20ba3284177814f26d20a8414f8891006201e40e6805f0156238c45f84fb12c21dfc7eb83a1042a26a2055c0ab09ba13fc3be8fd302b20b341d0833904d616cca648b54815702ac38385b303fa0cec50c405f9eae1a6c7ae403183c20dd41e091c50b660ccc018810711c622fc15484fb24ee1dfc1668fd70d6626a2018ce471c3a38d47028e211c92158402f8031113614f2083c0e10262396a055c0ab09fe13643bf8fd704c2286c5098657020d055e0c681bb0a1e459c47340fb80a613bc0cd84f5000e2f34269816d05ea064c18b86a7122205a40c98317000e096c12b85fb0d82078c17480fb00f2055c034840e82af001c012855d0f9a497c9ef814f0ca6042c0bf80a502ad03ee36084ef14aa077c0eb85930782106c1e4847308de194c152810b072a03ec72884dd046506ee0c68593261d063617a83170d4e0a443a282ef0e562fc425d4169835a06ec2ae87ab286e422a0abc22902ae238c45f81690551055e0c684dd09fe1c1c3be877f018e3f4c7eb820502ae0b343588c6c84c30b441358aa08453216447188bf04520aa2119c8bf02d313eca2d877f059a3f5c0b4422992c213eca2d877f059a4ec207dc2a9031a03ea0cdc4f5000e2f340b682f500a6064c022849304c1011614691a3033607b43f58044842f135c11984fb0efa1dfc7e98fd7129e085c088822885530b3c4a440ab81562a1a130c4ff0efe3f5c1d08aa9042a2b7a114c4dd15b6031c0aa42179402085c4f64207a0f6009482e81ed079507be18582f528a2081c38541bb849a06b43cb418d874209ac5054127a3f6096c0dd82e482270a3438580010551041e26087bb215503fe25392288053387474580291cb5033e0c693f6819b01ec17e811304ae09742fa82290cb61492061c2f500f6033c089825704ba06b43108361031e4c640839359010d001e0038020817707bc12e40999f4601c678284591f05001e066809909ea0334061819300e209ec36b84f30c5609e405d8007089a0c5417e8bcd190614c407f851f10ae049c1304071819a030c0c98007089a13d45e6933700e2147c7de9196848f0bd403d80cf02fa044c12b825d0bea08a432d818f16c5044e174831905c9033e17a862523f6096c17481ef0ae251ec06840cd8326044c06780cd179a1eac28f815b0aba03dc20f8bcd0f56157417e93a082bf0ffc0564113800e064c06184f507d609ec4888bcd05fa113416c862b04f209ec05d831502be044c36b8623048e4d5c130902705d24de21f5c193000e113427a80c300e3059403882d9a2fe1b5a038c1650d1224445e684d305fa0c540af811305b20fac21a825b00e21574012814f01ea12e41e9888b054d10d62fc86d687d724445e684d305fa18a412d80710aba0fac012442f979a1e5a1f5c14f01ea3fc21e0c58d0b26034219dd3ff06730ce430786111f650ce67dd86131f690cce2d78ef085230ba4148852904b10cc67bf84591df90cae0d7858d03bd0b661748748847f3ba40988e24840317a4238416383da45a2003c1930256058c00341f3882a285a0b1c3150fea2f3428f891102c5070e44f8e1c832700740c98023003e120c0e1830324fe4bb20e1c02104024c6c11f802105b2080422686cd051a133c17a9337020a2f340e190d5016646c40008435235246d40f98519229a1bbc3ed888d00e218fc09183d701ea110a11fc2d90d9a296c260823f2649070e14682f5266e041486a8c83016646c400081c3086a1f6c0f9851922990b66100848305b21304992832b0efe)) (q (ReplayFast.packedGroup 6 0x3400384f5294a24dc0b680070042266c183801d011e0be44cc8291098204ac00b8991203e057c4c54017800e0074010808f045a257c3f88998801b064c0038021011e0074011800d09b606742608007037100360c980070042023c00e8a4b1836311400b8b47001a04a460441b9872e20fc27b8c2d002e2d020ceca471472532c504800d025228da011c1930982001c010899b126e008c4cb4193800e06740dc8192833b06740038021011e00744c6899b126e0be45b5812b1316057c3ff419d800e064c0ce81b99886292406c8c2e833b064c0038937132e264425e80228327001c0108c4682eb17545eb81452929057e7e68fd309a628bc52b925d25fa030408585df0cce24443a7817b1146017a08ec07d023905365b5893a82530c3c17f81e7044e4dc405e82730dee098410f891d037200040248527033a141482f8f1b206649a2075c27719ed02560f3830f044e0d8413a81e7061e089c10781b90f020e041104023a11e263a00fc27506d1007600f8023003a02540758761032628fa075c01d0042064c5254095803a064c49b401d8046025400e80eb103a3f4c3be8283103a3f4c3be830302520c446174129850600844268cfe81d70534010899a812b001c0ba881d0e261f5ca58881d1fa61df400380210506311a010c007012a091c075801f09e6124c60c84c10042303c26c84fb0efe3f5c2fc82a502521acc2d9920317f61bc4564859104f206ac31f936f02bd0a9600f8021045a091a14fc8cf08e50a4642f899884fb0bfc3808ffc848f02544694217842e2502119c949046628ca10ec9810439082e474820a830b06140954241864e2f5a075d1a7012b05940038095001a04ac24184ff0efe3f5c3be8fd30042091c0f3827305ee0c3435380eb048213049b880bd264e417c10f85b310c61acc95082cd260a4bb41308a3681d7003409589371316482c060863a812b0594148827d000e091c36680eb14121374141877d1fa62ce404a8aa685231b3413e8007048e291c26e82830efa30147e9809515a109f60038247149252d426e877d1fa62b4c04a8c0681d7005c075426183ce0bdc48c86f6848f007c01181930d9a091c26082610fba291c2498269092228244f8827d0046064c06b8a3f01923a62130c247126e265c0ba801709f9091e4cc883514910906617886d149105d649b8999098205d2119c0c9018a2a1a0abc1570f2108a60be83ff07cd08762448986842f24bc515412380ca048a10ac71520ad08461ef9168841f09d4808420b92f20fe449d420791a212e2102c66d18b107f6851829683ef137c22a41ef861e49920ddc2ff043906ce26283c4835f139c4044157915e055a0cdc0231735063617f9371029e13448ea821e82e713a40fb41699ffa235a0acc3a70211055e1748400824f10ec1b7410d821a398c0fe8e5e821b3c7c2da8f58820f09e420240e58b82039207dd201149103ae5238a3f0aaa2922066c30706062f12061cb5b0b722d9a059ceef1e9611447a240ab9e0e3e8c2288f8c81330a642f685e3130901fe17285b080c70a34a1b84a480bf0c9c0a74053851a4bea028c06b0c81004613c8802800f001c27a816d00221f9c0c9401180220082022c30f036e2312008c0530926011426080110326014426e84fb0efe3f5c031828d00be320c86a92fb0ca6042c35882cd28b5017e13d84c109ba13ec3be82410d9a1dfc7eb8fd300be04ac3f482cd2402276482b8cf280bf09ec26084dd09f61df412086cd0efe3f5c02f8b8112e62034166928116f5017e36682f300be480458a4063808a130402884dd09f61dfc7eb877d1fa6134c008819304f6001c031807f266e04140528099025604943f4920b232e0b3406083270d62194c2228447082e0d1c1b0812681331b342f989ab18de3174063807d0e0d01fe26e86cd18ea1fc45ab4063898209ec185806312c220fc5a640638982137427d877d1f9a4bf4334877f1fae1a8c17994a9006a19542db806280a32f34008819304f60c2c17a8099051a1d140289337020a435464180b3286a196497d807f048e233c83e405180221b3402280070156011426084db09f61dfc7eb877d1f9a02641468bcd0022064c13d82f500a252a406186530256044c412877b03da00942ef861680a3001c0c98a130cae014433384a513d9030e3bf8fd7013200440c98045000e0bcc02f920113f5026600886cd0132001c52e4099808a130426d84fb0efe3f5c00386b70132041499b8a0b2952194c0618685025619b422383d71f45030e08284150f6d02660228011000e026436680ab943a0bcc54986a11019026602284c1000e136c27d877f1fae294ca158a0a80c73f347e98141060e2c7c52b925d25fa078c086855f02e6148c39d4045892600440228063032609ec1468bcd0616026499b8c8321aa02cc25292fb0cb2199c08588cf019a04ac060820b0932425a04cc011008a1b3404c812b015612f45b58d0a815704441cb820b13d6031c67f409980220114031819309fe09ec366877d04822e3c02f8b2080c71b342498c8913521a64636404580221b340088007032609ec18582f5154a296c146874500c6011408290d5190650d432c92fb00fe41f40614045800e2a5c33684db0d4a124c1078a91008a1204209877d05aa46cc7e6876b0ef650bc1f68a8680c7001c0c98a5b051a) (q (ReplayFast.packedGroup 6 0xfbc155417f85ca0f0c17e91a303c60a3499b810521aa14c405291b10552194c366818702fe06bc16b82f3041106be22a82a905ca16ec11d931b05ad05be04f87de82af0594240830c81b30bf40da4093863a0c7c177400784f6001a018c5c30e19001e17b8167135a32340188c9901261c4c3eb8a5f060e001c910812a800f00c464c8c8d135a0bdc00380d916b2059c52f80930e261f5c91b8c95045a0c445da40d985ee13ac0188c99191a26b4003802701b2323c0b38c5314be0ed462480c722b2199c3f0927911e2233c82d840d03e603c206cc2f70062325c6468c99135a50ac3e18fd302ce024e2a88a5e806300c40498c9112f60da2049c2f7192e13b436380310d96325406c8b590b760bcc3648667012632344d6848702ce297c82b90970e1a12649b240d9991a0bdc27686c700621b2c64a80070a161b2404986a709a60bfc0b380bd26e2297c1f183b501b2179c5da811b0c9a05bc0958157090e0444069806b1e0905be123897b02dd03667cf8eb3091a121c069806b191e0794648403181260bdc64b84ed0d4e32344d6800709a6177c36586c1192a142c8748b5902ce02f49b88a5f07c6139c1d684b307ee00c43b182150255024e64689ad05ee031c06c4007800e024c13d8c8b192a0a0c64681af0d9632620d7c3af176a17b40d780d8850709ec1418b59004e31247f48c0a850709ec64689ad000e024c64a86cb1932322c1418a5f0aa21c343ab9331192d0a0e0b3800684f705ac003409381260a0c13d809382d6024a06cc16714bd024e4d6860b1916325c0b38a5f0282131c35184bb004e13342048c8d01b2031c27383af193213b425e84bf20ba12e420880930e721c543e188c1267512fe037806b097e04ac24381111e0912fe23a867d06d112f67588ead091a121c647812b082a52ea25dc16b191616e464b4283806a0a0a254c4e9060e3f4c7e68a570d7652c40858667117a04aa24ec3bf1da5126e8e88f3a86d331240b58368892712344d940bb877216ac05d4491869e536c1a6448f862e48fa244c085011a01a41d14483806a0e52240c311055511fe7de81c288f70284177431582ca0c52237c06b1d79115613b8035073110ee1748d0484eb09d481f44358a2653ba1fac30f07e9107e206888e881f158c8b0440d8a06012ca5e440585fe1cc2200c5d1067e43d21fcc72b24090bee4f98ab915ca0c4457842af85f60aba1f6cf2d1e7a116477543eb8ba6196c2a5844687af2eec1818a64854b0a940b58ca28213105420e8108873326e40b5839887ab011c8c7420589f2081466243cd88ce20cc25c43cb9cae04ec73943c9837e12e20e1c1c3027a04ec7064029a0a200a21cbc2eb00020a9a168c26904ca0b4211dc399055216e41cb41758f861cbc11d4023804605d2003c0070b450f1600386b48787001c4d243a7800e260a1d0c00716610e6600389e2872f001c4e14395800e300a1b8c00718c10da60038c5a8673001c6404333800e275218cc00715190c560038a44861b001c4a242f7800e324a17ac00718410b96003899485b3001c62042d7800e25b216ac00716a10b460038b86859f001c56742bf800e255a15dc00718d10aae00389ca8553001c4f242a5800e339214fc0071a2d0a5600389e68523001c5c54283800e26fa13dc007183909de0038c3f02d6305a0e8d34106ca0e8a04ac271012a06ec8e982ff04ed06ee1388095061e474c0dd8361250606fc23f829505ad06ee2e6934c812b12a404b82ff037609ec45680948377074418782ff03ce089c13891d3095214a40dd908d031622b42a0930284f7173404a427783ce4bd47fe416f8b9205ba139c67d053d091e33c93d482ab0f0c0aa420f86c20b9412e41f7869a476c0208e02837f1aa435580d0837b01a41b84103820629aa0dcc007185506765208657149106260ce81891f7e1a5c7e1419d8ca61a447df869d1f71064e24e847b290e0afa0bac0071829043e158810e82e7001c575415f85fe0b24380821e823b4c7c068410394c2298c9958a0c81f711f43de81b2811f001c4274035800e06f2011c0071091008633689aa803b16ec2dc8b5a802f11f40d9400d99f2001e003816500420f52003c4f5092605b400e8021011e0034116800701f6282452482f30982292c26d8023002e00d427d877f0f063f5c38186f50ca6057c0958119147604740608911000e008452584db09f61df47e682f9011e134c00e8a3702ea053c081817282eb02e40b9c8cf0fc627c20afc01d0042023c006822d000e03ec5048a491496136c26084fb0efe3f5c37a86530f061c0c3be876b05e600d42d9827b0046005c2268a370cda28fc0ba8a3b057601f41ab811d03ee38d4060810b01d6023207dc017003a0084047800d045a182c003822b01f6057c260883f1682225c0b9415f892603ec1838017000e4a0461740fb8926001c00e8021011e00341168b47188e0bcc26084dd0046005c27d877f0f063f5c38194a90d66194c07d812b023230c460f80c7023903ee0038021188e130400b81bf1861008e00e8021011e003411680070046292c5208a0909b6492c524877f05e63f5c07d4023802e0074010808f001a08b400384dd0046057c260883f18521fc45a0415f801a008c00b8007186612f441f8c2e8047137400e8021011e08b40038c35168e1fc462340178042) (ReplayFast.packedGroup 6 0xe8699b8ac8873705cc0b389f306fe2bc4577830715560bcc90087c31fa64cec572438f8a16064a0b3c16702e502ae1c78eac80e302ac0388453089e3c021cbc3970736114c22c8ea687374ba474343979d563afc2288e8e87130f7c1c4438f9d4a1144744438581ba0e121c6c82d05b609d21c4c62d03250e167338e6f05de39b21c1cf791f1a0afc721437f8d960de21bec1f529bd0dee326868084cb2d7c1328bba82df132420a921b02de12e2168c45505a209ac1d0437995da09ac55543778ade1e8a11bc559011d08d636092da82f313940bc4231846e08c411a822f1dd908c674182311d1908de7728ef5046e3a121bac16b011d0da6244819286bf070c8d6819286330c640b58a6486b74dfc8d140fb81f648021acc2731f350d5e322845a866f195c4dd4335a40232f2199ce691cda114472c43319f163ddc1508fa0832f13240cb432986623da218fc375066d0c361ba835e800f0e340034309870a001a177c383000d0b9624a800685af121400342cb86fe001a164c37d000d0afe1bd800685570de400342a186ee001a14cc35b000d0a5e1ac8006851f0e2400342738b0a001a094c7e70251004623e801084c30bb4194425189de09ca125c30b04c1071e0e389bc80b30164207423388ce192a112c2e1072d041e2748106843b06fc2cd421b9db212747294219a3060846a59819283e3151423b41b3843a08ca0adc13b06590286882841513b50266245800680fb02641cc405d8b0612e2026c50b035d006603e8006802300640d98657098a0b343b487c90d61000e2be8553009a228402e8001209a0e3c14c8011043601d40ad808f21920aac001903103e20d4c10885a701a240dc1dc85650cee028432c927905ae067a108c219097107c68649037030603441d98a9b004a07c410881908307159433b90a324f20ed44674011800615f40c186030afa060c14c808f000600420c1c1830532023c1558553009a4324826838f0afa01d41d985a5252e0f9c81b841d064d060e14c808f0556154c02690c9000615f403a835303064a5c10cc415206d060e30180118d961822001c15b0532000402685530022060c1a98003001e105c04790c905561884a5d4003853201740ad8003035608640f691fb1339086614c808f0556154c02690c90002056c008818306a601d4012841924e212e20c1c57d00ea0f7c1e783db02c6023c177802480230a6404780110c1600042a9804d114201748268003053206ac125857d00ea4324155818306a640dc20a92970bfe210444181670241060e026904d1142017414c815b0496094c126807500024c9c488842f21dd00462a9804d1142017482682990496094c1268011011e432415f819f05fe0892008c0110002154c02688a100ba413414c824b04a609342be818300ea070c150819f0432417c380401180020134450805d209a000c14c81ab04964c24128801107ba11943434011809a413419e855311420174001829902b6092c129824d00ea45a41cc802500220dcc87c829705461772128c553009a228402e904d00060a640ad81ab0496094c1268353011e0e64008837321861b445fd424b871e086a0adc299009a41341c7805d11420b2c12a815b043718fc4c9839882b715f488a815b23aa0f6c165824b04a20a64000804d0aa615f40c182e5061212b4164828f033e086c48b428f851e0a8492f430987b60f3c00084b90836172487782a103850bbe81b82ab15350b2e0ad91d505320004026857d0aa640c417782cb06120f3c186846901ae13c48db84b910aa067a186c57d22290c262a9904d0532056c8ea82ef05960e3c2be9115206215f403a913105ef03fc91783e708e60ecc32842efa06215f4177811722290bbe026815b23aa0a64000904d071e15f403a8025012e0b2c8b5911505cb119423591168597132c047415b8532000402682e502b610e416580ed05910b2e826838f0afa060c13d42c980ea009404f808f055612e20adc57d0306070c000857d05ca01d40ad82cb05910b9614c84c9011d0b5e10d82b8859311148ec82c88597105488a42c9a0ba420a15fc2fd0542053a155c57d00ea145a14cc2ab209a0e3c2be818300ba0a64728813b027a0514708429985320aae826838f000615f40c1805d00ea156481b827b22f61f1a141c7b9050603849ec42839c2204ec4ef41c38506070a14cc57d03060514141847e8133026414c85e713110aa6259846908ca0b2a14ac9b5027a04c4778427b84f604f448f419383260eac0034283825a04d40988e1284f738e409a8e1a84cf0d5c0034247861e096412d81ed224610ea010c0210fb108ee2e5817d037e4d7a10ac95302f908260b38165004507ce310825c83cb189412d41e38c5a0f920dac035059d06be1d48847000d0666039919c82ff121c1cd4175806a023a0abc335000d023e0118165061a0b941e1808f025605d414a8157074e0a2415f4157811e04ac0ba8157052905d60b2830d05ca0f0c14682fd23461b3433e897b09de1dbc3f584550552177c0cc811f022e0e9c0bf8a7705920c0c19982d72856099c0ba408f85ca023c0b2830d16d60a540bf83330d4e121c17283c306120a3417e84c5035e1d943e181b301f248c4a1b942120ee1bbc0da942b05ad06d67f485fd274906be26286a30826044427181411fa61dac39c920b08ba))))) (q (q (q (ReplayFast.packedGroup 6 0x343698455006a017c4bd85df000a066c13480c5009223ac0d0823d0e661c4c84f81b880930c0c062845504d200d408581530e221c0c42581b8800b1b4c33e897b000a00d419082f902ca1fac049839d0a52012415c811f112a3ef482e891d01be0b3c017842103b243bca3883c51ada3e9206fc321059e420415d802f09a60cfc21083e8809319f401a9269059d003624181b508aa0c8402f804901be038468380eb24d2030421d84250bbe1b04006829e809301240b283e100ca021c0918293233e06d418e8455006a0c8402f82f9000a1b4c04980df01c206ac3a287eb28be0f042108993198e21a422b833a81c304ac271803505a21e740cd40df836a04ac2718455006a017c094819b04d21e72024c1b50256115401a832100be01241ca812901be1f440cd8269018a381a06fc11108aa00d42078e16809306d401a832100be037c024839481bf04ac088803505a2385c3e88e07018a066a024c165035601240ef81d724c60f840e1405f864201e409e813700be051411b87b901be3ef473f405f826e04f409880790266052402f829501c2396a099c0790f72038472a41298252025202fc05f05f20594099846f029d017e0b5805f036901b6037905c80bf05ac01a8321003204e402f807902ca01b4125824722f201260eb81df0092498a123c321003201e411b87b9023e038412390d321a206ac77942478506091c1e285d90795092e03c805f027200640b58321006a01b40b2809501ad01b60b2806d017a035c195824a80db134c17c81650596228c0a78327017201b493689d685970c2c02490ef24c64f944eb82ca861745e40eb413980be05ac1908139026605144518237023e0c9c15d413380f204f4705405f82d60c8402f8132846f01e40e1413380f20aec09c87c7013a051497c89df01c204cc72c409d80f21a7a02fc16b006a01e417c8165046e4f243e3907b01ae0c2c02f86a709de277404e80d300de11c408481c280bf05ac3698165046e41ec0b5803500f20be41ff801900be1654167405f89a606bc0c9806f067a41d402f43ff87fe006211bc32100f204f470581450f72037c492413980f208dc728814502710aee15d840a881f09a40cd440d813e025c81743df883a19ba0c8c58f0c5a18940c8821c851f0a3c71343ab9cba071a1d3c1c722b2510a1bcc37912a10e0e2cf802f201d0dd61ba89ae8613088c16cc37512c50ac6461802f0b3d0a4615881750522023c16c81b9018e456472e83110cce177c0cd87e5059d0ac60ba839485231b2c0a886cd02d906062998180847f3d041778f4c83f744fc3cd400d801a43a414841a984ce3e3a0d1d19128ce02d2067d09d005e3ec202ed1630bc901661d5805c80ab05940b3404f899645aa021c7bf1e9500be2a28593081e00bc0e6904d057d00be2a3840f06de15142a085430b22164c28780431ee63ebc79980390a7a1c5c303804f22e60ac471e8eb10df2016478a802e809f103c2a080430a863ebc2a3836f0a8a3dcc01c853d0e2e181c79985910b2610347c381d500c24794067910d0889010e20785470a8a150c2c885930086015480491470d8208ac027843d034606a40ea841907061c5c2b3938283531a447aa41a39ea607541ef404f8b2201548a3822b0a8e103c1b785450b26143c296917320b6471c1d3804f047e42140d140558086151c207836f0a8a164c287852d00aa45cc15891c7074e42140d481fb00b23acc3138e8883f738941848f3080b3016471f83091f3d06a67948f7500b23a8a02ac54706de15142a085430b26015439087190832075421c8f4080ab15142c980cf03aa01542098e2480ab447c7198f8900aa158c0d440cf9e4a447c7a240438a8e103c1b785450a82150c2c885930a1e14b413181fb03ae45cc0c087170c0e116422d826303f6060438d87a10e2e1e9430380cf23ca3d9c7c480590c1e1e4c89d8ea504ee39a41dd874b0085033e7958f350be2183c7488277019e459a22cc50f22e640248a386c10456116479b86911e71116e11589310ad111668f28f8d0d223e2a222c22b228e3eb221ecf2508260754712443980724b5429e8f5303f63eba20cc36f074e14f41ef441787c2429a165d08d20ba0fa215fc2bf1ede38b41658f66857f105c18482bf1f05105e71982a11c7110362068f7288273ca415f8f2a881f164c2c891c0881b3e1c15f8e3c881311dc21e83718a1e0dc4009905a8807064c20183e4880f12346544403a04a169c28e43f7a482210c30e43ef86e63c4c16143e3a40a4604711900287bf3e2c72082bf1eed0f6e2d480a28787460490286c8875711ec25c43a786de52bc01c8e2c86e314441a383b886730bf48d1416387fa0cf437583a3032601a40418327004a428404f8162864b0ecc28e42f585b6450216ac4cf06490aee2038247880605d416783ab0806023c1ff832105761b343148175048d0aee20183ff05ea023c19c82bb06e24cac16a42f584fe0eac17a862907850bd61d586cd08060ffc04783a705e904761c0811c848f091c17ac2f50335091e0d5824685eb06e417a890305b10f0e0b2830b03ce478c31886f68757100c01143a9882a09821d3c40302e90e6e841945286ff03d4a0d417382ce27cc577817306fe2b5c5558af116d604ac275839b15ce12a43e1924315c62b9406391590cce22f44788117064e) (ReplayFast.packedGroup 6 0x6fc187825d2516083c174841b0cee0b14467825d05be0ba4316819b00b202e40a440ff8522053c1a880fe83fb03ac0d79135057d067685980c7033900f60fe9460806f0de401b803c86e319b406a403d8b12163c1b8403b807a0d0401d88fb0a5e4dc419283e486f306d404640298a820f94257873500ce096c04680650a8251c42c78235005246fc09581b906f205fa1c5c47502550dde0028fd481a305d406883b304510dc60ba80d10a0217142cc435d847a246c1b281bf092d0d3e0ba80d10b925312007c54b001d0a3e1478f4c869b06fc19f8026857f0e9415f40c987be0322147c28f1e95080e2b7803481831484924401f844e075c00f8209025632cc5b58a62803f089c0eb80eb1966007c20382091362298c6268c0f15ca0a2406b88e91d59007e10481d7044e32cc0d08a631362080c97e91590fae0304474871314ae042c90d834d06ca007a1a6c1d7136203ac172838f1ca209e4572420383ae26c40d08667220a0a44478801f238e0b941c780190d2a391200fc1d7044e32cc6588c4d082a03ac00f8c9b0406229442e434b83e2092a03fc41b00fd0cce0cd901884eb09d412e928b05be02fc12543318646439414841cf8326073c0d7432985ca392a184c11501c10b460239198859f064c00181ae821b02040d740dda22e0d4a055c0ab23aa121c08640b39d0204ec75d40ab8ab202cc1c9833301ba02aa059c559072602ca160c559072601c2111c17d00fd0436111810c819329cc0648a26824f41a40938308854305d41f3426f857e0f540d7410d821a0b6202ec6850ae61a0432682c0803f054411e841505a21f0c9218b5d181e041499b801f0b3a2afc06b805d06ca047c43b8076845f44cc0e6832f04b501f66578cb10b762d72010c1250c9e008403e8f0c8437169c2ed41c9916a08f410d82cf0016002482d81c90a1e0d2c84182ca8437102484a41ff85ca3e520e5ccf7255233dc1ae82c682b7073c8c781ae823b08bc13740ad8ad600d2043c329010e113c2288efe810f0e2c77c4043810e010c31689b70069021e1bb80eb010e143c2a591730325021e82680eb06ee021c319811d00d202b4046408786ee03ac043811d839e064a043c5d30a3245ca021c0eb05562394026402b81d6010c196802b009a01041a7854f1d81010e043815b2266033c0758f9d06ea1e6402182a503ae1dcc08e415b810e03ac1558041069e153c0758ec0823b04341fe408786ea03ac00c8e38805715148c89069019e03ac71c8f831cda0dbc7cf8f9d03fe14e42b080870446072c015408780320b6201fc2ab057e012404682c9005e075409582a1047a0e3c1a6803f010e019423884750966106c2b6900f04360cc4312811d00fe0fa4132403f869a0afc155808d03aa0a840e9803d00760dc4253803f02b618b420285d8807f00ec1ff862d054a09ac5ad803f18190cc6095841b096602340ea81cd005e15b4807821b066201fc4984371857e00ec155808d03aa074c017814f06e2086c1ffc12707fb088c5ad4371829e0afc01d803d05560234017815b043718b4807415b82b6086a1a6c3fd06e9073e01688b5004e105411e823709720dc41a784770012073a016d089069600b41a6850f25b206ba1fec2bf071e26cc1f4c15701323dba1c7c23d046e1122198c62504b615a45db42c985ae099c7c142ab85920aaa150c38f1e950a66113862d07d204ac1fe829905ae3e0a14cc2bf05320a848998f4b011a0a8415f81cd03a63cc41b780390a7e0cc47d191250e421c647cc8f811cda051476b4331a30a180419843fd857e04ac7b3862d07ca00ec04380651ede114477d43e9857e08f447c83e50f2a11c20b2c1fd02c90c2e50a830a85df21ac1cc41a59e8e3cb478b8ed51f223e547c08fd1034901fe068836100fd08d611e84b324f216ac11a847085930b241778f7087bf031c0628bca85df0a847c242c985560b241778f6683bb063c01781dc839f08dc0cb800b039d0f2e1e5819f04fe000a0f0c1751ff5045611e8035070604520efc41505f1000e0ef800303c10f2e0ee81e104f240c21e2c23d28490e7601a8383291d0e563478eb4871f3d141508f40867750840c442ab9ede3e0c1558f9a800b1034002432b87be0012027c04f00090c762018004862b5304002416382c60012185c66f0009065e0cb800485f3466c00242d189520012167c49100090b2e20f80048577100400242b99112001214fc8bd00090a56405800485231f8400242838a060012125d4bf0009091e87a8004847f40bc002423d89d6001211bc4c90009089e365800483fb13b400241d78da200120dcc6cf000906d61fe80048343141c002419b899a00120bac4cb000905be247800482db14ec0fe416ba22a3c4c12d410f8ade043a0b2c317056100a600284cb0ad600a20a7c6df0009052600284eb21ea41344d14131800a13ac8228130827b05140e14139800a13ac266866f00da12e2099ca610b7229a2098c10908e504a682e825a80bf017c0248bfa81d7142c00240e1871e001206fc0391f89017e0f3830f05fe089c024805f012a474c11687770a521b52026c04d0009024e3ba8004811f0014275816e80bf2b24024c16b000b001404740358b3e00bc2cb4023891a10aa002c023000a00d41488314801b08fc7a5400582ea001418a8022800b05440b68035072a)) (q (ReplayFast.packedGroup 6 0x1cc0a282d1088501ce0d093370c6a0282026c0eb0012013415f802f0c7218b4039826f024d01ce0d0841501d6009c024834907ba050c4ce406d803203ac3ec826705ae01b47c1406f83920862036c0eb00320124711809d020a263202ec2790011015e0758e7080ab3a3475d812f1d0100e601c8055025a39fa02ac0391d1501463368124807f00440b18318806f1654004402d81d609ea00ac10b0cce114c14f812a802703ac7cd4003801218cc001400983ae00dc00f80150026023407582fd0012073c830803f059200b40f883310255002600a8013011a002416e4037802a004c04682dd006e002600480eb039e056c15f904d00de18e40f240378026023400a801f01d6073c830803f04de0d2a009c01300aa066c56b805706ca00dc0288bbe806f00dc02a801315ae015c31582dd00ba01b41638fa908c60bac09c879080db2b5c00a805d0386051c16e803701d618e41af824302262b2202ec03700aa2b5c009805701d611b431c8faa80af0b741878f1300ae1d440cc879107dd015e78982dd044e0b1c7d4857906f500de56b803700a30bf4564403780ae01b415982dd002600dc028846500ba066c1b1823d061e00540758bbf00b21aa40df858f03260d0ca29818880db017416e830f216a2b2202ec05700260b7401b805106c6066c11e830f002a0dcc2318677056a01740368059010e051c05d81c3001610a2036c19b05ba03ac17082ed177e097409e86210ab220640fc82d880bb08f402a819b05ba03ac9e480d320ba04e412a8191037e18fc2a5836880af0b74009803700a20c3c02a805706e6118c7d482e905d604e412b405785ba004c01b8051047a0c3c00a819b05860b1c0f782eb08ca081c44a40519e2640e48ce81ee806f004c16e822700e60d9c03a836502d62b5c187805d058d004e01b812b002a015416e80eb00262b5c15f81af061e18e4316862500a201b443c8057036e01dc8b79367074101b69e48047068a02aa02bc2dd00aa005401b8ad7061e03ac00981af0c721894028887903860b740bd80fd03da14ac1d040518ea20f840288ebd04e9004e02a8ff903360b7456b830f002618e4312825d25ee0b7c5df401380aa00dc56b8b0f02463fe400a82dd044e03ac47d8429010a004c02b85f50bee18ac1dc83f50342066c21a821c80af015458781231ff20b7456b87911f5100de0758057035e00dc1d14057847a01540cd82dd0c7216242c7862d0c4a06fc03f84b908e2053c028904b025100de02a823d002a0b741138ff900ae010405a842922e2143c10080370f2202e201bc2dd061e01547fc862b04ae0ba405c401580aa0b74075801502b201b40468ff902e600dc06c803b074610a419f87ae81b30234258806906c61cd40be824680db0b7400a8159047a066c07580d900da246c9498193069a0cfc10a863f06c2060c56b406d82b203ac02a80d9047a0b7400a819b0b12163c3168625037e01fc25c806d057e0d0407f407f896601fa07fc159047a03ac1ee82ee81b30b74116801502b203ac06c862d0c4a043c0fe82bf0ada03fa06cc0eb01b20a3a036c23d05ba01b41c8825b0292112a0b9c159002a01540cd82dd011a2c3c7fc8173096201a41938bbf048e0b6c16f81f282e70234354823d0836078402a80eb08e200ec46793f082b301540958227045d03660b9895081730b747d48ad6802b068416e83711222066c05c801501b22b22022c33d02f6416c07887b6802b005403983710c560b7403a879105ba1b8c56b4015801203ac31980b907ca066c1f383b30c5618e40d7808d00ca10a419e8045002a0a541158bfa802b0dc416e800901d606bc214879107ca023419f833d002a08b40ac814726f1011603282dd0bba50840bb804515ad02e6075863903360b7411680b9028a0da48e683d1044606bc046833d0e4e0ab45644223867603ac31c80b906d20f4416e862b06e2066c03a8791044622e40138ad7061e0aa41f14223867603ac31c80b906d200541e882dd03360cf41b2833f06ce0d3411183dd2146495c0c4433b81d618e405c836907a20b740cd83711222009439a81af06da0cf419f835d206e40e419d436d833622e420e836c86e301540cd80eb1ff218cc31c81af00da01bc84683e685f7066c06c42dd80aa0b7202bc237082a015a17bcbc3062229aa177c14315ad0b7611381d705f5032e49d80cb01b50a5e06580c712f108be4f98b6b15e108ae16e824a844b12dc25983dd2922011c216400d870a00320dcc083010200920bfc41500320b94139838f022a39120b8c311003d05b61d783f2828705d48b583e7119e0bdc33f9278826b0e042e685c702d903b620a8227003603b408b85f3144a08941e64125890e3e8a057c01f195d02b637e80ae810f11a481c4039827604d473c402180720de40dc80ad024a02340e681d32266105c197822f02560de4056838305ae021c42d817f072e00841f6837105de09aca6f8f94824b02341bc802f039a105c0924039882e02341bc802f039a00e4092d00f058d00e609582d7011a0de40e681d3226604940c28f031dfa3bc47708eeb052e00e429f8f0502861c8438c81711f324b547848e5b03ea0f6454e4143a3ca050c115881486fb3c0c77e8ef11dc23bac745837d016d0de607582aa86a3010c01542678256099c00f4011878e04b400841498ae2) (ReplayFast.packedGroup 6 0x66c01b822700c60ecc30480d902fa060ca1440618342001c00480410102020c226803701d60e8c04c8471062a11d419584b3083601a419380ef0aae15cc2bd836f01421c74030830d0ea61c942b491e48143001c01b860b1f2e3aa47a48f2f023a39aa04cc1a1000e00dc07583a300120204041819b01320cfc0508117119e43b40c18327009e0344310857e814306840038009041200dc1bf828b03b10266003803701d60e8c004808300d20a4487693fa81170684003800900820204041820903ae066c11380eb05fe01d4045812702be03d4079811704c20c6c11080590c42010c57c83931ba9022e0d0804100ea0bfc00380090102020c104819b006e089c0758001030e062c04583ad096600ac1d1809906aa11b42ee86490252016418080a101aa3b0a050c1d709ca1e2c3ea86e907f623a44c6402b8342066c003800901060204000808b0966061c03a82ff0726451415b802b23aa0164076815c8057068405e88f7222e00aa03ac1a1000e00240408083033601d400081870316022c259927921ce4f9c04cc4b3000e021c04c80bd011902660d0819b000e00dc0f580990036210493885ab01b1026617f870110c6092a045c1a11536156a03ac1a105fe001c00480810106066c093815f00361074195826106c60884938813480df075c1139443038e0a5c72e4069844e0d4c86c815a808f17740c44043800e1aa4480887c8083001c01b800901d60b3a015c007006e089c07580d9054227d48a2402783ae089c4dd8b67243a3332006c1d71339001e0eb80470032089c0068007005632f431681a1000e00ac1048319189e2dac09582e5001a0284055802700de007c06383111cba456411c8bbb0bbe199c052810f00fe03fc1a8847903c21c12006c007041200ac18c806f044e003406c85df197a3974063801e801b00ac02080eb0056010c2e7820900de001c0a180e10a2a01a400685d720ba084c1328e96808301bc00480eb245a0104167406f800e0c8402e820900560f5c18c82630c16011c00c93e10175018e0d080eb047651c2008c1d717f5001e113806f0022011c024860b000e018ca1587c31fa64cec057406380de004404c80490846333462b8027008e00641048049001203ac00f93e1018e0bdc1318e5d00c60c3c0d585df0bba23344598e40800f001c104804900ea2d9c666822d05ee007a03ac04900ea0bfc17e8b3a80eb195c003806f0022011c024860b015e006404c80eb2676031c38687110ece3f5c381861f01c616cc05283e50762092a003c06f0022011c00c80990c16055c00f933b27c2031c188870d0e22397411c8fd70eaa05a40b5826d0cae480439b861f05e21e7c3c980750116001a0abc0470092329c666815700ea0bfc1de8b6882d701246528b6705fe01d20b4c0470032012421180eb28563294053815700ea07dc0a58e66810b0274042403b836a00ea0b2c237144901b6187806c80fb007c03e415b81d6068a03bc4b500ed056602e820e81df05d4114402f805e03ba0a7c0372375052600491a082870e8c155413f844e059209ec237086504b6251800882530e1c0154127813a209a092c1b50a5d044e9eb8008820f08dc94c40ffa4e6002207ec0090b310366075863e8177007c67740b980120a1a03dc07b001102ae2c880088143162c004409d84fe002204ac5cf001209fc852408d8b9e091a043c23708810216075816880ef129c1544075805603ac1dd82b907d101be104804900560c640238019001203ac5368a3905fa01bc5118a4d051a126c0398a0d09460fa45304073a43a007a037c209009200ac18c80991472009c5268063841200240d5830f094a19ec03687a704ce105c71a401180560124104800906020b340318319004e29b4535830500222934511812b147201b60d582fd0cf60a3430a8a77119d018e0048049060e316406681ab005632f466682cd060248043e4870900c6042c33d8c1a80c701240158cbd0132011c00c8009027e03e460d82fd00c5011e03680470092089c4de406d80920136104893a808f00ac024804d008e05c44bc404780122674023809505b10136015804902e225e411682d9008f00244dd89b3133a0bcc90081070f8500ae075806d0256099c16b8f8300560134075806d02560b5c03a80eb043203ac14c82aa805701b409582d704ce03ac113804d0012010c023807300de0aac01586250c72074c0e681451ed2111c8c281a480df03ac013806e80e7099c07582111c69011e023806d01d6010c09582d7044e013421b807704ce500428784350a8a01cc0de8f8f03fe1a347c940739c920ca43468e44808f01b4021812b05ae0134039804701d6010c09582d700ef00ac03ac4b11c7101ce075804905f204140a2832d181901b6075838f00da077c0c98283028a01ca036c06d082a01d4023c145008e065a03ac06d071e03ac0e7806d001200bc03982ca80db0684075819b082a22e41c78027009201b403a834706920f740a188de80eb03ac0ef8193028a078a036c0eb00ed01360d0819b01d601e40368415117201d402680778712173c1e7831c809b068403c801900da013401380750336105445c83b30092002403b802f20c2028445b899c80ef06840758415001203841a3834907ba050c99b83ca80eb01e407581cf00f201b400c804d03361054004802f0596))) (q (q (ReplayFast.packedGroup 6 0xc49be401b8412007c000809d03ae0c4490e8a0c801b002c000809d03ae089c08080031979002e00f800100ba02740eb80271785000e00086330096001c37582408003003400087c70342082400184150002003418a9105087e04e2001c001001a066c00382270f8e000c020800b06c60e4c031927916fa03ac00380371d81002e0d08007001a00043e38037044e03ac10094211d81000e00680390342003402780010f8e012c0038037044e002407580030c4217dc12a830b008e006c2d0819308e6020c20e827d005e063c12f80548007001c01b80eb01b2002c02180030325010e003800b06c600dc06c800d009e0004113839300864ac4884868300ab001c01b8188808706840cd838100864d7a027c007006e23444a180d88003003400080398412035a011c2fd2319006e00383b70011002e003803701d60e8c0ad81ae8003003402580090356000404f801b0016009200dc009022e0a4c97d4001801a012c000801b0412034a000c1a1001206ac187804b0336001c01b80eb001600940f682590c4217dc01183a3005e000425c846908ca49a2017c007006e07640044023801a025c075804f000e00dc004802f23aa0762005c007006e0024075800b0106064c83781da801b0684025819b000e00dc00480eb0046003401c830f03563b9c17482ed03da12e454d807711f6009201cc02300f600e4310800d008e089c2d08060808f06840cd807f079100be0d0819b000e0d0c20a83c8801b0684259802f0096082401180390bea12dc0cd80471082048423980a106ae188413e801f0412075c02a800d018e040a02ac007006e3ae2017c1a1096e12cc01180390bea18840cd8007006e089c004806d061e06ac77382f505d207b402c81630bba15941b0802f119e072a025c007006e002407583650219011e0038037004600240b18911045a12cc01c862101d6011c02581930746091c04181b9028a01543d580f708da0182034c4e702a90186003803701d63eaa02ac007001203ac01b81930106089c2ee81d9033e16840c4404b800e00dc004915706820cfc17d819f03b1011e48884b703ae094c126842f17f500e601181d7000e00dc00480d901fe096c0d6804707a600e448882fb17f500e60d085a7096e08240cd803910820282023c0090046096c0758007006e03640258193038a020c1d181ad00f6066c0318055028a052c0ef827505c60b9c1538469008d01560d08007001203ac01b804b0326020c07f807b0412089c3e7838d03720bec958841d0d0604c4199404b834201ec0cd854b037e085401c84b9082a106c1a9934702b2012c16d824a807300241e9821b005702a402f4023803e01540758007006e00ac93e80390bbe0364104819b00c2077c03480632212008c75c4069805601840ef8055000e002407580370326020c93e80390bbe036410483d3052a17749f2806900e9018602a8007001203ac01b802b0326020c93e81d10072177c06c819b028a01840318069076a0bec9f240618342082402a8007001203ac01b802b0326020c01c85df01b2066c030828300de248408492710972357c075819d1bc501be0158007006e00e42ef80d900aa01840a280eb24fa07442ae806f0a9a02249bf80a2811301540758007006e00ac93e80390bbe0364104807581763ae2037c5db04360f6a030d2b1221215243c74055800e03ac01b802b03260e8c03a846d1f5500ae0d080390bbe001c01b80d90a960824030808900aa066c075808b042a00ac1c9806f0972105420d934728a60a542ac90b31d6901be2a583d324e2086c0f4818c8057068401c85df000e00dc06c854b04120184044821500aa089c00480eb035e02d4191806f062a0a44815802b21d9022e0d080390bbe001c01b80d90a960824030808900aa03ac1b188fb011612cc8a283d301ba0a540b2408b8342001c01b851b0072177c06c854b04120184044839b1d71022600380eb037e2be41b18d5a80c3075c11380d50bda036a02ac1a1000e00dc01c85df01b2152c10481d7033603ac0a2804b028e0154030806f06a60f3c11d83631236508404c84750cce022414b9443219502260eb822701d60e9c74b406f8342152c0cd8007067a105404440618342001c01b80d90a96066c0a7821f07520d4a02ac0610056010201cc00700120104040808b00aa00e4877806f00c20a52037c1a10002066c1128a9b09720c9c20a91d480c3001c01b80eb00dd00e6020800900aa022c00380810106082401b80eb00720184037d28d1d8101860eb8007006e077c14b80232886177414e82a3286e3d8201cc0eb000e49f403081450071018611380ab0c1214442d585ad033e028c17d40398342001c01b80eb074649f40cd8227016600e43048465252d01560d0808b000e002402080830412066c01b806106c60e4c034806f028a02fc0ef809b01a20364884802320d6119402a40d1834201bc0458041000e01841b1839303ae08240a281df0336089c5c486090a224a5c32e8465004603441d5944281a33a1474c812f1cf5008e0eb8297042e510c011406f83420104003806106c6022c104819b044e002403786090d5616ac2d68a9b014606e2037c0eb00de3d4205dc1b32562075c259821b0e82041c14b82172886123432b8f5c815703ac75940a1844e04842d0927880d3068400380090106) (ReplayFast.packedGroup 6 0x5602480368023012401b86a7009201fc0248c4d0092027c00a87110e061c347eb809b02a2035c02b820b177200fc01180eb017a018403c80190576022400884870255008e64d85b9098e2b943568c0f030e194c011409f86062ee200ac09b02a2035c024805725da04ac4bd80a70022082c0a9897b014e028433e80eb01ae027c2468eb71d6200542dc8cd2813f035c7568f9d0b7202ea008c67d12f60c4c05e80eb069e01ec2ba81af002211d4286814280ff009c6264057809232c201cc33d023217cc023814500fe091a014c0290071011602a802900ad00e601c809f0089030e06b8088817f1a9c01b407180e20e2a023c19b0d560ecc023400386ca019415f4001800600040bf40bb8192000a010c001004102de0008202816b000408a40b380020e7201ac001006902c600081328157491400140a98002068415840198032000a053c001228d028e00083ea81430004765409f8002039204ece510005026e00081a1084d02661228002812f000405b409580024542049c1a110ed02360d088f081170684420408995ba000a042d0e90005020e3d9800280ff000426a407b83424e3203bd32b000501d600091ec80e70004885406f9fd6000a031d0e100050186073800280bb031c001405b814e000a02cc0e90005015600085d880a3000462a404f800232e2026c00114d1012e0008276808f068425c404580022d92021c001050901061358002807f09a4001403980020a9201bc0010da900c60818002805316f4061401f817a00aa001c0010732007c02489b10bc6000c3ec80eb090e01448df8f9e800701244d8804d0002068400f84e50732178c0018375075e01243528141246e016c3e987d502161ba40b68355062a11c44d984110985007e02489bd003e1f640148209006100a600183750f8600a441140319276050400189b1003e1f641ba89bb098e1a8c1d78fd306d600044d98003003e1f641ba89bb098e0e642dc89b125da0b3401886b2803f000400183751376131c1cc85b9006e26cc24983370d5a1f0c7e980390bb2007a01cc6a7041224ec4708027133900de4d88415041224ec01b92ff007202c4128899c80730004001837507324cdc02f881712f100de000800306ea26ec26383990b7226c441180318f961d6492080a5266e2632017c001016e0a147ac4029931a0004104893b005226cc00183751376131c1cc85b90d4e4cdc082802f0e1a3f5c3568653133a22c410682ae805f24ec4ce941f1fd225e2014c00100060dd44dd84c7073216e435383370d5a26344ce87c31fd23f4ca0f8978804f3fa402f401f81d63e7200dc247064a08fa00bc1b50102052401480fc801f000420a838f061100360d083470d4e1054629838f03c20f741d981af266e0fe44788044801700041c14009800202f499b82d500be03c40608602800b06841cd87f70285000e00080490daa0684000800307320c4c002827305620b940094005800a000c02481b50012001c33e800d001600444bd86a7001e0ed417d898c801f06840ba85d7054212e420d800e80230684000867d001a05d40da897b0d4e451454d85d7054204942ad9012801b047c9e2400b800600140058117064d002e00081a1000600140ba897b0d4e08d454d8326800f19f40038fbd278a4232004c8291319001e4bd80d704aa0e7c0da833f05760ddc18e400580021f64001804906260e644d88007001206d419e80052682190c0a185750079001600087d9000601241cc83131362002400382091276044424386eb067a001400580930372048c1bb81cd03a60754488837c80170c4c78984610cf62632004c001034209cc15882d7078606a2003c1a10002000c02489b313760cdc00287d9131a0a3417e800701f24e84a1b84a5084d001e02482091276131407d82cd0e1d00160248950800701244ce4001800204ac0eb8227000633345b5820914d5000e002809d000204ac0eb8007006e089c07580030b9e0254104812905fe02f49b8812d1176021404690d705822632001c003000204ac0eb82270412002c4de8a6d26521c343b38c1b001203e4082801719790026002800903ae089c2ce8c58801700141048003000204ac0eb800928122dac3e98a6114723f5c263800b0b66044c0a2859d1499002e002809d000e00dc00486ad0ca606c2002c0010256075c1138011000204ac243800303ae001c01b8227001203ac0058209001a333453682f324c24ca40628111194e1c347eb9201197a0cf43758193074611840dc80051d15003600580730005002e000812b03ae089c0054003800204ac0eb82270006002e4de82090299000e00582090005002e00580010256075c1138487001a00465b48b6b04122832006c05d0002075c0038037044e0024305800d0d0a08147af8fb904da1cdc38c8011030e0604790400d83760022005c01f041207d4000812b03ae001c01b82270012000c0058a6b14da040c179803e8017031c000812b03ae001c01b822700121984666905705e64cac3868ca71fae058c19a4003800204ac0eb8227178a2dac511400183ae089c000809d00ba007c0058209001a288ca168b2712f2033499d932b0e1a2edc7eb800324022eea006c209003e000402e809d04c6075c113800d05b2032c0bc89bc801b000411381d70412002c00f809d003629b45b4800d09ce)) (q (ReplayFast.packedGroup 5 0x140329171006a45f4a1b867d1d7900d60e682bd0356070404b8f60800b0c4c19c828d05fa05d401a8bbf0cf6014c16281c526da19d433e9039000a0d6a01ac081002100ce17e90a703f6019c33d4029800e082451c402781d63b5a00ec1b525ad00560208a0c8023001c0b389f28017001c01a85710016033c00c82e5006e00bc09f9339007a44cc06b8a23082e0614118400d803200ba003c00702560544243800d0ea2004402e800f81d63ab2006c12b0222121c0758f04800f00540248007001a04f41d680510022017433e897b053e0a442ef810b06aa01a2006c007009203ac006804f002201742468eac801b0054003815101ae00344bd824f0672012a006c04900a1001e00a800d01d6001c172800e800f00440248007004e0154019848d1f3a00a400e403399762d7c03b8c9c804f066c00886a700ba07d401c86c100661444053808b00be009c0ca836f008a3ab475b848d0d26037c75785451d4501160a893c9282e0924038836502bd00e602486a702a225ec01c80d720f64f24a0b816f0272118c43c906d00563fe201cc01100ba3ab42468c4e800f0044024805d000e02f415d88ed006632dc0b781611d5a018c2468bba8067004402e81510066035c04a8ead1d6e19741ca40338dda017a003c01100ba054401985df007202145af848d1d5a001c5a44039802201740a88b67197601042468ead04923d2a019c97b18ae25ec0198041169100ce4bd8c4f12f6004402e8151091a195c7568fa11e963e7c06b907b282e01cc05c83c524060f0486f400f80220174756835902c202a2006c015001a000409e80110d4e0174007834501d600e47568033235a1a7475a403982a241ec82e806b011d00ce756813b1cf9003e00a800d0002105409e8423010e077c0a281050022012402e80eb00ea030493d83b91c9e3ac4751809100660efc29b831f194a1d1c2dd80ac801b04f41da800d067a04642f9814502f6041412381a70119003620a800f016a003200ec01d194900be0758e38802709cc0094023851a22c4189867d03d2233c162401180920044057400d81d60032008c0230022015c5ae8c9b0082490c02d806f008a1f0c3e582d3028a3f4c381875900b20a6c03c849f27b6070a011c011004600bc20a8039000100be011812b181e015c008807d16ba0bf40829337014a00bc3299231189900be17986af01061f0c1699388804700445ae804100ae0bcc03e8151080e32a490086570f862b943b5802f004604ac271811108be31341408c0e8047008c607402f81ae010c105802f00e63a7a011cae5004632cc1448c4c80472b94353806d189900460248011015d) (q (ReplayFast.packedGroup 4 0x3c4f981630415002600380050002002c0da800913e6003405e801f018500360058001000a0024017833d0036051409b80268013001c531833d0dd606d41bb86650076003c7c1820b07e20c5c4888f9f00f60094004801680170b9400c8007009a004c017813f065e082c0074001800e0134002800d05ca00040058012801b001c353804d000a00c400692ff05fe098c008803f1446017c08d81e7062e4c44015810525c6061c29588d50145003600380050062298c0038a6b14c2131c05886a7009a0264511805f062e4c4499b80a50e020fdc2c089f3010209c40d69360800b001c014800504120c642468a6b14c202c432b84c50c3e1f243b489f300420a3453b800d1fde10c409584a1015628340118036801b001c1048021009a29ac00283190cae02c430f87cb13e61c0c01482fd01f204dc125859d014a005402c4005800e082451c8007041227cc0028021051a4484a10801f017a2f34026800d036a0aec01b809b069d001610480050041005600380148043001c526400d800e0c642468019002602dca3c802f0042429c0594005800e082418c848d000a003400382090632123400281b5006e0ce40088035006651b201ad07f0356010c04e4033867207748be84ab0466011a002c28d179a0bf40ba80eb017e00dc19c83130066) (ReplayFast.packedGroup 1 0x248209006e0014000800b036a0cf40038487025604f40ef83b502f6000c049802c800f001c002800100160cf4004801d06ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32074 : (runProg 6 (evenMask 217) (s32074,get4 s32074 0) p32074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h28 h40 h60 h64 h72 h76 h78 h80 h103 h108 h124 h126 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4190 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1116,(R Z5204 u20 20),Z1116,Z1116⟩,⟨Z2070,(R (R Z5592 u26 26) u27 27),Z2070,Z2070⟩,⟨Z2835,Z6704,Z2835,Z2835⟩⟩,⟨⟨Z177,Z4397,Z177,Z177⟩,⟨Z1242,(R Z5286 u103 103),Z1242,Z1242⟩,⟨(R u60 Z2248 60),(R (R Z5700 u27 27) u126 126),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3046 u124 124),Z7049,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4616 u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1553,(R Z5385 u20 20),Z1553,Z1553⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5838,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3393,(R Z7362 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4820 u72 72),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1828,Z5493,Z1828,Z1828⟩,⟨Z2628,(R Z6264 u40 40),Z2628,Z2628⟩,⟨Z3760,Z7761,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4224 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,(R Z5223 u27 27),Z1143,Z1143⟩,⟨Z2133,(R Z5620 u26 26),Z2133,Z2133⟩,⟨(R u128 Z2868 128),(R Z6799 u108 108),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4466 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R Z5308 u126 126),Z1350,Z1350⟩,⟨(R u45 Z2306 45),(R Z5720 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7116,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4704 u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5417 u20 20) u126 126),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2515 113),Z5980,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7550 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z936,(R (R (R Z4841 u27 27) u72 72) u103 103),Z936,Z936⟩,⟨Z1863,(R Z5520 u26 26),Z1863,Z1863⟩,⟨(R Z2680 u124 124),(R Z6420 u40 40),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3813,(R (R Z7800 u40 40) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4276 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,(R Z5240 u26 26),Z1173,Z1173⟩,⟨(R Z2183 u108 108),(R Z5646 u26 26),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2893,(R Z6860 u40 40),Z2893,Z2893⟩⟩,⟨⟨Z300,(R Z4520 u32 32),Z300,Z300⟩,⟨(R Z1407 u92 92),(R Z5334 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2332 45),(R Z5739 u32 32),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3242 128),Z7160,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4777 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1751,(R (R Z5435 u26 26) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R Z6072 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R Z7644 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z988,(R (R Z4868 u72 72) u103 103),Z988,Z988⟩,⟨(R Z1945 u40 40),(R Z5538 u32 32),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2754,(R Z6544 u108 108),Z2754,Z2754⟩,⟨Z3868,Z7835,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4340 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R Z5259 u32 32),Z1200,Z1200⟩,⟨Z2214,(R Z5675 u27 27),Z2214,Z2214⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6974 u40 40),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z365,(R Z4551 u32 32),Z365,Z365⟩,⟨(R u93 Z1488 93),(R (R Z5362 u20 20) u27 27),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R Z5805 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3321,(R Z7313 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4801 u27 27) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1791,(R Z5458 u32 32),Z1791,Z1791⟩,⟨(R u49 Z2587 49),(R Z6144 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3684,Z7676,Z3684,Z3684⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4893 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1971,Z5568,Z1971,Z1971⟩,⟨Z2789,(R Z6616 u40 40),Z2789,Z2789⟩,(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4200,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1120,(R Z5209 u26 26),Z1120,Z1120⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5597 u26 26) u27 27),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),(R Z6740 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z190 u72 72),Z4408,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,(R Z5291 u103 103),Z1254,Z1254⟩,⟨(R u60 Z2254 60),(R (R Z5707 u27 27) u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3050 u124 124),(R Z7060 u40 40),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4643 u103 103) u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1580 93),(R (R (R Z5395 u20 20) u103 103) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2476 80),(R Z5848 u126 126),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3434,(R Z7378 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z921,(R Z4825 u72 72),Z921,Z921⟩,⟨Z1838,(R Z5501 u126 126),Z1838,Z1838⟩,⟨Z2660,Z6284,Z2660,Z2660⟩,⟨Z3764,(R Z7772 u40 40),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4235,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1147,(R Z5227 u103 103),Z1147,Z1147⟩,⟨Z2151,(R (R Z5625 u26 26) u103 103),Z2151,Z2151⟩,⟨(R u128 Z2874 128),(R Z6822 u108 108),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4476 u27 27),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1355 u92 92),(R (R Z5315 u20 20) u27 27),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5725 u32 32) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7141,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4716 u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6000 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,(R Z7589 u40 40),Z3528,Z3528⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R (R Z4847 u27 27) u72 72) u126 126),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z1869 u108 108),(R Z5525 u27 27),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3821,(R Z7805 u40 40),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4294 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R (R Z5245 u26 26) u126 126),Z1184,Z1184⟩,⟨Z2187,(R (R Z5653 u27 27) u32 32),Z2187,Z2187⟩,⟨(R u113 Z2928 113),(R Z6866 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z310,(R Z4527 u32 32),Z310,Z310⟩,⟨(R Z1411 u92 92),(R (R (R Z5341 u20 20) u26 26) u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z5748 u32 32) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R Z7181 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4782 u72 72) u126 126),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1756,(R (R Z5443 u27 27) u32 32),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6084,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,Z7656,Z3639,Z3639⟩⟩,⟨⟨Z1021,(R (R Z4877 u72 72) u103 103),Z1021,Z1021⟩,⟨(R Z1950 u40 40),Z5544,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2770,Z6564,Z2770,Z2770⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4364 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1211,(R Z5264 u32 32),Z1211,Z1211⟩,⟨Z2232,(R (R Z5682 u27 27) u103 103),Z2232,Z2232⟩,⟨(R u60 Z3000 60),(R Z7001 u40 40),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4564,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u93 Z1493 93),(R (R Z5367 u20 20) u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),(R Z5812 u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,(R Z7324 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z813 80),(R Z4806 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1811,(R Z5463 u32 32),Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z6160,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3710,(R Z7734 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4899 u72 72) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z5573,Z1975,Z1975⟩,⟨Z2801,(R Z6636 u108 108),Z2801,Z2801⟩,(R (R Z4008 u32 32) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4210 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,(R Z5214 u103 103),Z1131,Z1131⟩,⟨Z2083,(R (R Z5601 u26 26) u32 32),Z2083,Z2083⟩,⟨Z2847,(R Z6756 u40 40),Z2847,Z2847⟩⟩,⟨⟨Z194,(R (R Z4427 u26 26) u32 32),Z194,Z194⟩,⟨(R u93 Z1287 93),(R Z5296 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2260 12),(R Z5711 u32 32),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7099 u40 40),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4656,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1591 93),(R Z5399 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z5859,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R Z7505 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z925,(R (R Z4831 u26 26) u72 72),Z925,Z925⟩,⟨Z1847,(R (R Z5509 u26 26) u27 27),Z1847,Z1847⟩,⟨Z2667,Z6364,Z2667,Z2667⟩,⟨Z3771,(R Z7778 u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4246 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,Z5231,Z1155,Z1155⟩,⟨Z2159,(R (R Z5631 u26 26) u103 103),Z2159,Z2159⟩,⟨(R u128 Z2880 128),Z6842,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4494 u27 27),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1359 u92 92),(R Z5320 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),(R (R (R Z5730 u32 32) u103 103) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R Z7147 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4732 u126 126),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6012,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,(R (R Z7605 u40 40) u108 108),Z3540,Z3540⟩⟩,⟨⟨Z970,(R (R (R Z4851 u32 32) u72 72) u103 103),Z970,Z970⟩,⟨(R u45 Z1886 45),(R (R Z5530 u27 27) u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2731,(R Z6464 u40 40),Z2731,Z2731⟩,⟨Z3829,(R Z7810 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4310 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1191,(R (R Z5250 u27 27) u103 103),Z1191,Z1191⟩,⟨Z2198,(R (R Z5657 u27 27) u32 32),Z2198,Z2198⟩,⟨Z2942,(R Z6894 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z347 u72 72),(R Z4535 u32 32),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1471 29),(R (R Z5348 u20 20) u26 26),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5788 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3310 128),Z7233,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z724,(R (R (R Z4788 u20 20) u32 32) u72 72),Z724,Z724⟩,⟨Z1762,(R Z5449 u27 27),Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6108,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R Z7663 u40 40),Z3649,Z3649⟩⟩,⟨⟨Z1028,(R (R Z4882 u72 72) u103 103),Z1028,Z1028⟩,⟨Z1957,(R Z5557 u126 126),Z1957,Z1957⟩,⟨Z2779,Z6580,Z2779,Z2779⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4376 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1228,Z5276,Z1228,Z1228⟩,⟨(R Z2237 u108 108),(R Z5688 u27 27),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3025 u27 27),(R Z7011 u40 40),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4584 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R (R Z5372 u20 20) u32 32),Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R (R Z5821 u103 103) u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,(R Z7336 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4811 u72 72) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5480,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z6204 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3724,(R Z7742 u40 40),Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5195 u20 20) u26 26),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1996,(R Z5579 u126 126),Z1996,Z1996⟩,⟨Z2810,Z6656,Z2810,Z2810⟩,(R (R Z4020 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1138,Z5218,Z1138,Z1138⟩,⟨(R u109 Z2116 109),(R (R (R Z5606 u26 26) u32 32) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6770,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4446 u26 26),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5302,Z1304,Z1304⟩,⟨(R u45 Z2298 45),(R Z5716 u32 32),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3066 60),(R Z7111 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z555,(R Z4688 u126 126),Z555,Z555⟩,⟨(R u93 Z1595 93),(R (R Z5406 u20 20) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z5956,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7537,Z3489,Z3489⟩⟩,⟨⟨Z929,(R (R (R Z4836 u26 26) u72 72) u126 126),Z929,Z929⟩,⟨Z1854,(R Z5515 u26 26),Z1854,Z1854⟩,⟨(R Z2676 u124 124),Z6388,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3794,Z7789,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1169,(R (R Z5236 u26 26) u32 32),Z1169,Z1169⟩,⟨Z2171,(R Z5639 u26 26),Z2171,Z2171⟩,⟨(R u128 Z2884 128),(R (R Z6856 u40 40) u108 108),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4514 u32 32),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1403,(R (R Z5329 u20 20) u32 32),Z1403,Z1403⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5734 u32 32),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3232 u64 64),(R Z7152 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4772 u27 27) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1735,(R (R Z5431 u26 26) u27 27),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6048,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3559,(R Z7610 u40 40),Z3559,Z3559⟩⟩,⟨⟨Z980,(R (R Z4855 u32 32) u72 72),Z980,Z980⟩,⟨(R Z1920 u103 103),(R (R Z5534 u32 32) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,Z6488,Z2748,Z2748⟩,⟨Z3856,(R Z7821 u108 108),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4327 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,(R Z5254 u27 27),Z1196,Z1196⟩,⟨Z2209,(R (R Z5662 u27 27) u32 32),Z2209,Z2209⟩,⟨Z2982,(R Z6924 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4546 u32 32) u126 126),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),(R (R Z5353 u20 20) u27 27),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2384 45),(R (R Z5794 u103 103) u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R Z7267 u40 40),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4797 u20 20) u72 72) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1773,(R Z5454 u32 32),Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z6132,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,(R Z7668 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4888 u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1966,(R Z5562 u103 103),Z1966,Z1966⟩,⟨(R Z2784 u126 126),Z6596,(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨Z141,Z4384,Z141,Z141⟩,⟨Z1234,Z5281,Z1234,Z1234⟩,⟨Z2241,(R Z5694 u27 27),Z2241,Z2241⟩,⟨Z3042,Z7037,Z3042,Z3042⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5380 u20 20) u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5831 u103 103),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3363,Z7353,Z3363,Z3363⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4815 u32 32) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,(R (R Z5486 u103 103) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6220,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3741,(R Z7746 u40 40),Z3741,Z3741⟩⟩,⟨⟨Z1107,(R (R Z5200 u20 20) u103 103),Z1107,Z1107⟩,⟨(R Z2002 u40 40),(R Z5586 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2822,Z6676,Z2822,Z2822⟩,(R Z4036 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4191 u20 20),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1117,(R (R Z5206 u20 20) u126 126),Z1117,Z1117⟩,⟨Z2073,(R (R Z5593 u26 26) u27 27),Z2073,Z2073⟩,⟨(R Z2836 u103 103),(R Z6723 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z183,Z4400,Z183,Z183⟩,⟨Z1245,(R Z5287 u103 103),Z1245,Z1245⟩,⟨(R u12 Z2249 12),(R Z5701 u27 27),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3047 u124 124),Z7055,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4620,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1567 29),(R (R Z5388 u20 20) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 Z2469 128),Z5842,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3395,(R Z7363 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z906 u20 20),(R Z4821 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1832,(R Z5497 u126 126),Z1832,Z1832⟩,⟨(R u60 Z2642 60),(R Z6268 u108 108),(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3761,(R (R Z7769 u40 40) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1144,(R Z5224 u32 32),Z1144,Z1144⟩,⟨Z2136,(R Z5621 u26 26),Z2136,Z2136⟩,⟨Z2869,Z6809,Z2869,Z2869⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4470 u27 27) u32 32),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1351,Z5309,Z1351,Z1351⟩,⟨(R u45 Z2312 45),(R Z5721 u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7129 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u76 76),Z4706,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5418 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z5984,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7559,Z3505,Z3505⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z4843 u27 27) u72 72),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R Z1865 u108 108),(R (R Z5521 u27 27) u32 32),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),(R Z6424 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3816,(R (R Z7801 u40 40) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4277 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1175,(R Z5241 u26 26),Z1175,Z1175⟩,⟨(R Z2184 u108 108),(R (R Z5648 u26 26) u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),(R Z6861 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z302,(R (R Z4522 u32 32) u103 103),Z302,Z302⟩,⟨(R Z1408 u92 92),(R Z5335 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2334 45),(R (R Z5741 u32 32) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3243 128),Z7161,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4778 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1752,(R Z5439 u26 26),Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R Z6073 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R Z7645 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1016,(R Z4871 u72 72),Z1016,Z1016⟩,⟨(R Z1946 u40 40),(R (R Z5540 u32 32) u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2757,Z6548,Z2757,Z2757⟩,⟨Z3873,Z7840,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4344,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R (R Z5260 u32 32) u103 103),Z1201,Z1201⟩,⟨Z2229,(R Z5676 u27 27),Z2229,Z2229⟩,⟨(R Z2997 u126 126),(R Z6975 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4556,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1489 93),(R (R Z5364 u20 20) u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z5806,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,Z7318,Z3325,Z3325⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4802 u32 32) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1799,(R Z5459 u32 32),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3688,Z7679,Z3688,Z3688⟩⟩,⟨⟨Z1042,(R Z4894 u72 72),Z1042,Z1042⟩,⟨Z1972,(R Z5570 u126 126),Z1972,Z1972⟩,⟨Z2795,(R Z6620 u40 40),Z2795,Z2795⟩,(R (R Z3998 u26 26) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4202 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z5210 u27 27),Z1121,Z1121⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5598 u26 26) u32 32),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2840,(R Z6741 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z191 u76 76),(R Z4416 u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5292,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u12 Z2257 12),(R Z5708 u32 32),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3051,(R Z7061 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z512,(R (R Z4644 u103 103) u126 126),Z512,Z512⟩,⟨(R u93 Z1581 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5852 u126 126),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3460,Z7390,Z3460,Z3460⟩⟩,⟨⟨Z922,(R (R (R Z4826 u26 26) u27 27) u72 72),Z922,Z922⟩,⟨(R Z1840 u40 40),Z5502,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2661,Z6288,Z2661,Z2661⟩,⟨Z3765,(R Z7773 u40 40),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5228,Z1148,Z1148⟩,⟨Z2156,(R (R Z5627 u26 26) u103 103),Z2156,Z2156⟩,⟨(R u128 Z2875 128),Z6839,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4477 u27 27),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1356 u92 92),(R (R Z5316 u20 20) u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5726 u32 32) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7143,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),Z4717,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6001 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,(R Z7597 u40 40),Z3531,Z3531⟩⟩,⟨⟨Z967,(R (R Z4848 u27 27) u72 72),Z967,Z967⟩,⟨(R Z1870 u108 108),(R Z5526 u27 27),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z6440,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,(R Z7806 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4296 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,(R Z5246 u26 26),Z1186,Z1186⟩,⟨(R Z2188 u108 108),(R (R Z5654 u27 27) u32 32),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2933 113),(R Z6867 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z320,(R Z4528 u32 32),Z320,Z320⟩,⟨Z1412,(R (R Z5342 u20 20) u26 26),Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R Z5749 u32 32),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3298 128),(R Z7207 u40 40),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4783 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1759,(R Z5445 u27 27),Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6088,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R (R Z7660 u40 40) u108 108),Z3641,Z3641⟩⟩,⟨⟨Z1022,(R (R Z4878 u72 72) u103 103),Z1022,Z1022⟩,⟨Z1951,(R Z5551 u103 103),Z1951,Z1951⟩,⟨Z2772,(R Z6572 u40 40),Z2772,Z2772⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4368,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1217,(R (R Z5266 u32 32) u126 126),Z1217,Z1217⟩,⟨Z2233,(R (R Z5683 u27 27) u103 103),Z2233,Z2233⟩,⟨(R u60 Z3004 60),Z7005,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4570,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1495 93),(R (R Z5368 u20 20) u32 32),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z5813,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z7325 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4807 u72 72),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1812 u103 103),Z5476,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z6172,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3716,Z7735,Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4903 u72 72) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R Z5575 u126 126),Z1976,Z1976⟩,⟨Z2802,(R Z6640 u108 108),Z2802,Z2802⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4211 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,Z5215,Z1133,Z1133⟩,⟨(R u45 Z2084 45),(R (R Z5602 u26 26) u32 32),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,(R Z6757 u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4428 u26 26) u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z5297,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5712 u32 32),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3060 60),(R Z7100 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z550,Z4660,Z550,Z550⟩,⟨(R u93 Z1592 93),(R (R Z5401 u20 20) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R Z5862 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7523 u40 40),Z3465,Z3465⟩⟩,⟨⟨Z926,(R (R Z4832 u26 26) u72 72),Z926,Z926⟩,⟨Z1848,(R (R Z5510 u26 26) u32 32),Z1848,Z1848⟩,⟨Z2670,Z6368,Z2670,Z2670⟩,⟨Z3773,(R Z7779 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4247 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1156,(R Z5233 u126 126),Z1156,Z1156⟩,⟨Z2160,(R (R Z5636 u26 26) u126 126),Z2160,Z2160⟩,⟨(R u128 Z2881 128),(R Z6848 u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4496 u27 27),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1400,(R Z5321 u20 20),Z1400,Z1400⟩,⟨(R u109 Z2322 109),(R (R Z5731 u32 32) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R Z7148 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4768 u20 20) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6016,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3542,(R Z7607 u40 40),Z3542,Z3542⟩⟩,⟨⟨Z971,(R (R Z4852 u32 32) u72 72),Z971,Z971⟩,⟨(R u109 Z1905 109),(R Z5531 u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6468 u108 108),Z2734,Z2734⟩,⟨Z3830,(R Z7818 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4316,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,(R Z5251 u27 27),Z1192,Z1192⟩,⟨Z2199,(R (R Z5658 u27 27) u32 32),Z2199,Z2199⟩,⟨Z2946,(R Z6909 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4536 u32 32),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),(R (R (R Z5350 u20 20) u26 26) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5789 u103 103),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7249 u40 40),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4789 u20 20) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1763,(R Z5450 u27 27),Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6116,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,(R Z7664 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z1031,(R Z4883 u72 72),Z1031,Z1031⟩,⟨Z1960,Z5558,Z1960,Z1960⟩,⟨(R Z2781 u126 126),Z6584,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4378 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,(R Z5277 u103 103),Z1229,Z1229⟩,⟨(R Z2238 u108 108),(R Z5689 u27 27),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3037,(R Z7017 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),Z4586,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),(R (R Z5374 u20 20) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),(R Z5822 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3353,Z7338,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4812 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),(R Z5481 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6208 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3733,(R Z7743 u40 40),Z3733,Z3733⟩⟩,⟨⟨Z1091,(R (R Z5197 u20 20) u32 32),Z1091,Z1091⟩,⟨(R Z1998 u40 40),Z5580,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2815,Z6660,Z2815,Z2815⟩,(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4219,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R Z5220 u126 126),Z1139,Z1139⟩,⟨(R u109 Z2121 109),(R (R Z5607 u26 26) u32 32),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6771 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4450 u26 26),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z5303,Z1341,Z1341⟩,⟨(R u45 Z2299 45),(R (R Z5717 u32 32) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7113,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z556,Z4696,Z556,Z556⟩,⟨Z1604,(R Z5408 u20 20),Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z5960,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R (R Z7539 u40 40) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z932,(R (R Z4837 u26 26) u72 72),Z932,Z932⟩,⟨Z1856,(R Z5516 u26 26),Z1856,Z1856⟩,⟨Z2677,Z6392,Z2677,Z2677⟩,⟨Z3799,(R (R Z7797 u40 40) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4258 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1170,(R Z5237 u26 26),Z1170,Z1170⟩,⟨Z2179,(R (R Z5641 u26 26) u126 126),Z2179,Z2179⟩,⟨Z2885,(R Z6857 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z292,(R Z4515 u32 32),Z292,Z292⟩,⟨Z1404,(R Z5330 u20 20),Z1404,Z1404⟩,⟨Z2329,(R (R Z5736 u32 32) u126 126),Z2329,Z2329⟩,⟨(R Z3234 u64 64),(R Z7154 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z4773 u32 32) u72 72),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1736,(R (R Z5432 u26 26) u32 32),Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,(R Z7614 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z981,(R (R (R Z4857 u32 32) u72 72) u126 126),Z981,Z981⟩,⟨Z1924,(R Z5535 u32 32),Z1924,Z1924⟩,⟨Z2749,Z6536,Z2749,Z2749⟩,⟨Z3860,(R Z7823 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4328 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1197,(R (R Z5256 u27 27) u126 126),Z1197,Z1197⟩,⟨Z2210,(R Z5667 u27 27),Z2210,Z2210⟩,⟨Z2992,(R Z6925 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z354,(R (R Z4547 u32 32) u126 126),Z354,Z354⟩,⟨(R u93 Z1484 93),(R (R (R Z5355 u20 20) u27 27) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z5798,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z7285,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4798 u20 20) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1774,(R Z5455 u32 32),Z1774,Z1774⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3677,(R Z7669 u108 108),Z3677,Z3677⟩⟩,⟨⟨Z1038,(R Z4889 u72 72),Z1038,Z1038⟩,⟨Z1967,(R (R Z5564 u103 103) u126 126),Z1967,Z1967⟩,⟨(R Z2785 u126 126),(R (R Z6604 u40 40) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4388,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1236,(R Z5283 u126 126),Z1236,Z1236⟩,⟨Z2243,(R (R Z5696 u27 27) u126 126),Z2243,Z2243⟩,⟨Z3043,Z7041,Z3043,Z3043⟩⟩,⟨⟨(R u78 Z491 78),Z4602,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1531 93),(R Z5381 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5833 u103 103) u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3373,(R Z7354 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z5487 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6244,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3756,(R Z7748 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1108,(R Z5201 u20 20),Z1108,Z1108⟩,⟨Z2003,(R (R (R Z5587 u26 26) u27 27) u32 32),Z2003,Z2003⟩,⟨Z2828,Z6680,Z2828,Z2828⟩,(R (R Z4043 u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4195,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,(R Z5207 u20 20),Z1118,Z1118⟩,⟨(R Z2077 u103 103),(R (R Z5594 u26 26) u27 27),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2837 u103 103),(R Z6724 u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4402,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1251 u72 72),(R Z5288 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u60 Z2250 60),(R (R Z5703 u27 27) u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3048 u124 124),Z7056,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4631 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1568 29),(R Z5389 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),Z5843,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3397,(R (R Z7370 u40 40) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4822 u72 72),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1833,Z5498,Z1833,Z1833⟩,⟨(R u60 Z2645 60),Z6272,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3762,(R Z7770 u40 40),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4228,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1145,Z5225,Z1145,Z1145⟩,⟨Z2144,(R (R Z5623 u26 26) u126 126),Z2144,Z2144⟩,⟨(R u128 Z2871 128),(R Z6810 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z247,(R (R Z4471 u27 27) u32 32),Z247,Z247⟩,⟨Z1353,(R Z5312 u126 126),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R (R Z5723 u32 32) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7137 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),Z4708,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5419 u27 27),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z5992,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,(R Z7570 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z4844 u27 27) u72 72),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R Z1866 u108 108),(R Z5522 u27 27),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3818,(R Z7803 u40 40),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4280 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,(R Z5242 u26 26),Z1180,Z1180⟩,⟨(R Z2185 u108 108),(R Z5649 u26 26),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2921 113),(R Z6863 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z308,(R (R Z4523 u32 32) u103 103),Z308,Z308⟩,⟨(R Z1409 u92 92),(R Z5339 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2335 45),(R Z5742 u32 32),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3245 128),Z7165,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4779 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1753,(R (R Z5441 u26 26) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z6076 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R Z7652 u40 40),Z3633,Z3633⟩⟩,⟨⟨Z1018,(R Z4872 u72 72),Z1018,Z1018⟩,⟨(R Z1947 u40 40),(R Z5541 u32 32),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2763,Z6552,Z2763,Z2763⟩,⟨Z3874,Z7844,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1204,(R Z5261 u32 32),Z1204,Z1204⟩,⟨Z2230,(R (R Z5678 u27 27) u126 126),Z2230,Z2230⟩,⟨(R (R Z2998 u124 124) u126 126),Z6977,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4558 u103 103),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u93 Z1490 93),(R (R (R Z5365 u20 20) u32 32) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),Z5807,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3331,Z7320,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4804 u72 72),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1800,(R Z5460 u32 32),Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6152,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3707,Z7680,Z3707,Z3707⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4896 u72 72) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1973,Z5571,Z1973,Z1973⟩,⟨Z2796,(R Z6624 u40 40),Z2796,Z2796⟩,(R (R Z4006 u32 32) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4203 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R Z5211 u32 32),Z1127,Z1127⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5599 u26 26) u32 32),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2841,Z6748,Z2841,Z2841⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4420,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5293,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z5709 u32 32) u103 103),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3054 60),Z7064,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4647 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1583 93),(R Z5397 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z5853,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7393,Z3462,Z3462⟩⟩,⟨⟨Z923,(R (R (R Z4827 u26 26) u32 32) u72 72),Z923,Z923⟩,⟨(R Z1844 u40 40),Z5505,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2664,Z6352,Z2664,Z2664⟩,⟨Z3767,(R Z7774 u40 40),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4239,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1153,Z5229,Z1153,Z1153⟩,⟨Z2157,(R (R Z5628 u26 26) u103 103),Z2157,Z2157⟩,⟨(R u128 Z2877 128),(R Z6840 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z270,(R Z4478 u27 27),Z270,Z270⟩,⟨(R Z1357 u92 92),(R Z5317 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),(R (R Z5727 u32 32) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R (R Z7145 u40 40) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4730 u126 126),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z6004 u108 108),Z2522,Z2522⟩,⟨Z3533,(R Z7598 u108 108),Z3533,Z3533⟩⟩,⟨⟨Z968,(R (R Z4849 u32 32) u72 72),Z968,Z968⟩,⟨Z1871,(R Z5527 u27 27),Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6444,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3826,(R Z7808 u40 40),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4300 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R (R Z5247 u27 27) u32 32),Z1187,Z1187⟩,⟨Z2189,(R (R (R Z5655 u27 27) u32 32) u103 103),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6876,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z340,(R Z4531 u32 32),Z340,Z340⟩,⟨(R u29 Z1468 29),(R (R Z5346 u20 20) u26 26),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5752 u32 32) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u128 Z3299 128),(R Z7230 u40 40),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4785 u20 20) u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1760,(R (R Z5446 u27 27) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6096,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R Z7661 u40 40),Z3642,Z3642⟩⟩,⟨⟨Z1025,(R (R Z4879 u72 72) u103 103),Z1025,Z1025⟩,⟨Z1954,Z5554,Z1954,Z1954⟩,⟨Z2773,(R Z6573 u108 108),Z2773,Z2773⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4370 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1223 u20 20) u32 32),(R Z5267 u32 32),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2235,(R (R (R Z5685 u27 27) u103 103) u126 126),Z2235,Z2235⟩,⟨(R u60 Z3005 60),(R (R Z7009 u40 40) u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R Z5369 u20 20) u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z5816 u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3341,Z7328,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4808 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1813 u103 103),Z5477,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6184,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3718,Z7739,Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5193 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1989,Z5576,Z1989,Z1989⟩,⟨Z2807,(R Z6644 u108 108),Z2807,Z2807⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4214,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z5216,Z1134,Z1134⟩,⟨(R u109 Z2110 109),(R (R Z5603 u26 26) u32 32),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6766,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z218,(R Z4434 u26 26),Z218,Z218⟩,⟨(R u93 Z1293 93),Z5299,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5713 u32 32),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z7109,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z551,(R Z4668 u126 126),Z551,Z551⟩,⟨(R u93 Z1593 93),(R Z5402 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z5864 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z7531 u40 40),Z3467,Z3467⟩⟩,⟨⟨Z927,(R (R Z4833 u26 26) u72 72),Z927,Z927⟩,⟨Z1850,(R Z5512 u26 26),Z1850,Z1850⟩,⟨Z2673,(R Z6376 u108 108),Z2673,Z2673⟩,⟨Z3774,(R Z7780 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4248 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,Z5234,Z1158,Z1158⟩,⟨Z2162,(R Z5637 u26 26),Z2162,Z2162⟩,⟨Z2882,(R Z6849 u108 108),Z2882,Z2882⟩⟩,⟨⟨Z283,(R Z4510 u27 27),Z283,Z283⟩,⟨Z1401,(R Z5322 u20 20),Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R Z5732 u32 32),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R Z7149 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4769 u72 72),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1723,(R Z5429 u126 126),Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6020,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3545,(R Z7608 u40 40),Z3545,Z3545⟩⟩,⟨⟨Z972,(R (R Z4853 u32 32) u72 72),Z972,Z972⟩,⟨(R u109 Z1906 109),(R Z5532 u32 32),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2736,Z6472,Z2736,Z2736⟩,⟨Z3831,(R Z7819 u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4318 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z5252 u27 27),Z1193,Z1193⟩,⟨Z2203,(R (R Z5659 u27 27) u32 32),Z2203,Z2203⟩,⟨(R u60 Z2957 60),(R Z6910 u108 108),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4538 u32 32),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R (R Z5351 u20 20) u26 26),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R Z5790 u103 103),Z2382,Z2382⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R Z7258 u108 108),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4791 u20 20) u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,(R (R Z5452 u27 27) u126 126),Z1765,Z1765⟩,⟨Z2574,Z6120,Z2574,Z2574⟩,⟨Z3656,(R Z7665 u40 40),Z3656,Z3656⟩⟩,⟨⟨Z1034,(R Z4884 u72 72),Z1034,Z1034⟩,⟨Z1962,(R Z5560 u103 103),Z1962,Z1962⟩,⟨(R Z2782 u126 126),Z6588,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4379 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,Z5278,Z1231,Z1231⟩,⟨(R Z2239 u108 108),(R Z5692 u27 27),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3038,(R Z7019 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z447 65),Z4588,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),(R Z5375 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R (R Z5826 u103 103) u126 126),Z2435,Z2435⟩,⟨Z3357,Z7339,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4813 u26 26) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,(R Z5483 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6212,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3735,(R Z7744 u40 40),Z3735,Z3735⟩⟩,⟨⟨Z1095,(R Z5198 u20 20),Z1095,Z1095⟩,⟨(R Z1999 u40 40),(R Z5582 u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2817,Z6664,Z2817,Z2817⟩,(R Z4031 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4220,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5221,Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z5612 u26 26),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6772 u108 108),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4451 u26 26),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R Z5305 u126 126),Z1342,Z1342⟩,⟨(R u45 Z2302 45),(R Z5718 u32 32),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z7114,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z557,(R Z4702 u126 126),Z557,Z557⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5410 u20 20) u126 126),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2513 113),Z5964,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R Z7540 u40 40),Z3495,Z3495⟩⟩,⟨⟨Z933,(R (R (R Z4838 u27 27) u32 32) u72 72),Z933,Z933⟩,⟨Z1857,(R Z5517 u26 26),Z1857,Z1857⟩,⟨(R Z2678 u124 124),Z6412,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3810,(R (R Z7798 u40 40) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4270 u20 20) u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,(R Z5238 u26 26),Z1171,Z1171⟩,⟨Z2180,(R Z5642 u26 26),Z2180,Z2180⟩,⟨(R u128 Z2886 128),(R Z6858 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4516 u32 32),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1405,(R (R Z5332 u20 20) u103 103),Z1405,Z1405⟩,⟨(R u45 Z2330 45),(R Z5737 u32 32),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R Z7155 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4775 u72 72),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1749,(R Z5433 u26 26),Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6056,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,(R Z7616 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z985,(R (R Z4858 u32 32) u72 72),Z985,Z985⟩,⟨Z1930,(R Z5536 u32 32),Z1930,Z1930⟩,⟨Z2750,(R Z6540 u40 40),Z2750,Z2750⟩,⟨Z3861,(R Z7825 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4332,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1198,(R Z5257 u27 27),Z1198,Z1198⟩,⟨Z2211,(R Z5671 u27 27),Z2211,Z2211⟩,⟨(R (R Z2993 u124 124) u126 126),Z6927,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z356,(R (R Z4548 u32 32) u126 126),Z356,Z356⟩,⟨(R u93 Z1485 93),(R (R Z5358 u20 20) u27 27),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z5800 u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),Z7311,(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4799 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1788,(R (R Z5456 u32 32) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2579 49),(R Z6137 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3680,(R Z7670 u108 108),Z3680,Z3680⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4890 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1968,(R Z5565 u103 103),Z1968,Z1968⟩,⟨(R Z2786 u126 126),(R Z6608 u40 40),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R (R Z3986 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4392 u103 103),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1238,Z5284,Z1238,Z1238⟩,⟨(R u60 Z2245 60),(R Z5697 u27 27),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3044,(R Z7045 u40 40),Z3044,Z3044⟩⟩,⟨⟨(R u78 Z492 78),Z4604,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5382 u20 20) u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5834 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3375,(R Z7355 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,Z5489,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z6248,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3758,(R Z7751 u108 108),Z3758,Z3758⟩⟩,⟨⟨Z1111,(R Z5202 u20 20),Z1111,Z1111⟩,⟨Z2067,(R (R Z5588 u26 26) u27 27),Z2067,Z2067⟩,⟨Z2831,Z6692,Z2831,Z2831⟩,(R (R Z4044 u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4196,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,Z5208,Z1119,Z1119⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5596 u26 26) u27 27) u126 126),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),Z6736,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4404,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1253 u72 72),(R (R Z5290 u103 103) u126 126),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5704 u27 27),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3049 u124 124),Z7059,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z505,(R (R Z4642 u103 103) u126 126),Z505,Z505⟩,⟨(R u29 Z1569 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5846,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3399,(R Z7375 u40 40),Z3399,Z3399⟩⟩,⟨⟨Z920,(R (R Z4824 u72 72) u126 126),Z920,Z920⟩,⟨Z1834,Z5499,Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z6280,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3763,(R Z7771 u40 40),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨Z1146,Z5226,Z1146,Z1146⟩,⟨Z2150,(R Z5624 u26 26),Z2150,Z2150⟩,⟨Z2872,(R Z6821 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z263,(R (R Z4472 u27 27) u32 32),Z263,Z263⟩,⟨(R Z1354 u92 92),(R (R Z5314 u20 20) u26 26),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5724 u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7138 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4715 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5420 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z5996,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,(R Z7571 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4845 u27 27) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1868 u108 108),(R (R Z5524 u27 27) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3820,(R Z7804 u40 40),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4288 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,(R Z5243 u26 26),Z1181,Z1181⟩,⟨(R Z2186 u108 108),(R (R Z5652 u26 26) u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2927 113),(R Z6865 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z309,(R (R Z4524 u32 32) u103 103),Z309,Z309⟩,⟨(R Z1410 u92 92),(R (R (R Z5340 u20 20) u26 26) u27 27),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z5745 u32 32) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3246 128),(R Z7180 u40 40),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4780 u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1755,(R Z5442 u26 26),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6080,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,(R Z7653 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z1019,(R (R Z4874 u72 72) u126 126),Z1019,Z1019⟩,⟨(R Z1948 u40 40),(R Z5543 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2764,Z6556,Z2764,Z2764⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4356,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1205,(R Z5262 u32 32),Z1205,Z1205⟩,⟨Z2231,(R Z5679 u27 27),Z2231,Z2231⟩,⟨Z2999,(R Z6993 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4560 u103 103),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u93 Z1492 93),(R (R Z5366 u20 20) u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),(R Z5809 u126 126),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,Z7323,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4805 u72 72) u103 103),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1801,(R (R Z5462 u32 32) u126 126),Z1801,Z1801⟩,⟨(R u49 Z2590 49),Z6156,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3708,(R Z7733 u40 40),Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4897 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,Z5572,Z1974,Z1974⟩,⟨Z2797,(R Z6632 u108 108),Z2797,Z2797⟩,(R (R Z4007 u32 32) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4207 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z5213,Z1128,Z1128⟩,⟨(R Z2082 u72 72),(R (R (R Z5600 u26 26) u32 32) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2844,Z6752,Z2844,Z2844⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4426 u26 26) u32 32),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),Z5294,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2259 60),(R Z5710 u32 32),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3055 60),Z7066,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4648 u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1590 93),(R Z5398 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z5858 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z7493 u40 40),Z3463,Z3463⟩⟩,⟨⟨Z924,(R (R (R Z4830 u26 26) u72 72) u103 103),Z924,Z924⟩,⟨Z1845,(R Z5508 u126 126),Z1845,Z1845⟩,⟨Z2666,Z6356,Z2666,Z2666⟩,⟨Z3769,(R Z7776 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,Z5230,Z1154,Z1154⟩,⟨Z2158,(R (R (R Z5630 u26 26) u103 103) u126 126),Z2158,Z2158⟩,⟨Z2878,(R Z6841 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R Z272 u14 14),(R Z4492 u27 27),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1358,(R Z5318 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R (R Z5728 u32 32) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),(R Z7146 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4731 u126 126),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6008,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,Z7601,Z3536,Z3536⟩⟩,⟨⟨Z969,(R (R Z4850 u32 32) u72 72),Z969,Z969⟩,⟨(R u45 Z1873 45),(R Z5528 u27 27),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),Z6460,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3827,(R Z7809 u40 40),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4306 u20 20) u126 126),Z88,Z88⟩,⟨Z1190,(R Z5249 u27 27),Z1190,Z1190⟩,⟨Z2197,(R (R Z5656 u27 27) u32 32),Z2197,Z2197⟩,⟨(R u113 Z2939 113),(R Z6893 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,(R Z4534 u32 32),Z343,Z343⟩,⟨(R u29 Z1470 29),(R (R Z5347 u20 20) u26 26),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R (R Z5766 u103 103) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3300 128),(R Z7231 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4787 u20 20) u27 27) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1761,(R Z5448 u27 27),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6104,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R Z7662 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z1027,(R (R (R Z4881 u72 72) u103 103) u126 126),Z1027,Z1027⟩,⟨Z1956,Z5555,Z1956,Z1956⟩,⟨Z2776,(R Z6576 u108 108),Z2776,Z2776⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4374 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u20 20),(R Z5269 u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2236 u108 108),(R (R Z5686 u27 27) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3011,(R Z7010 u40 40),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z440 65),(R Z4582 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5371 u20 20) u32 32) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2420 109),(R Z5819 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,(R Z7335 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),(R Z5479 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6200,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,(R (R Z7741 u40 40) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5194 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1990,Z5577,Z1990,Z1990⟩,⟨Z2809,(R Z6648 u108 108),Z2809,Z2809⟩,(R (R Z4017 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4215,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,Z5217,Z1137,Z1137⟩,⟨(R u109 Z2115 109),(R (R Z5604 u26 26) u32 32),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2862 u64 64),Z6767,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4437 u26 26) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R Z5301 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),(R (R Z5715 u32 32) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7110 u40 40),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨Z554,Z4675,Z554,Z554⟩,⟨(R u93 Z1594 93),(R Z5404 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R Z5868 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z7532 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z928,(R (R Z4834 u26 26) u72 72),Z928,Z928⟩,⟨Z1851,(R (R Z5513 u26 26) u103 103),Z1851,Z1851⟩,⟨(R Z2675 u124 124),Z6384,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3793,Z7783,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4251,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z5235 u26 26) u27 27),Z1167,Z1167⟩,⟨Z2170,(R Z5638 u26 26),Z2170,Z2170⟩,⟨(R u128 Z2883 128),Z6850,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4512 u27 27),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1402,(R Z5326 u20 20),Z1402,Z1402⟩,⟨(R u109 Z2325 109),(R Z5733 u32 32),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R Z7150 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z4771 u26 26) u72 72),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1733,Z5430,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z6024,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,(R Z7609 u40 40),Z3546,Z3546⟩⟩,⟨⟨Z979,(R (R Z4854 u32 32) u72 72),Z979,Z979⟩,⟨(R u109 Z1917 109),(R Z5533 u32 32),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,Z6476,Z2743,Z2743⟩,⟨Z3854,(R Z7820 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4326 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R Z5253 u27 27),Z1195,Z1195⟩,⟨Z2204,(R (R (R Z5661 u27 27) u32 32) u126 126),Z2204,Z2204⟩,⟨(R u60 Z2958 60),Z6912,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4539 u32 32),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),(R (R (R Z5352 u20 20) u27 27) u32 32),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),(R Z5792 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R (R Z7265 u40 40) u108 108),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4794 u20 20) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,(R Z5453 u27 27),Z1770,Z1770⟩,⟨Z2575,Z6124,Z2575,Z2575⟩,⟨Z3672,(R Z7667 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4887 u72 72) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1963,(R Z5561 u103 103),Z1963,Z1963⟩,⟨Z2783,Z6592,Z2783,Z2783⟩,Z3885⟩⟩,⟨⟨⟨Z139,Z4382,Z139,Z139⟩,⟨Z1232,Z5280,Z1232,Z1232⟩,⟨(R Z2240 u108 108),(R Z5693 u27 27),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3041,Z7029,Z3041,Z3041⟩⟩,⟨⟨(R Z455 u77 77),(R Z4592 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1528 93),(R Z5378 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5830 u103 103) u126 126),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3359,Z7340,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4814 u27 27) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,(R Z5484 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6216,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3737,(R Z7745 u40 40),Z3737,Z3737⟩⟩,⟨⟨Z1099,(R Z5199 u20 20),Z1099,Z1099⟩,⟨(R Z2001 u40 40),Z5583,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2820,Z6668,Z2820,Z2820⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4223 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,(R Z5222 u26 26),Z1142,Z1142⟩,⟨(R u109 Z2128 109),(R Z5616 u26 26),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R Z6798 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z233 65),(R Z4452 u26 26),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,Z5306,Z1343,Z1343⟩,⟨(R u45 Z2303 45),(R Z5719 u32 32),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 (R u28 Z3072 28) 60),Z7115,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨Z558,(R Z4703 u126 126),Z558,Z558⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5411 u20 20),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2514 113),Z5976,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,(R Z7547 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z934,(R (R Z4840 u27 27) u72 72),Z934,Z934⟩,⟨Z1860,(R (R Z5519 u26 26) u126 126),Z1860,Z1860⟩,⟨(R Z2679 u124 124),Z6416,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3811,(R (R Z7799 u40 40) u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4272 u20 20) u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,(R (R Z5239 u26 26) u103 103),Z1172,Z1172⟩,⟨Z2182,(R Z5643 u26 26),Z2182,Z2182⟩,⟨Z2889,(R Z6859 u40 40),Z2889,Z2889⟩⟩,⟨⟨(R Z296 u72 72),(R Z4519 u32 32),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,(R Z5333 u20 20),Z1406,Z1406⟩,⟨(R u45 Z2331 45),(R Z5738 u32 32),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z7156 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4776 u72 72) u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1750,(R Z5434 u26 26),Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6068,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z7625,Z3613,Z3613⟩⟩,⟨⟨Z986,(R Z4863 u72 72),Z986,Z986⟩,⟨Z1943,(R Z5537 u32 32),Z1943,Z1943⟩,⟨Z2752,(R Z6541 u108 108),Z2752,Z2752⟩,⟨Z3866,(R Z7830 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4336,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,(R Z5258 u32 32),Z1199,Z1199⟩,⟨Z2212,(R (R Z5672 u27 27) u103 103),Z2212,Z2212⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6952 u108 108),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z359,(R Z4550 u32 32),Z359,Z359⟩,⟨(R u93 Z1486 93),(R (R (R Z5361 u20 20) u27 27) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),Z5801,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3318,(R Z7312 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4800 u26 26) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,(R Z5457 u32 32),Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z6140 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3682,(R Z7671 u108 108),Z3682,Z3682⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z4892 u72 72) u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1969,Z5567,Z1969,Z1969⟩,⟨Z2787,(R Z6612 u40 40),Z2787,Z2787⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4396,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1240,(R Z5285 u103 103),Z1240,Z1240⟩,⟨(R u12 Z2246 12),(R Z5698 u27 27),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3045,(R Z7046 u108 108),Z3045,Z3045⟩⟩,⟨⟨Z495,Z4608,Z495,Z495⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5383 u20 20),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5837 u103 103) u126 126),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3392,Z7360,Z3392,Z3392⟩⟩,⟨⟨Z883,(R (R Z4818 u72 72) u103 103),Z883,Z883⟩,⟨Z1827,(R Z5492 u126 126),Z1827,Z1827⟩,⟨Z2626,Z6260,Z2626,Z2626⟩,⟨Z3759,(R Z7752 u108 108),Z3759,Z3759⟩⟩,⟨⟨Z1114,(R Z5203 u20 20),Z1114,Z1114⟩,⟨Z2068,(R (R Z5589 u26 26) u27 27),Z2068,Z2068⟩,⟨(R Z2834 u103 103),Z6696,(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z4048 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32074 ok32074)
