import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s40348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1108019664322756792) (lf 666607514862911496) (lf 57349)) (node (lf 119309428007049) (lf 734172511369134104) (lf 8560262117887677497380) (lf 119309428007049)) (node (lf 12416524441) (lf 123155772080156) (lf 12416524441) (lf 12416524441)) (node (lf 614427) (lf 1008923970718318664) (lf 614427) (lf 614427))) (node (node (lf 79791760533807327459983364) (lf 3490059) (lf 1071931486695702536) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 95668450951214) (lf 9002947965552190685254) (lf 88859811120685952352403462)) (node (lf 4362592305) (lf 100067101294636) (lf 4362592305) (lf 4362592305)) (node (lf 123709958062288) (lf 1130531059214909452) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 783705509597364358) (lf 3309881) (lf 9002749776382260445198) (lf 783705509597364358)) (node (lf 1433647) (lf 117657408552976) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 810742502201393196) (lf 59928820162573) (lf 59928820162573)) (node (lf 197919140266084) (lf 936838887815544859) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 86321931657349) (lf 3195235) (lf 8781587009179482718228) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 94568200896536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854716114) (lf 9298077842039919706156) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986896979) (lf 1044943975603830854) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1335435) (lf 114852675792889672658419772) (lf 8781325793804024987656) (lf 1335435)) (node (lf 85837127663780156267462668) (lf 810737553593761820) (lf 9076770953051996094502) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 774704902646890524) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 129752774959212) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 756688309946753158) (lf 3375389) (lf 7969660049559096819724) (lf 756688309946753158)) (node (lf 92919941079177) (lf 1135014321366990912) (lf 1107994368575193158) (lf 92919941079177)) (node (lf 1459221260487196744) (lf 123156980039726) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1892547) (lf 891797947900542990) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398543) (lf 3260741) (lf 9002902898769591320590) (lf 44533509398543)) (node (lf 855780147877691534) (lf 7527046280379342618640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449862225) (lf 963869287578779700) (lf 7449862225) (lf 7449862225)) (node (lf 15906726059) (lf 1130517866820010022) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447000599) (lf 3473779) (lf 828744798566744086) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 864783497632940056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 1144009971320029230) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662517) (lf 1062963871671484496) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9463472261) (lf 115457101795695841518534718) (lf 7305739390291907379208) (lf 9463472261)) (node (lf 6510092305) (lf 13691805772) (lf 1107994367903711280) (lf 6510092305)) (node (lf 4094074909) (lf 7527136358968959959068) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 891797947497889800) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3260711) (lf 1044912086343614476) (lf 42334217707533)) (node (lf 7181000715) (lf 83572547584016) (lf 1098997064925085784) (lf 7181000715)) (node (lf 5973286983) (lf 123157516910646) (lf 5973286983) (lf 5973286983)) (node (lf 827429) (lf 891797948303196180) (lf 827429) (lf 827429))) (node (node (lf 79724123619464) (lf 3408207) (lf 7305586274501646270484) (lf 79724123619464)) (node (lf 7717969971) (lf 8264961079325340647440) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 112161460944968) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 114359611818032) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870386017198214) (lf 3441021) (lf 9076689879462610255894) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 9297969744653746339864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8265096207105371308084) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 1108013062084804712) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764917767) (lf 3227907) (lf 8707800026287440527368) (lf 4764917767)) (node (lf 125905692598437) (lf 13087604808) (lf 891813889879621688) (lf 125905692598437)) (node (lf 1564735) (lf 9298167905236374257692) (lf 1564735) (lf 1564735)) (node (lf 139653010940118) (lf 137997837139976) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 95118293049477) (lf 3244337) (lf 9076842996352382992396) (lf 95118293049477)) (node (lf 59926403915789) (lf 7084252365015470014480) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852041) (lf 116561923440716) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 891797948437413910) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3277145) (lf 1107966880112836628) (lf 1220629)) (node (lf 64325255864341) (lf 8265096187314162008080) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 8264952087519248678956) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 1130512370469748792) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759285257) (lf 734172510832263184) (lf 7674674287159932289060) (lf 31337759285257)) (node (lf 12416639157) (lf 8265105198911463276568) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1144019866924679232) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323383) (lf 630578717843881992) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 155659) (lf 1024123) (lf 7969660047360073564168) (lf 155659)) (node (lf 7969822186296669536392) (lf 810737553325326360) (lf 9076861023945032040484) (lf 7969822186296669536392)) (node (lf 516147) (lf 783718704608559132) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 9371900864724097204300) (lf 1810635) (lf 1810635))) (node (node (lf 9740205143287027277828) (lf 3293453) (lf 639588116121894924) (lf 9740205143287027277828)) (node (lf 100616656707719) (lf 1135014320159031342) (lf 8707836089169320017990) (lf 100616656707719)) (node (lf 8657575985) (lf 116559775957036) (lf 8657575985) (lf 8657575985)) (node (lf 827427) (lf 1107970729880502284) (lf 827427) (lf 827427))) (node (node (lf 95667176464518) (lf 3473723) (lf 747675612059320334) (lf 95667176464518)) (node (lf 26941189316623) (lf 774711504548495376) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 1008900885806055468) (lf 130305886871693) (lf 130305886871693)) (node (lf 197919140249672) (lf 972867689868099620) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 117108257235077) (lf 3211625) (lf 972858891963138068) (lf 117108257235077)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 9371954890327439704108) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 1071965573368102982) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 139104664527037) (lf 7674584199774221926408) (lf 7158066364012550996100)) (node (lf 990895282651873428) (lf 1376419) (lf 9076861025044543668262) (lf 990895282651873428)) (node (lf 1466523) (lf 8264916049926136627228) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1130481580922486792) (lf 8389402717) (lf 8389402717))) (node (node (lf 80396297311661228071944203) (lf 3522845) (lf 8559964867118130970636) (lf 80396297311661228071944203)) (node (lf 128104447402121) (lf 117660831105096) (lf 8707908152260916215888) (lf 128104447402121)) (node (lf 1459221260487196676) (lf 12080185396) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1925283) (lf 1130522263255973902) (lf 1925283) (lf 1925283))) (node (node (lf 3288473613) (lf 3211591) (lf 9076734911060837531662) (lf 3288473613)) (node (lf 1071961176664227982) (lf 7527055287578597376016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449665551) (lf 918834390816620598) (lf 7449665551) (lf 7449665551)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044238889312262) (lf 3309941) (lf 7674674279463350894614) (lf 10256777044238889312262)) (node (lf 105015777091751) (lf 963862689435271192) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 7527091336166825705524) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549845) (lf 114359612211280) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074117765) (lf 1148555359906676926) (lf 8707691939896383438856) (lf 11074117765)) (node (lf 319523) (lf 15033720928) (lf 1062968266563715120) (lf 319523)) (node (lf 8389107741) (lf 9371810766343270563868) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 972862740790706184) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017446539126980612) (lf 3391789) (lf 8560117989505461846028) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 7084234350616960499728) (lf 9076897092324469669996) (lf 11745452171)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 972862741596012564) (lf 16443613413) (lf 16443613413))) (node (node (lf 114358941237384) (lf 3375445) (lf 8781325800401094754324) (lf 114358941237384)) (node (lf 12282388627) (lf 7822284257551779889168) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 954875282463555660) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906480301) (lf 127553751547952) (lf 15906480301) (lf 15906480301))) (node (node (lf 13745439023113) (lf 3359103) (lf 972859991474765846) (lf 13745439023113)) (node (lf 1515577) (lf 864774696171208728) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 7527136373262611120182) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783987) (lf 1099008061853302892) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 936823497874341896) (lf 11208302727)) (node (lf 99517413499013) (lf 123158389915744) (lf 9002983986652628320312) (lf 99517413499013)) (node (lf 4228309039) (lf 12080971828) (lf 4228309039) (lf 4228309039)) (node (lf 8657838173) (lf 738675560435449868) (lf 8657838173) (lf 8657838173))) (node (node (lf 7526974222789667537028) (lf 3391797) (lf 5534689832924518449166) (lf 7526974222789667537028)) (node (lf 90673421238057828838834188) (lf 8264843985735028801552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7181279307) (lf 139651667968076) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 972862741730230294) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801122323) (lf 3440987) (lf 7969822183543728963604) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 9372080975723843518480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610195) (lf 8264961094718503436332) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040960233) (lf 1130522266074546232) (lf 16040960233) (lf 16040960233))) (node (node (lf 5972893705) (lf 783715955024183312) (lf 7969885242734605287460) (lf 5972893705)) (node (lf 101717107875993) (lf 9371954879332323426328) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564384921) (lf 9298077853035035983936) (lf 14564384921) (lf 14564384921)) (node (lf 16577896665) (lf 8559919828922833928200) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1204357) (lf 2072827) (lf 9002677715489687502856) (lf 1204357)) (node (lf 237595) (lf 963859940656201752) (lf 7674737338654227218470) (lf 237595)) (node (lf 352283) (lf 918826693429919772) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 9372081008709192351820) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432581) (lf 3490065) (lf 8559928838321111941132) (lf 84122371432581)) (node (lf 127005338427527) (lf 1135014320695902262) (lf 8707908146763358076998) (lf 127005338427527)) (node (lf 106115624304824) (lf 139649520484396) (lf 106115624304824) (lf 106115624304824)) (node (lf 13060808272824844976162) (lf 738675560569667598) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 1140973581) (lf 3375425) (lf 972855590743572494) (lf 1140973581)) (node (lf 25841409253391) (lf 92368640999440) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697804) (lf 918829992770109486) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1908965) (lf 1098968479434702884) (lf 1908965) (lf 1908965))) (node (node (lf 117110136348821) (lf 3342697) (lf 1107966880784498708) (lf 117110136348821)) (node (lf 34638441930775) (lf 117657945423896) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426915254343) (lf 7084369475098456277038) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 1107994370387132486) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 1139548160517701820) (lf 7969741112153366380552) (lf 2483101701)) (node (lf 4362313753) (lf 11678277678) (lf 972878680487821360) (lf 4362313753)) (node (lf 2056347) (lf 7084360458003596869660) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1130485978969063432) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3195173) (lf 747674507178983436) (lf 11476787339)) (node (lf 128105521160329) (lf 1008922877850550356) (lf 9076861048134287851600) (lf 128105521160329)) (node (lf 12027736550504451858438) (lf 123157382692916) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315726437) (lf 1071941932995690510) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435957257) (lf 3342663) (lf 9076770939857856561166) (lf 5435957257)) (node (lf 35737416622097) (lf 810727102596153360) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920488879407022094) (lf 1135007172930797622) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13429788191944845590572) (lf 1107976778201088038) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 118207768879239) (lf 3309943) (lf 9076626829067826954262) (lf 118207768879239)) (node (lf 135801968418983) (lf 774702703623634968) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 8265006135112823734324) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443416757) (lf 1130534362850115672) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1006706695) (lf 70927023611969) (lf 7969885227341442498568) (lf 1006706695)) (node (lf 1400995) (lf 94569275613228) (lf 1108013059601662000) (lf 1400995)) (node (lf 16980123837) (lf 1008892084880998428) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1062934733338279944) (lf 794719) (lf 794719))) (node (node (lf 95118293049483) (lf 3522861) (lf 8560181039900245147660) (lf 95118293049483)) (node (lf 26941055131685) (lf 9297843639466133225488) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 138551351017536) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1071941933398343700) (lf 1892455) (lf 1892455))) (node (node (lf 3422740499) (lf 3490133) (lf 7305649324896429572116) (lf 3422740499)) (node (lf 1482805) (lf 918813493921644560) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 1008922876038611028) (lf 15101206673) (lf 15101206673)) (node (lf 9298226494919463764140) (lf 138004682096688) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410071) (lf 3473791) (lf 1098960781041369110) (lf 3825410071)) (node (lf 35737953542169) (lf 8265006119719660945432) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 7896125297933001785398) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783959) (lf 1108015258960576620) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 9002983960264349253640) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 783720904101576748) (lf 9076861034940148318264) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 13691584588) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 828747552983023628) (lf 8657838161) (lf 8657838161))) (node (node (lf 7527046286980976582788) (lf 3522869) (lf 7674521152677973508110) (lf 7527046286980976582788)) (node (lf 103915460010125) (lf 94567664025616) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 139652204838996) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 1062934734277804054) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3318163) (lf 828743703887020052) (lf 46732801187861)) (node (lf 103916265447589) (lf 7084252369413516525592) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385237) (lf 8265006130714777223212) (lf 5973385237) (lf 5973385237)) (node (lf 130857723298000) (lf 1130534360702631992) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 101715094462613) (lf 878307490117713936) (lf 891802894763343908) (lf 101715094462613)) (node (lf 106115288703129) (lf 95667980976156) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 9371900858127027437632) (lf 15101272217) (lf 15101272217)) (node (lf 16577667257) (lf 7305550239107557474312) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 7305586267904576503816) (lf 1204359)) (node (lf 1286173) (lf 10940022812) (lf 891803994274971686) (lf 1286173)) (node (lf 1548459) (lf 6420241642551826022428) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 9372081014206750490710) (lf 2056403) (lf 2056403))) (node (node (lf 6198790635083801870468) (lf 3162391) (lf 666609713886167052) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 954868685058244672) (lf 9076861042636729712710) (lf 8486285992611741450374)) (node (lf 1630403) (lf 11677532206) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 137998239137806) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854089) (lf 3547567) (lf 828740405352136718) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 6420241635954756255760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436432455) (lf 864790095776448564) (lf 5436432455) (lf 5436432455)) (node (lf 7449976939) (lf 1130504672680280102) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7305649325995941199894) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 774711505085366296) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 864786790799114286) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798452) (lf 972891879123910736) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 106501) (lf 115457138711704186634747998) (lf 936823494652854280) (lf 106501)) (node (lf 6510092317) (lf 13087801408) (lf 972886377069330480) (lf 6510092317)) (node (lf 4362575917) (lf 8264952078723155656732) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 85221278351368) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3326245) (lf 828739301008605196) (lf 24740957888523)) (node (lf 1044936279962468488) (lf 1135024766928781398) (lf 1044953869396541528) (lf 1044936279962468488)) (node (lf 126457193447558) (lf 12214403126) (lf 126457193447558) (lf 126457193447558)) (node (lf 893029) (lf 738675560972320788) (lf 893029) (lf 893029))) (node (node (lf 79724190736521) (lf 3457357) (lf 9076861011850404134926) (lf 79724190736521)) (node (lf 1369129474381430800) (lf 9297969740255699828752) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436448785) (lf 963875884648546368) (lf 5436448785) (lf 5436448785)) (node (lf 15906726093) (lf 101163324604464) (lf 15906726093) (lf 15906726093))) (node (node (lf 819738705199775878) (lf 3219847) (lf 8560181045397803286550) (lf 819738705199775878)) (node (lf 135802505322647) (lf 8264925054926368129048) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 963869282075738164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298262528114529304756) (lf 1062977065811017832) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543626759) (lf 3162371) (lf 9076689871766028861448) (lf 1543626759)) (node (lf 10773348927598900822020) (lf 98967321215011) (lf 7674737348549831868472) (lf 10773348927598900822020)) (node (lf 12684992669) (lf 7896161312436369653788) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 1130537656016338952) (lf 1040479) (lf 1040479))) (node (node (lf 112709673787525) (lf 3506479) (lf 9002947933666353479692) (lf 112709673787525)) (node (lf 26941055082509) (lf 6346382602065745772560) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 14362001480) (lf 7047159881) (lf 7047159881)) (node (lf 7047274535) (lf 747682760361295894) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 3424599) (lf 936830091722620948) (lf 14161191059)) (node (lf 64324987412517) (lf 1134986279256653840) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 7527055302971760164908) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 8590327835) (lf 17114718443) (lf 17114718443))) (node (node (lf 48932092846103) (lf 3244417) (lf 891802890870849572) (lf 48932092846103)) (node (lf 1405158271937331224) (lf 963853888912949272) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691760790363645214744) (lf 9371954895824997842998) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577650871) (lf 5239505895649074839560) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7305658333200028598407) (lf 3260681) (lf 9076842994153359736840) (lf 7305658333200028598407)) (node (lf 10846928735012479320070) (lf 918828892922937388) (lf 7969930297422576746566) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 16912810108) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 936833944040112140) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3154239495) (lf 3506487) (lf 7305649321597894688782) (lf 3154239495)) (node (lf 1062952877763674276) (lf 105562780467216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448843) (lf 138553498501216) (lf 5436448843) (lf 5436448843)) (node (lf 15503777959) (lf 90170355744804) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190675) (lf 3490145) (lf 8781541973183208931348) (lf 99516071190675)) (node (lf 103915996881045) (lf 8264843990133075312664) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 954857684640268332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15973810384) (lf 936857584546742342) (lf 15973810384) (lf 15973810384))) (node (node (lf 119309428007063) (lf 954852740864573456) (lf 8781587017975575740452) (lf 119309428007063)) (node (lf 12416622745) (lf 10469572636) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 9298167925027583557696) (lf 778323) (lf 778323)) (node (lf 15638143161) (lf 8707502788712033533960) (lf 15638143161) (lf 15638143161)))))) (node (node (node (node (node (lf 155653) (lf 135255501242552) (lf 6789068426640514777096) (lf 155653)) (node (lf 828746454143238280) (lf 10939990040) (lf 8781623046772594769956) (lf 828746454143238280)) (node (lf 7084382990303170461848) (lf 138548935098396) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 104576584825608356753915930) (lf 1135030259721961544) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9740205138888510980100) (lf 3178765) (lf 1098953084459974664) (lf 9740205138888510980100)) (node (lf 100617059377319) (lf 107214061240366) (lf 9076734941847163109446) (lf 100617059377319)) (node (lf 4362543153) (lf 105564659515436) (lf 4362543153) (lf 4362543153)) (node (lf 123709823844560) (lf 1062934733606715404) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 79174434898054) (lf 3359035) (lf 9076536752677232869390) (lf 79174434898054)) (node (lf 26941189349415) (lf 123154966773776) (lf 26941189349415) (lf 26941189349415)) (node (lf 7315496973) (lf 864785697729937452) (lf 7315496973) (lf 7315496973)) (node (lf 1621353597059760200) (lf 936838892849070116) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339658901) (lf 3309923) (lf 9002947938064399990804) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 95667712540696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990910679573217428) (lf 9371864818334892130348) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 111830139851395719213236274) (lf 1130531063107223622) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1597579) (lf 114852675792889672658288700) (lf 9076473698983914684424) (lf 1597579)) (node (lf 121506572181645) (lf 89620667236380) (lf 972868787567788070) (lf 121506572181645)) (node (lf 1564827) (lf 7527046286976412385308) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 138005084799003) (lf 1810525) (lf 1810525))) (node (node (lf 756688309946753156) (lf 3391773) (lf 8559955859918876213260) (lf 756688309946753156)) (node (lf 128104447402149) (lf 1144021520621748288) (lf 8560262142076933308496) (lf 128104447402149)) (node (lf 1459212463857270788) (lf 138550143057966) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1892515) (lf 1130512367651176462) (lf 1892515) (lf 1892515))) (node (node (lf 1140957193) (lf 3293509) (lf 9076689875064563744782) (lf 1140957193)) (node (lf 1071961176664260774) (lf 9371720687753653223440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449747471) (lf 1008905283852566580) (lf 7449747471) (lf 7449747471)) (node (lf 16040943819) (lf 972868789379727398) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832446984211) (lf 3178869) (lf 891795194289455126) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 92369177870360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 8265096203806836424750) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576213) (lf 1071971070926241872) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000343173) (lf 1148555360443678942) (lf 7674674271766769500168) (lf 10000343173)) (node (lf 1297089473536000016) (lf 14228414548) (lf 108860241657904) (lf 1297089473536000016)) (node (lf 8389107765) (lf 7822284264148849655836) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1130512367248523272) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3309863) (lf 1062926485121531916) (lf 42334217805837)) (node (lf 11745468587) (lf 756688309945827344) (lf 9076861061328427384936) (lf 11745468587)) (node (lf 7047028807) (lf 138550679928886) (lf 7047028807) (lf 7047028807)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733))) (node (node (lf 936828446616682632) (lf 3457359) (lf 7674521155976508391444) (lf 936828446616682632)) (node (lf 12282405043) (lf 9297978747454954586128) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 116559507521608) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906676909) (lf 138002668585008) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870385950048390) (lf 3473789) (lf 891795198181949462) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 9371756720948718764056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9371900851529957670964) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390102) (lf 1130538761970434152) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4765048839) (lf 3260675) (lf 8781587002582412951560) (lf 4765048839)) (node (lf 99517145063557) (lf 116559508168788) (lf 8560226100085774745656) (lf 99517145063557)) (node (lf 4362592311) (lf 9372080982320913285148) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 698136016963354636) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3309873) (lf 1044912087954685964) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 702640711539064848) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 117661435084876) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1130512368188047382) (lf 7986798631) (lf 7986798631))) (node (node (lf 29138736029715) (lf 3342681) (lf 81372450783252) (lf 29138736029715)) (node (lf 64324987297813) (lf 9298113855443775946768) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 9297969755648862617644) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 936849887965347896) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945329673) (lf 10939924496) (lf 8560118002699601379364) (lf 48929945329673)) (node (lf 106115288719529) (lf 9298122867041077215256) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441764505) (lf 7822338327135587500096) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310192311) (lf 7305541231908302716936) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 9518673074317735018500) (lf 1040507) (lf 8559955857719852957704) (lf 9518673074317735018500)) (node (lf 972878684850667656) (lf 878307490654584856) (lf 972868784883105830) (lf 972878684850667656)) (node (lf 516123) (lf 810740302372831260) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 8265105227498765598796) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432583) (lf 3162383) (lf 7305550241306580729868) (lf 84122371432583)) (node (lf 127005875314855) (lf 1144009973803499566) (lf 8781623065464292442182) (lf 127005875314855)) (node (lf 96718788228421268288241712) (lf 117659287601196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 843811) (lf 85221547442188) (lf 843811) (lf 843811))) (node (node (lf 95667109314694) (lf 3506491) (lf 828740400520232974) (lf 95667109314694)) (node (lf 61026184060967) (lf 783718703803252752) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 819750800967778350) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908967) (lf 1044925283906158628) (lf 1908967) (lf 1908967))) (node (node (lf 117110136316053) (lf 3228009) (lf 9076843000750429503508) (lf 117110136316053)) (node (lf 31339772796967) (lf 10201137176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716052) (lf 7084360467899201519662) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1089541) (lf 1139548161054703836) (lf 7969732104954111623176) (lf 1089541)) (node (lf 990895282651873420) (lf 1597608) (lf 1071947979370119206) (lf 990895282651873420)) (node (lf 2056371) (lf 9297933718055750565916) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 698139315229851656) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597722763) (lf 3211553) (lf 7305649320498383061004) (lf 9597722763)) (node (lf 101716168319113) (lf 963882481382768716) (lf 9003056057440805912656) (lf 101716168319113)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1044920335231418382) (lf 1990819) (lf 1990819))) (node (node (lf 5435957261) (lf 3227975) (lf 8560262105793049591822) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 7822203192758487072784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407054918) (lf 954863187835650102) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68726792478797) (lf 1062940781927301158) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615582834835) (lf 3162487) (lf 7969822184643240591382) (lf 100615582834835)) (node (lf 101717107859607) (lf 1008898685709058072) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 8264961099116549947444) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 1044953871208480856) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074183301) (lf 9408965512754617893054) (lf 8781478916191355863048) (lf 11074183301)) (node (lf 352291) (lf 15033983072) (lf 1071975465952673840) (lf 352291)) (node (lf 12953559221) (lf 918820090991411228) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 1130522262853320712) (lf 16980353181) (lf 16980353181))) (node (node (lf 86321394720907) (lf 3440941) (lf 828739305840508940) (lf 86321394720907)) (node (lf 15772016811) (lf 684626313029550096) (lf 1108015259296120940) (lf 15772016811)) (node (lf 44535120453641) (lf 116561118134336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1044920335634071572) (lf 15906676901) (lf 15906676901))) (node (node (lf 114358941221000) (lf 3391829) (lf 9076473705580984451092) (lf 114358941221000)) (node (lf 16308953267) (lf 8265006115321614434320) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 963882481718313036) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590605) (lf 138004279394352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301653) (lf 3383707) (lf 8707908120375079010326) (lf 31337759301653)) (node (lf 35737953558581) (lf 7527136356769936703512) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 7822284278442500816950) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 1130537662727225452) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 8560262102494514708488) (lf 13355786375)) (node (lf 125906229502117) (lf 138549740724348) (lf 9076770962947600744504) (lf 125906229502117)) (node (lf 8523341879) (lf 12215189558) (lf 8523341879) (lf 8523341879)) (node (lf 70925010280529) (lf 747682759690207244) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 6051198666989325418510) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 9297861653864642740240) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 117661971955796) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 1130522263792844822) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3473755) (lf 8560117993903508357140) (lf 29139004497941)) (node (lf 101716973740197) (lf 85772107743256) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433491) (lf 864785691287486508) (lf 7852433491) (lf 7852433491)) (node (lf 16040960209) (lf 1044936279022436408) (lf 16040960209) (lf 16040960209))) (node (node (lf 5973155865) (lf 878297594512916496) (lf 8560181053094384680996) (lf 5973155865)) (node (lf 12416639145) (lf 9372080980121890029592) (lf 12416639145) (lf 12416639145)) (node (lf 15101272277) (lf 9371864829330008408128) (lf 15101272277) (lf 15101272277)) (node (lf 16577896633) (lf 8707493781512778776584) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1335429) (lf 2089211) (lf 9076464691784659927048) (lf 1335429)) (node (lf 1286299) (lf 963877532842246168) (lf 7969885243834116915238) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 954855490448949276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 8265105231896812109908) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454789) (lf 3522833) (lf 8707502790911056789516) (lf 92918464454789)) (node (lf 127005875298439) (lf 105564055601216) (lf 9003056051943247773766) (lf 127005875298439)) (node (lf 12953567420) (lf 98967723868206) (lf 12953567420) (lf 12953567420)) (node (lf 1892581) (lf 747682759824424974) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3408193) (lf 1071934784022118414) (lf 26939175854093)) (node (lf 61026049810447) (lf 918826692624613392) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132620) (lf 1008901985317683246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241449) (lf 90170356400164) (lf 15638241449) (lf 15638241449))) (node (node (lf 6641530511650192507012) (lf 3506539) (lf 6125057705276382412822) (lf 6641530511650192507012)) (node (lf 65425170178103) (lf 123155503644696) (lf 65425170178103) (lf 65425170178103)) (node (lf 48934106488855) (lf 7896026214343152943150) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1130538759688732742) (lf 2007157) (lf 2007157)))) (node (node (node (lf 73733) (lf 9335178535360133824700) (lf 747672313524437000) (lf 73733)) (node (lf 6509797401) (lf 12080930868) (lf 1062950674377408560) (lf 6509797401)) (node (lf 9224227824150015983770) (lf 810733699665920028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 738675560167014408) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3227941) (lf 7305658327697637818380) (lf 13624270987)) (node (lf 828755251310133384) (lf 1135023667417153620) (lf 8707908156658962727000) (lf 828755251310133384)) (node (lf 127008023044231) (lf 138550545711156) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 1130534357884059662) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398537) (lf 3375437) (lf 972855593428254734) (lf 44533509398537)) (node (lf 35737416605713) (lf 7527082309176361648144) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 105564391145536) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 1130538757541249062) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118209782161559) (lf 3342711) (lf 828744803398647830) (lf 118209782161559)) (node (lf 135801968418967) (lf 7527046284777389129752) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9371810779537410097204) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 1130538760896692312) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1543577607) (lf 70926889394241) (lf 8560181037701221892104) (lf 1543577607)) (node (lf 1466531) (lf 107213927809068) (lf 1108015258624950320) (lf 1466531)) (node (lf 12685058221) (lf 7822338307344378200092) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1130533257969762312) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093899) (lf 3359023) (lf 8707754992490189996044) (lf 112710479093899)) (node (lf 26941055131661) (lf 9371630615761105649680) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973352521) (lf 139650862661696) (lf 5973352521) (lf 5973352521)) (node (lf 7449944167) (lf 1098963531162615828) (lf 7449944167) (lf 7449944167))) (node (node (lf 5570224147) (lf 3539285) (lf 7674584206371291693076) (lf 5570224147)) (node (lf 31339638579237) (lf 954842291477479440) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734800) (lf 1008923975550238806) (lf 123159329734800) (lf 123159329734800)) (node (lf 1957999) (lf 134150821412912) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 3506559) (lf 7305658340891777351716) (lf 5972893719)) (node (lf 11511056563710617616408) (lf 9298023787849274884120) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48933972287513) (lf 8265060179407863906358) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114783927) (lf 1130538762238869612) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 9076770936559321677832) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 878297596391964716) (lf 1062950675720011832) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 14228455508) (lf 17114341567) (lf 17114341567)) (node (lf 106390194929471084095537232) (lf 1130504670935449612) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1171471) (lf 3359031) (lf 6125057700878335901710) (lf 1171471)) (node (lf 130304812884133) (lf 95667175669776) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 123159664394326) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 1071939182068457494) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 7674737328758622568468) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 702645109585575960) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 9298023798844391161900) (lf 64327403610133) (lf 64327403610133)) (node (lf 15973843176) (lf 1130537659237564472) (lf 15973843176) (lf 15973843176))) (node (node (lf 119307280507029) (lf 89619861930000) (lf 7969930278730879074340) (lf 119307280507029)) (node (lf 12953526453) (lf 98966515908636) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627905638552) (lf 8265105220901695832128) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16443580633) (lf 7674485120582419595272) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1335431) (lf 70926889558125) (lf 7674521149379438624776) (lf 1335431)) (node (lf 1946329101) (lf 13087506460) (lf 936839990548758566) (lf 1946329101)) (node (lf 1548443) (lf 6641602571436743295004) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 9372081019704308629600) (lf 1728667) (lf 1728667))) (node (node (lf 684626317392527492) (lf 3277079) (lf 6789068428839538032652) (lf 684626317392527492)) (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 1062958372301406278) (lf 8486322021408760414342)) (node (lf 1663171) (lf 112161863598126) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 828747553117241358) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898505) (lf 3178821) (lf 7674737325460087685134) (lf 44531361898505)) (node (lf 131403384971431) (lf 6641602564839673528336) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747531) (lf 98967321378868) (lf 7449747531) (lf 7449747531)) (node (lf 109412288176133265261412394) (lf 891803996086911014) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7674584207470803320854) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 783718704340123672) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 8265006131814288850990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724904574675183108148) (lf 1130522267685158992) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483200005) (lf 115457138711704186634747966) (lf 972852292208689160) (lf 2483200005)) (node (lf 4362280977) (lf 1335368) (lf 1044943972181000240) (lf 4362280977)) (node (lf 4362575901) (lf 7527091322972686172188) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 137997836484616) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932939) (lf 3162407) (lf 891789696731316236) (lf 42333143932939)) (node (lf 1044936279962452104) (lf 1144031966183538774) (lf 9076861052532334362712) (lf 1044936279962452104)) (node (lf 1035945575395639430) (lf 112162400469046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 747682760227078164) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059469) (lf 3490125) (lf 1071934785230585870) (lf 114908697059469)) (node (lf 1369129474381414416) (lf 9371756716550672252944) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6510223433) (lf 1008911880922333248) (lf 6510223433) (lf 6510223433)) (node (lf 15906726061) (lf 138001057775664) (lf 15906726061) (lf 15906726061))) (node (node (lf 963853893275631750) (lf 3375485) (lf 8707754997987748134934) (lf 963853893275631750)) (node (lf 135801968320663) (lf 7084360455804573614104) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1008905279020531764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 1071984265065775208) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 891787501600555016) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 98967322124340) (lf 7969885253729721565240) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 8265096193911231774748) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 1107970729612066824) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293082253) (lf 3522863) (lf 8560262104693537964044) (lf 95118293082253)) (node (lf 59926672416805) (lf 6420169578360718196752) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973286921) (lf 15033172040) (lf 5973286921) (lf 5973286921)) (node (lf 7986864231) (lf 85222217875478) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013723795) (lf 3490135) (lf 972858889278455828) (lf 12013723795)) (node (lf 33538930286613) (lf 7822338300747308433424) (lf 33538930286613) (lf 33538930286613)) (node (lf 16309199059) (lf 7084360466799689891884) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 10402922544) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677893641) (lf 3342721) (lf 936838887815643172) (lf 1677893641)) (node (lf 1405158271937314840) (lf 1008889885857742872) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691792317210438467608) (lf 954868679756546112) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310421719) (lf 5460866824533992112136) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1122313) (lf 3293449) (lf 1044909888931430408) (lf 1122313)) (node (lf 10847144912193109418018) (lf 918841537910636588) (lf 8560226107782356140102) (lf 10847144912193109418018)) (node (lf 1144019871287656622) (lf 17047027838) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1013431976714764496) (lf 972862741059141644) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9961448974183116652550) (lf 3178809) (lf 7674584203072756809742) (lf 9961448974183116652550)) (node (lf 1062944631225090188) (lf 9664266256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167996941) (lf 139653010145376) (lf 5167996941) (lf 5167996941)) (node (lf 9076870068535266164902) (lf 828752501791981604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 3514795) (lf 9002902902068126203924) (lf 117108257235091)) (node (lf 134702322458773) (lf 9297861658262689251352) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 1008900880974020652) (lf 119311307530389) (lf 119311307530389)) (node (lf 15839592656) (lf 1130517868967493702) (lf 15839592656) (lf 15839592656))) (node (node (lf 101715094446217) (lf 954870333050617872) (lf 9002947946860493013028) (lf 101715094446217)) (node (lf 106115288604825) (lf 112160655638556) (lf 106115288604825) (lf 106115288604825)) (node (lf 778267) (lf 9371954901322555981888) (lf 778267) (lf 778267)) (node (lf 135256306680024) (lf 639585922467348488) (lf 135256306680024) (lf 135256306680024)))))) (node (node (node (node (node (lf 286725) (lf 134155989614776) (lf 7305577260705321746440) (lf 286725)) (node (lf 972861642219094152) (lf 13087473688) (lf 9076770951952484466724) (lf 972861642219094152)) (node (lf 499763) (lf 139648446742556) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1144037459110920264) (lf 1827037) (lf 1827037))) (node (node (lf 9740205143286557491204) (lf 3195149) (lf 6051171644292049518604) (lf 9740205143286557491204)) (node (lf 96218610196615) (lf 918829992434565166) (lf 936857582734803014) (lf 96218610196615)) (node (lf 70922862534705) (lf 11543314476) (lf 70922862534705) (lf 70922862534705)) (node (lf 843877) (lf 1071941932861472780) (lf 843877) (lf 843877))) (node (node (lf 783705509597364358) (lf 3391803) (lf 738668412804562958) (lf 783705509597364358)) (node (lf 26941189349391) (lf 138548129792016) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 94569274867756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 936838890701586468) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525703317) (lf 3342691) (lf 936830094944108564) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 8265096202707324796972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1062958374113345606) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335443) (lf 114852675792889672121417788) (lf 675614719486377992) (lf 1335443)) (node (lf 846763051944411276) (lf 954852741669879836) (lf 8707908129171172032550) (lf 846763051944411276)) (node (lf 2056383) (lf 7822194192156302082076) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 698134917183275016) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3473693) (lf 675616913140924428) (lf 1138699)) (node (lf 101716168335497) (lf 112155286896675) (lf 9076770976141740277840) (lf 101716168335497)) (node (lf 1459221259950292996) (lf 100067638165556) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1990891) (lf 936833944174329870) (lf 1990891) (lf 1990891))) (node (node (lf 26939175837705) (lf 3342661) (lf 891790800135438350) (lf 26939175837705)) (node (lf 1071952929991475342) (lf 7084333429808762830864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449698375) (lf 864791195288076342) (lf 7449698375) (lf 7449698375)) (node (lf 16040943787) (lf 1130522264866586662) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777027746147745798) (lf 3195253) (lf 972859988790083606) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 918826693161484312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 9298167915131978907694) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 1130534362313244752) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074084997) (lf 1148555360443678910) (lf 7969822176946659196936) (lf 11074084997)) (node (lf 10625756967207180632080) (lf 14228676692) (lf 1044949469739221040) (lf 10625756967207180632080)) (node (lf 4094009373) (lf 8265006121918684200988) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 936833943771676680) (lf 14832803997) (lf 14832803997))) (node (node (lf 80999653353768227677749252) (lf 3326247) (lf 76974404272140) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 6346364587667236257808) (lf 1108013060272865384) (lf 11611234443)) (node (lf 4899528713) (lf 139650191573046) (lf 4899528713) (lf 4899528713)) (node (lf 16443580645) (lf 936833944576983060) (lf 16443580645) (lf 16443580645))) (node (node (lf 936828446616682632) (lf 3539279) (lf 7969669061156398088212) (lf 936828446616682632)) (node (lf 12148170899) (lf 864770298124697616) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 117659019165768) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980484301) (lf 118757658394672) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 3506557) (lf 8560226081394077073430) (lf 1253401)) (node (lf 9076653869361651826838) (lf 819738699897421848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 9371954894725486215220) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390070) (lf 138004279591016) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9002947931467330224136) (lf 9597689991)) (node (lf 125906229469349) (lf 116561320149076) (lf 936849886153408568) (lf 125906229469349)) (node (lf 4362592303) (lf 11544100908) (lf 4362592303) (lf 4362592303)) (node (lf 6510338137) (lf 698139315498287116) (lf 6510338137) (lf 6510338137))) (node (node (lf 112711552966797) (lf 3326257) (lf 9076861010750892507148) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 7526974222785304559632) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 123158993305676) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 936833944711200790) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 3359067) (lf 7305739396888977145876) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 9298167898639304491024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 7084369473998944649260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203773452463) (lf 1130517868027969592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48932092846101) (lf 13087408144) (lf 828752499980042276) (lf 48932092846101)) (node (lf 106115288719513) (lf 9371909843336049639448) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272279) (lf 7896125303430559924288) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 7674476113383164837896) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1106053) (lf 1007731) (lf 8707529810309797806088) (lf 1106053)) (node (lf 972878684850651272) (lf 89620398800920) (lf 91268055433254) (lf 972878684850651272)) (node (lf 417835) (lf 864783497901375516) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 9298167931624653324364) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454791) (lf 3244303) (lf 7674485122781442850828) (lf 92918464454791)) (node (lf 100617059360903) (lf 864790095440904244) (lf 9076770970644182138950) (lf 100617059360903)) (node (lf 106115624304824) (lf 123156845821996) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 698140415144149006) (lf 942187) (lf 942187))) (node (node (lf 1187857) (lf 3522875) (lf 891790796242944014) (lf 1187857)) (node (lf 34637904994319) (lf 819747500822282256) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062970472298815690) (lf 864786797241565230) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638257833) (lf 1062939682415673380) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516339626117) (lf 3260777) (lf 1044916486001197076) (lf 99516339626117)) (node (lf 31339772796951) (lf 112160387203096) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 810743595270570030) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1098987171132375110) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 1139548161054703804) (lf 7305658325498614562824) (lf 872488965)) (node (lf 8117414155484147122316) (lf 11544059948) (lf 891813885987192880) (lf 8117414155484147122316)) (node (lf 1400987) (lf 9371720694350722990108) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1130484879457419272) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3244321) (lf 7674584201973245181964) (lf 11476770955)) (node (lf 128105521160357) (lf 1144026466477916236) (lf 9076843033735778336848) (lf 128105521160357)) (node (lf 5839069255) (lf 116560312827956) (lf 5839069255) (lf 5839069255)) (node (lf 8929278100447367282850) (lf 1130531059349127182) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398541) (lf 3260743) (lf 8781623034677966864398) (lf 44533509398541)) (node (lf 35737416622125) (lf 7895990169053459496976) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322848423588385046542) (lf 963870387090407478) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792233005) (lf 1071947981182058534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879251) (lf 3252619) (lf 8560117995003019984918) (lf 118207768879251)) (node (lf 135802102669479) (lf 1134999475275661336) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 7527136372163099492404) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547861) (lf 1130531064315183192) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 738671712145571973) (lf 70927023841377) (lf 828737106817253384) (lf 738671712145571973)) (node (lf 1351843) (lf 16912769148) (lf 1108004263508508720) (lf 1351843)) (node (lf 12953559213) (lf 954848888547246108) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1044920334828765192) (lf 1826911) (lf 1826911))) (node (node (lf 95117487743115) (lf 3457325) (lf 7674737324360576057356) (lf 95117487743115)) (node (lf 8633859947400709554314) (lf 7822104113566684741648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130531059751780372) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 3424597) (lf 675621316556144660) (lf 1204243)) (node (lf 16308920467) (lf 9298023783451228373008) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 1008918477992099916) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127590573) (lf 129752774836272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 48929945346069) (lf 3408255) (lf 9076843001849941131286) (lf 48929945346069)) (node (lf 31339772813337) (lf 7822284261949826400280) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 8265006136212335362102) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880247) (lf 1108015258624950299) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 8707836055084459556872) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 138551552704636) (lf 972878683172438072) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 12886278208) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 85221546786828) (lf 6510288977) (lf 6510288977))) (node (node (lf 7527046286980976582794) (lf 3473717) (lf 6051207674188580175886) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 9371648630159615164432) (lf 130303739125925) (lf 130303739125925)) (node (lf 876619) (lf 123159530176596) (lf 876619) (lf 876619)) (node (lf 15638257831) (lf 1044920335768289302) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3490139) (lf 8707691946493453205524) (lf 46731190542357)) (node (lf 99517816152213) (lf 6346382606463792283672) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933397) (lf 7822284272944942678060) (lf 5704933397) (lf 5704933397)) (node (lf 16040927441) (lf 1130531062167699512) (lf 16040927441) (lf 16040927441))) (node (node (lf 48932092846089) (lf 810737552788455440) (lf 9002902910864219226148) (lf 48932092846089)) (node (lf 12416639129) (lf 11275567132) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 7896161332227578953792) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577798361) (lf 6051171642093026263048) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 1597573) (lf 2056435) (lf 666607520231620616) (lf 1597573)) (node (lf 1269907) (lf 1135014318682636312) (lf 8560181054193896308774) (lf 1269907)) (node (lf 1564861) (lf 1008898685977493532) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 9298167936022699835476) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325701) (lf 3195157) (lf 8781289767206029213708) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 107215269199936) (lf 9076843028238220197958) (lf 6715398561535624495238)) (node (lf 12953567416) (lf 100067235512366) (lf 12953567416) (lf 12953567416)) (node (lf 1925349) (lf 1130494775464869902) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3473729) (lf 78073915899918) (lf 44531361898509)) (node (lf 61026049777679) (lf 954855489643642896) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 1144009974139043886) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638241449) (lf 91269867372582) (lf 15638241449) (lf 15638241449))) (node (node (lf 7822122132367603810436) (lf 3195245) (lf 738672805482364950) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 138548666662936) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 8264961095818015064110) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 108862054072390) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409392645) (lf 2089087) (lf 828737101985349640) (lf 1409392645)) (node (lf 4362313745) (lf 12215148598) (lf 101163660148784) (lf 4362313745)) (node (lf 1548349) (lf 7527082315773431414812) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 747682759421771784) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 8560036924712169029644) (lf 7453250302387237781643)) (node (lf 1044936279962468516) (lf 1144030866671910996) (lf 8781695132953935151192) (lf 1044936279962468516)) (node (lf 126458200121538) (lf 139650057355316) (lf 126458200121538) (lf 126458200121538)) (node (lf 860261) (lf 1130538755930636302) (lf 860261) (lf 860261))) (node (node (lf 5436219409) (lf 3391821) (lf 8707908115977032499214) (lf 5436219409)) (node (lf 1369129474381430828) (lf 7822230214356251344912) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436448841) (lf 918839888374759488) (lf 5436448841) (lf 5436448841)) (node (lf 13429788191944442740780) (lf 91269868027942) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 118209782145171) (lf 3449251) (lf 7674737329858134196246) (lf 118209782145171)) (node (lf 105015642742935) (lf 7084333434206809341976) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 918833285130944564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461493) (lf 118757658722392) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617319431) (lf 1729453183866765376) (lf 8707754990291166740488) (lf 2617319431)) (node (lf 1351717) (lf 95668787241006) (lf 129750962896944) (lf 1351717)) (node (lf 12685058205) (lf 8265060165114212745244) (lf 12685058205) (lf 12685058205)) (node (lf 778327) (lf 1071941932593037320) (lf 778327) (lf 778327))) (node (node (lf 86321394720901) (lf 3408175) (lf 9076689873965052117004) (lf 86321394720901)) (node (lf 59926403964965) (lf 85771570872336) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047094345) (lf 13690830920) (lf 7047094345) (lf 7047094345)) (node (lf 7986815079) (lf 738675561106538518) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3359063) (lf 828743699055116308) (lf 10134659219)) (node (lf 31339638579221) (lf 963849490866438160) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 1144037461929738336) (lf 1728595) (lf 1728595)) (node (lf 8523735147) (lf 138005084799024) (lf 8523735147) (lf 8523735147))) (node (node (lf 31337759301641) (lf 3539327) (lf 7674593222366639472676) (lf 31337759301641)) (node (lf 1405158271937331252) (lf 9371810764144247308312) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287234073) (lf 7896161326730020814902) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781975) (lf 1099009161364930670) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355901063) (lf 3211529) (lf 972852294893371400) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 878307491996762156) (lf 1071957874974769208) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 14362673238) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 891797947766325260) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3154255887) (lf 3408183) (lf 738668407435853838) (lf 3154255887)) (node (lf 130303739076749) (lf 98965710602256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 138552827412566) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 1130534358420930582) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840614172431630340) (lf 3408225) (lf 7969885233938512265236) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 7526974227183351070744) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241820693) (lf 9371810775139363586092) (lf 6241820693) (lf 6241820693)) (node (lf 130857723298000) (lf 101163660148763) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 101715094462601) (lf 107212047974416) (lf 8560226089090658467876) (lf 101715094462601)) (node (lf 101716973658265) (lf 100066027552796) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 9298122889031309770816) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 7969633025762309292040) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1597575) (lf 70926889492541) (lf 7969669054559328321544) (lf 1597575)) (node (lf 4093878285) (lf 783715955829489692) (lf 8560262118987189125158) (lf 4093878285)) (node (lf 2056381) (lf 6715389547731715719196) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 137998641618964) (lf 2056395) (lf 2056395))) (node (node (lf 756683911430455428) (lf 3293463) (lf 7305577262904345001996) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 963877535526600768) (lf 1071965571556163654) (lf 8486322024707295297670)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130504671069667342) (lf 1925351) (lf 1925351))) (node (node (lf 3288473615) (lf 3195205) (lf 7969885230639977381902) (lf 3288473615)) (node (lf 131404458746023) (lf 7084324422609508073488) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449747527) (lf 918833291304992820) (lf 7449747527) (lf 7449747527)) (node (lf 16040960235) (lf 1130512369261789222) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 8560027923010472411158) (lf 7822230220957885309060)) (node (lf 34638307581975) (lf 810740302104395800) (lf 34638307581975) (lf 34638307581975)) (node (lf 103366625961301253300994070) (lf 9371810776238875213870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549875) (lf 1044949473161969744) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 172037) (lf 115457138711704186634616894) (lf 1044909887320358920) (lf 172037)) (node (lf 6509764625) (lf 1597512) (lf 1062958370958917680) (lf 6509764625)) (node (lf 8389140541) (lf 8264961085922410414108) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 828747552714588168) (lf 16980386013) (lf 16980386013))) (node (node (lf 24740957921293) (lf 3211559) (lf 936825693676109836) (lf 24740957921293)) (node (lf 1400875) (lf 1144052856904466556) (lf 1062968267906056280) (lf 1400875)) (node (lf 1035945575395639430) (lf 116560447045686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958565) (lf 85222083657748) (lf 958565) (lf 958565))) (node (node (lf 114908697059465) (lf 3539277) (lf 675621311187435540) (lf 114908697059465)) (node (lf 1466419) (lf 7527091316375616405520) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 1135012670488936512) (lf 5436416017) (lf 5436416017)) (node (lf 139104127639725) (lf 108862053597232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386017198226) (lf 3391869) (lf 8781541974282720559126) (lf 963870386017198226)) (node (lf 7010591510958326464662) (lf 810731500642664472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 7822338320538517733428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 1130534363923857512) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 7969930263337716285448) (lf 4764852231)) (node (lf 99517413531813) (lf 107215269986368) (lf 8560181064089500958776) (lf 99517413531813)) (node (lf 16980091037) (lf 9298122869240100470812) (lf 16980091037) (lf 16980091037)) (node (lf 17114603743) (lf 1130538755527983112) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479126669) (lf 3178801) (lf 9076770938758344933388) (lf 112710479126669)) (node (lf 33538393350157) (lf 6641530507245635469328) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028745) (lf 16912449608) (lf 7047028745) (lf 7047028745)) (node (lf 7449927751) (lf 137998776008726) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 3178841) (lf 1044916484390125588) (lf 14161207443)) (node (lf 31339638464533) (lf 9298077826646756917264) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 7527082324569524437036) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 16845373488) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 734170311808974864) (lf 1044925280483147812) (lf 3825410069)) (node (lf 106115288719541) (lf 7822338305145354944536) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210304249880) (lf 963875879145504832) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310421687) (lf 5534653800828964536328) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 40133852274697) (lf 3326217) (lf 9076861008551869251592) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 864786796906020910) (lf 8707800060372300988486) (lf 10847144907794593103878)) (node (lf 1581121) (lf 95669054717996) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 1130522263121756172) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96216999387275) (lf 3211577) (lf 7969732108252646506510) (lf 96216999387275)) (node (lf 1062952877763674252) (lf 112159850332176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315529805) (lf 139654889193596) (lf 7315529805) (lf 7315529805)) (node (lf 1908841) (lf 891802896575283236) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 3539297) (lf 9076689878363098628116) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 9371648634557661675544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 7822338316140471222316) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 972886381565771846) (lf 1990771) (lf 1990771))) (node (node (lf 119307280490633) (lf 963849490866135056) (lf 9076734923155465437220) (lf 119307280490633)) (node (lf 12953526441) (lf 116558702215196) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 9372081002112122585152) (lf 680011) (lf 680011)) (node (lf 135256306679992) (lf 5534689829625983565832) (lf 135256306679992) (lf 135256306679992)))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 7674512142180183867400) (lf 90119)) (node (lf 972878684850667668) (lf 92369916723224) (lf 972867688056160292) (lf 972878684850667668)) (node (lf 499739) (lf 774711505353801756) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 9298113888429124780108) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143287027277830) (lf 3244301) (lf 6124958620587021942796) (lf 9740205143287027277830)) (node (lf 127005338443943) (lf 918841538044854318) (lf 8560262136579375169606) (lf 127005338443943)) (node (lf 8657575993) (lf 112161729380396) (lf 8657575993) (lf 8657575993)) (node (lf 942181) (lf 1098963530625744908) (lf 942181) (lf 942181))) (node (node (lf 95667176464522) (lf 3440955) (lf 7969741115451901263886) (lf 95667176464522)) (node (lf 34637904994343) (lf 139647641436176) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 918828893258481708) (lf 114912724082829) (lf 114912724082829)) (node (lf 197919140266056) (lf 1130517866685792292) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 99516071190661) (lf 3178857) (lf 8560262109091584475156) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 100065759117336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070630109332) (lf 8265105209906579554348) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662547) (lf 1130533262130511942) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597587) (lf 114852565098911132447113276) (lf 7305649318299359805448) (lf 1597587)) (node (lf 990878240020267148) (lf 1134996726765027356) (lf 9076843010646034153510) (lf 990878240020267148)) (node (lf 1466539) (lf 7895981168451274506268) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 698136016694919176) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3490077) (lf 7305586270103599759372) (lf 1006739467)) (node (lf 128105521160359) (lf 112163272884296) (lf 972891877311971408) (lf 128105521160359)) (node (lf 1459221260487163908) (lf 105565196386356) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1925315) (lf 972862741193359374) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3162439) (lf 7969930266636251168782) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 783705504831881232) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449862215) (lf 100066833006646) (lf 7449862215) (lf 7449862215)) (node (lf 9224444023324234301610) (lf 1044926383417786406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546404981246148614) (lf 3277173) (lf 7305739397988488773654) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 954855490180513816) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 9371954891426951331886) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549861) (lf 114357799878683) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10000375941) (lf 1148555360443547838) (lf 8560117987306438590472) (lf 10000375941)) (node (lf 303139) (lf 14362632278) (lf 1044953867785797680) (lf 303139)) (node (lf 8389107757) (lf 9298023790048298139676) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1130517864806744072) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000833945388945089052676) (lf 3375405) (lf 7305739392490930634764) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 6641512492847125954576) (lf 9076870070726705397868) (lf 15772000427)) (node (lf 48933703852103) (lf 12885491776) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1130517865612050452) (lf 15638241445) (lf 15638241445))) (node (node (lf 114358941237388) (lf 3244369) (lf 8559964871516177481748) (lf 114358941237388)) (node (lf 16308936883) (lf 7527136352371890192400) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 123156577386568) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980484269) (lf 138003205521456) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 3539325) (lf 936831194455736342) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8264961083723387158552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 864791188845625398) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798700558169410289718) (lf 1071986464089030764) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 9076734907762302648328) (lf 10134560903)) (node (lf 125905424130181) (lf 117660831776854) (lf 8560262128882793775160) (lf 125905424130181)) (node (lf 8523358271) (lf 11678318638) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 698140415009931276) (lf 6510338129) (lf 6510338129))) (node (node (lf 6346382602072256233604) (lf 3375413) (lf 1062926486464200716) (lf 6346382602072256233604)) (node (lf 90673421238059478307651596) (lf 7822122127965194256400) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 630859) (lf 138552156323916) (lf 630859) (lf 630859)) (node (lf 16040927463) (lf 1130517865746268182) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190509587) (lf 3391835) (lf 7674674278363839266836) (lf 46731190509587)) (node (lf 93091568025198314593337380) (lf 9371954874934276915216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 7527091331768779194412) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 972878684984377400) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410057) (lf 92369916657680) (lf 7674737337554715590692) (lf 3825410057)) (node (lf 12953526455) (lf 9298167903037351002136) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 8265060184905422045248) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577896681) (lf 7969624018563054534664) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1138821) (lf 1007723) (lf 8781316786604770230280) (lf 1138821)) (node (lf 1269787) (lf 918823944382414872) (lf 828753599491670054) (lf 1269787)) (node (lf 417819) (lf 92369446305820) (lf 417819) (lf 417819)) (node (lf 1827027) (lf 9371954907919625748556) (lf 1827027) (lf 1827027))) (node (node (lf 92919001325703) (lf 3375377) (lf 7969633027961332547596) (lf 92919001325703)) (node (lf 127005875364007) (lf 1135014320561684532) (lf 972886379753832518) (lf 127005875364007)) (node (lf 106115624304824) (lf 138550008840236) (lf 106115624304824) (lf 106115624304824)) (node (lf 942115) (lf 1130485979371716622) (lf 942115) (lf 942115))) (node (node (lf 9346855575561) (lf 3350935) (lf 936826793187737614) (lf 9346855575561)) (node (lf 61026184060943) (lf 864783497096069136) (lf 61026184060943) (lf 61026184060943)) (node (lf 990906280989769868) (lf 95668786495534) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638257833) (lf 1071946881670430756) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670533) (lf 3309929) (lf 9076861015148939018260) (lf 117108525670533)) (node (lf 65424767508531) (lf 116558433779736) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106587207) (lf 8264952088618760306734) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 1130537660177088582) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409359877) (lf 1139548161054572732) (lf 7674593206973476683784) (lf 1409359877)) (node (lf 1946361873) (lf 13087637548) (lf 936849882931986480) (lf 1946361873)) (node (lf 2056363) (lf 7084333436405832597532) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 698140414741495816) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624254603) (lf 3178789) (lf 8560027917512914272268) (lf 13624254603)) (node (lf 128104447385737) (lf 963886881576763476) (lf 1044949471350030416) (lf 128104447385737)) (node (lf 4899528711) (lf 117659824472116) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 1062934733740933134) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 3293511) (lf 9002983963562884136974) (lf 3288473609)) (node (lf 26941189365777) (lf 6715425569931664982032) (lf 26941189365777) (lf 26941189365777)) (node (lf 12322920488879407054862) (lf 1008906383364194358) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13429788191944845590604) (lf 1130534359494672422) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 100615582834823) (lf 3277175) (lf 8781478923887937257494) (lf 100615582834823)) (node (lf 135802102669463) (lf 7084324427007554584600) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 7822284277342989189172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 1062968269717995608) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1105927) (lf 70927023841345) (lf 7674737322161552801800) (lf 1105927)) (node (lf 1368227) (lf 17046986878) (lf 118755846455344) (lf 1368227)) (node (lf 12953559197) (lf 963856087936204828) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 1130531058946473992) (lf 6510338135) (lf 6510338135))) (node (node (lf 112709673787531) (lf 3506477) (lf 7969885229540465754124) (lf 112709673787531)) (node (lf 1417261) (lf 8264825971336519286800) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 123158187999296) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611172) (lf 1062934734143586324) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1543675923) (lf 3473749) (lf 6789140490831622602772) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 9371810759746200797200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 1144026466813460556) (lf 14027432081) (lf 14027432081)) (node (lf 139104127393965) (lf 130852286480432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677910025) (lf 3441023) (lf 9076861016248450646038) (lf 1677910025)) (node (lf 35737953558553) (lf 7896071238244798824472) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 9298023804341949300790) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783975) (lf 1108015261108060268) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 8781623031379431981064) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 139651064332414) (lf 9076843020541638803512) (lf 8412526040113757855906)) (node (lf 12953575607) (lf 1376328) (lf 12953575607) (lf 12953575607)) (node (lf 8657838169) (lf 137998104920076) (lf 8657838169) (lf 8657838169))) (node (node (lf 7527046286980775231620) (lf 3506485) (lf 6789077437138304417806) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 11275468816) (lf 130303739125901) (lf 130303739125901)) (node (lf 614411) (lf 138552693194836) (lf 614411) (lf 614411)) (node (lf 16577847527) (lf 1130531059885998102) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3539291) (lf 9076626827968315326484) (lf 46732801155093)) (node (lf 134702322573461) (lf 6420169582758764707864) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852466261) (lf 7896071249239915102252) (lf 7852466261) (lf 7852466261)) (node (lf 15906709713) (lf 1062950677531951160) (lf 15906709713) (lf 15906709713))) (node (node (lf 84122774184073) (lf 864780748316999696) (lf 9076689887159191650340) (lf 84122774184073)) (node (lf 106115288703145) (lf 94568469331996) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564368537) (lf 8265096213702441074752) (lf 14564368537) (lf 14564368537)) (node (lf 16577798329) (lf 639585917098639368) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138823) (lf 2056427) (lf 6789077433839769534472) (lf 1138823)) (node (lf 1269899) (lf 1144021517937393688) (lf 9076689888258703278118) (lf 1269899)) (node (lf 1548467) (lf 1144006674798854172) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 9371954912317672259668) (lf 1728715) (lf 1728715))) (node (node (lf 92919001391241) (lf 3277077) (lf 5534689831825006821388) (lf 92919001391241)) (node (lf 8486322024707362447522) (lf 918841539252813888) (lf 1044943973791891526) (lf 8486322024707362447522)) (node (lf 12953551032) (lf 105564793733166) (lf 12953551032) (lf 12953551032)) (node (lf 1990885) (lf 85221681004558) (lf 1990885) (lf 1990885))) (node (node (lf 1140973577) (lf 3522881) (lf 7305739393590442262542) (lf 1140973577)) (node (lf 91277957943850287122169894) (lf 1144006673993547792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472298815628) (lf 819754099502661684) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1908905) (lf 828753601303609382) (lf 1908905) (lf 1908905))) (node (node (lf 7822230220957885309074) (lf 3244397) (lf 6789140491931134230550) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 139648178307096) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 9371765740242601426990) (lf 65427317907527) (lf 65427317907527)) (node (lf 13724936101522781798484) (lf 138001997889606) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483134469) (lf 70927023792239) (lf 891787497708060680) (lf 2483134469)) (node (lf 6509797393) (lf 12886237248) (lf 936857579513495600) (lf 6509797393)) (node (lf 4362575925) (lf 7896017197248293535772) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1130494775062216712) (lf 8389369885) (lf 8389369885))) (node (node (lf 1155085) (lf 3309861) (lf 8707610877302113878028) (lf 1155085)) (node (lf 1044928033423917192) (lf 1008923977362178134) (lf 9076843038133824847960) (lf 1044928033423917192)) (node (lf 117661100425350) (lf 105565330604086) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047258149) (lf 698140415546802196) (lf 7047258149) (lf 7047258149))) (node (node (lf 82209907429028706310520840) (lf 3440973) (lf 9076842997451894620174) (lf 82209907429028706310520840)) (node (lf 1369121227842879504) (lf 8264952072126085890064) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510223437) (lf 954868685393788992) (lf 6510223437) (lf 6510223437)) (node (lf 16980484331) (lf 101165472088112) (lf 16980484331) (lf 16980484331))) (node (node (lf 118209782145159) (lf 3187075) (lf 7969885235038023893014) (lf 118209782145159)) (node (lf 135802505322663) (lf 783709902878392344) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 954862082686779444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664330421) (lf 138003205849176) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764803079) (lf 1729453183732547648) (lf 9002902895471056437256) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 107214062026798) (lf 130850474541104) (lf 10773348923200854310916)) (node (lf 16980091061) (lf 9298077833243826683932) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1130534357481406472) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743109) (lf 3457327) (lf 891789700623810572) (lf 95117487743109)) (node (lf 33538393350181) (lf 756690508969115664) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416009) (lf 14227767368) (lf 5436416009) (lf 5436416009)) (node (lf 7047274567) (lf 1130493676490096662) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3408215) (lf 891794094777827348) (lf 12013707411)) (node (lf 29140480991253) (lf 1008885487811231760) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 783720897994670124) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 135250333057072) (lf 8523735087) (lf 8523735087))) (node (node (lf 48929945346057) (lf 3178881) (lf 8560036937906308562980) (lf 48929945346057)) (node (lf 1405154423445291032) (lf 954846689523990552) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792317210438565960) (lf 8265096208204882935862) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781943) (lf 1130538762373087342) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 8707908112678497615880) (lf 13356032135)) (node (lf 1368103) (lf 107213927022636) (lf 1098979472739041336) (lf 1368103)) (node (lf 17114325175) (lf 15033761888) (lf 17114325175) (lf 17114325175)) (node (lf 123709890961617) (lf 1130512367516958732) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3154239499) (lf 3424567) (lf 6789140487533087719438) (lf 3154239499)) (node (lf 846771849111306380) (lf 100065222246416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 139652339056726) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657363) (lf 3473761) (lf 8560181044298291658772) (lf 86321931657363)) (node (lf 134702591025301) (lf 7895909108658213191704) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433429) (lf 918828887084433452) (lf 7852433429) (lf 7852433429)) (node (lf 15973843152) (lf 101165472677944) (lf 15973843152) (lf 15973843152))) (node (node (lf 119307280507017) (lf 918841536031588368) (lf 8707800041680603316260) (lf 119307280507017)) (node (lf 12416622761) (lf 105563585773596) (lf 12416622761) (lf 12416622761)) (node (lf 761883) (lf 9371909865326282195008) (lf 761883) (lf 761883)) (node (lf 16443449529) (lf 8559928836122088685576) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1204363) (lf 114852675792889672658419804) (lf 8559964864919107715080) (lf 1204363)) (node (lf 6241361933) (lf 878297595318222876) (lf 8781623047872106397734) (lf 6241361933)) (node (lf 1564851) (lf 7084324429206577840156) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 127553751703656) (lf 1663131) (lf 1663131))) (node (node (lf 756688309476966532) (lf 3326231) (lf 7674512144379207122956) (lf 756688309476966532)) (node (lf 101716168335525) (lf 1135012670153392192) (lf 1098987169320435782) (lf 101716168335525)) (node (lf 5704884297) (lf 117659421818926) (lf 5704884297) (lf 5704884297)) (node (lf 1990887) (lf 891790796242771982) (lf 1990887) (lf 1990887))) (node (node (lf 5435957263) (lf 3227973) (lf 8560181040999756775438) (lf 5435957263)) (node (lf 131403384938639) (lf 774698305577123856) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436399631) (lf 954862088324022324) (lf 5436399631) (lf 5436399631)) (node (lf 15906726091) (lf 936839992360697894) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3482023) (lf 738672810851074070) (lf 1237015)) (node (lf 65424633159703) (lf 819747501359153176) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1135002771931070510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662549) (lf 1130531063778312272) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 303109) (lf 115457138711704186097745982) (lf 74775381016584) (lf 303109)) (node (lf 6510092313) (lf 13691543628) (lf 1098987168514752560) (lf 6510092313)) (node (lf 4094074925) (lf 864776895194464284) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130504670667014152) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3227943) (lf 972854491231944716) (lf 42333143965709)) (node (lf 3154485291) (lf 5756068777307456864272) (lf 1071975467160813656) (lf 3154485291)) (node (lf 5436416071) (lf 117659958689846) (lf 5436416071) (lf 5436416071)) (node (lf 7852564517) (lf 137998641790996) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 3359055) (lf 6789077440436839301140) (lf 114908697043081)) (node (lf 3691421747) (lf 7822239221555506102288) (lf 3691421747) (lf 3691421747)) (node (lf 6510223377) (lf 1144019869743693888) (lf 6510223377) (lf 6510223377)) (node (lf 16980484325) (lf 138001997414448) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 9002902903167637831702) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 8264952076524132401176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 7896161325630509187124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65428660084791) (lf 1130537662458789992) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 8560226073697495678984) (lf 2617434119)) (node (lf 95119098552453) (lf 11275624520) (lf 9076689898154307928120) (lf 95119098552453)) (node (lf 9298023808193998979228) (lf 9371909845535072895004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587351) (lf 85221279006728) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552868493) (lf 3211569) (lf 8707908114877520871436) (lf 112711552868493)) (node (lf 59926672416781) (lf 6715317483540607893520) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333810761) (lf 17046683720) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 1130504671606538262) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 1071938082557001748) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 9371864802941729341456) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 7822230229749414133804) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 891813891691561016) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 878285499884830736) (lf 7305739405685070168100) (lf 5972893717)) (node (lf 101717107974297) (lf 8265096191712208519192) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 1008911876090298432) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323415) (lf 6124949611188743929864) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9739988966106397196292) (lf 3457291) (lf 1062924287440945160) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 878307492130979886) (lf 8781587036667273412678) (lf 10847144912192639614982)) (node (lf 4362592313) (lf 98967589650476) (lf 4362592313) (lf 4362592313)) (node (lf 123709958095056) (lf 1044920335097200652) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96216999387271) (lf 3277113) (lf 8560027918612425900046) (lf 96216999387271)) (node (lf 1062952877763625100) (lf 116557896908816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448781) (lf 783720904437121068) (lf 5436448781) (lf 5436448781)) (node (lf 1621353597059760200) (lf 1130512369127571492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525670547) (lf 3162467) (lf 8560226080294565445652) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 11275534360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 8265060173910305767468) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 1130522267014070342) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007061) (lf 963877532305375248) (lf 936838891037130788) (lf 119309428007061)) (node (lf 12953526425) (lf 117658213859356) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 1008922871206674504) (lf 679963) (lf 679963)) (node (lf 135256306548920) (lf 6051198663690790535176) (lf 135256306548920) (lf 135256306548920)))))))
set_option maxRecDepth 524288 in
private def p40348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50f6124830904fa03ec45f89ad111950ee008800d037150e600681baa86f092413e93d3010950d636c805f04fd12d624c84b4a86709240a781cb072a09fc0d388c12863267444d542f856202821c3c07109710e0e1c3841707054cb603b932ca85b06143228584a85716a425a4d63887a10dc21c8d628383182c3028477108d06f60e08019037950a63e99380a84f0934024826ca84b05540c95423803e034c9775421883a1054424541f901218cc060939d0e5a0b9ca0ec9c3119b267c466541b844e055497748d192322342a0cc6d70e09505e15f8318a82b280c11d8a36a8272e245c283cb170d504623a83bca81f05540dd52e18632202c97053eba6e60f6a887c90f1321095e123803705c2095a85ec155033142369f590bd211a04a4887540d815603aaa05c0ab00514ff60bf93fca813093c14ec6f70539501e2389342a80b0ff405153ff988a4ffa341c4190842124a340c6830c0a1a02a01c9d5121b104c48c890ca8030e944e788f7936a23da9ffcb93045e30029fec645259d4fee9fd93fd04822e229fecb9327f708f411d8cce8457084c11553f987fa1232418c831048208f411b8b70a7ef4fdc11d823516d54fde5c4822f17ed42f608e811121794fd605580e8a7e7085c10980e8a7e3156c3c853ef937226929f6c0ab02054fae08f812b026a42229f4c251058a00a29f3c39704fd4f96238848ca79700c49e553e380c612c29f0c8b5134f26744d353df868610ca9eec1f727294f6e20d842d05ed4f6612786f30d594f5e12481cf073e01fc9eac27f27a7042443953d182ba168c2b253cf828e02829e6c065028d4f2e12384cb00aa095c9e4c083116322c49e3c9b910e94f164c593c3935a23829e0c70304fa4efe0848986a77b26dc46e53bb924e26dc43953b9938225364da894ca76f1ab440a878b0c414ed6232848aa76710f4410481f8c52207a9d8c9b7124d4ebe306861f0a1d4eb612382569043202441053ab80ce026a9d4c123026204bc85e53a783b6073c0f3913e903f202440f4eb79d6e38bc0e38e2a9d6f076c0e78eb68f0f20543c353a58d6a135425247878f0e18829d1c35d0d6e00ec12c53a18d6a136438243d787ae4e7e45d89b711f51ede3db882e81e305540ca40ed81da003c07847b39026197c3f188468f471ecc3d186aca73b111c3968824a72f19749cb539b8c4a173c33953999022190c3d48832a72f204c2398848988b08f411b8b6a906320c45bc823517a120c6117823b1889125e3238830833b204441788310f0a1b243564197832e00440ce4495849a01143668375055609ca051c497082a1252050c0a3001a02829cac06701414e4e00f80190205217e005885f10b94e4639184f4a71f02bc28380eaa71301d49c4538d90261f24423860f0f214e2e4e48972a71312642d986f509794e1e12783ab054e0a6a9c2c6b704ad4d8624c9360a7070fb4401538188ee21129bfc5a909754df6376829a90cb1b4c383485b91f623fc42d8865135626343e386870e094d7e000935ea6f70d2c2195379a6d223f29bbc9b7130d4dd60aa81be9097204c4255373931a4dc64ce88fea6cb12649b2536da6da1c124d4c2c305ed22564dc889490d321a44d4536f9d663ac4310536da6d226229b5c97112454da64dc88b0a6cf0f2c5ce53658b5612da9b1c6eb26a94d862d584ba9173055c219486b90d622e205ac21701694d7e35a935d8e0a4d6e98f84a6a6b326744b05357893212da9aac49909714d4e37c8322a6a312649a752e5803e070a4a1d2e512854d3e37c84b8a69b1bdc14d534b849e0a729a4c15503714b4e31f92d2a68f11641145345831e05fc014418982f60624014534385860c9a114c64504514d060c08028a67f126425e533d89324cee37c84bca653084c9945339849e1be414e5337889e124a99ac91f110f26b4443533388a2124a993c213264d24fe4e5893e912f267444b4997935a265a478c63b0a1d21c643888f093b326b44ec5331902220c2997c9b912394cb637c829a92ab272c4aa486d90da250a464c9bf1191256e4bd895aa657256c4bd88f8a637084c98d53298c924c9e227822aa64b248c4b888b6a6471134986495f923a26e44af52d58c924b5298dc64b263521164098844a6431c1498fc91d1372262298ec21702054c6e22e822aa63323ac4da89c0a62f0b0c1915315889a123296cc3f125b14c4e1e3842706554c46071822aa61f09441298432a61b0b0c17e52eb90124baa985c065013a003c08152ed88c64bb2451c9bf1145224697b848a90df21bc448530984ba114c17b48e9937e23a2983c49b093a1882982c33f06d14c0e1098227040a02dc03d8136a603155c2cf52ff89321bc497ec07509714bee1a192f98586114c21952f7937a244a97acbf9171632a4979c45503064b3a978c23515f52b2e565823104762b8a565cacb046a2dca977c22b044e11540cc52ed867e0e92975c63710454ba64578109936e22ea083c107002e0422973c9d50916245e438891691b721c446d497f90b625fc34852e1a5c220fa972c99f13a14b8e04781af04154b864e888d7933e235a469c9cb11a54b7e0aa8028a5bb15642c249bd937e26f24e4c9cb13914b6e1f792d98896123296bc45305f14b5610980e525a7116411552d190de229a114c213030a08a2967c21304514b36393842d0c41) (ReplayFast.packedGroup 6 0x466c0e28033298a0202a37c6e528de513aa62c87d121e24c4a2687ed23f9513e1ca947aa6fb07f4554c0430135162e2c5810d23b6047409490fb27da42b22c5d1f526c6162a4d8c24f265921a63ec83c28f330f0c0e88bc48b171e6481491f523ce21a415887f90fde1fd48f991fd23f616443bf858b233607d44d291d500c651e449489b9123a027c01585bc8b171b84030944d125e25c44d887c707120e7c8ea824f26f9161e2c386070b1521a68f3944f23c22aa443491f303d6476c8f091ff090a2d560518bc890d31fb43f991fd23f61dfc4348717013d21a6015804322a61af41b08577094e21a43cd4aa9838a07dc0f791f315524754a628b5523f953160318dbb8b2251f4a3c4b55a2a647cc8f087e723fe1a048fd83830cde0d846dd4aa983ee47cc0e2824f05521bb414d8299077606ac0d991fd0dc21644a3e84b100ba43ec5aa8aa90122530e07e8028a8fb249c4db895d28f952564878962a89f479c8cd806123c2513c0e281d9039647cc8a987ed008647f404f82a9292e4752a27d19b23c2479ca6191d5072a52545e283c30fda1f64a2791f2a92b47841ca86e500c224ac8f98593292a12c2a61d19b23ce093c15486ed0536530c04f8043298a1fcc8f98db9289d53168a991e123f60e0c1b08bbca9871bb4154824f0536466c8f3892b1b72466c49591f30b2647848ed8483014637726dcc7d90b7524ae8f087ed0fe617a40fe91fd23f60e0c8a9859906c236e2446c1df22a5069602e8593096206944958009135a223407d54c183ba454aa37d46f096151d6a3d8089071251d48fe54bf8c8a089aa5ecae3168a113c11254bba3c2476c2418bc9091a4b6c2278b73284a086c8a954b99a4e226469954b7884e0c82a5ac27d06724ef69de88baa9671064190489988de0ef420b848c8f8726dc44c47998f861e62a58c39504fd5276497949d0f8d022612480889a2b0c2c68a54af8e321ccaa56c0ab021a0412a55c14f034d52a63759360a94f157431054a58d421a8c01454a186020412a4bc39f289a5256a3d946fa8de24baa49c11721f516be2d78620a8eb16b40df537f89321ba49bf47c3825e476a3ccd1f50f861e62a31c1e923ef19bc2ed47c38d121a1c34286b923ee51d48fe949323aa0154a4b91e10ff2518c8ff84990dd6522443e890f136612ec2c694950f85525e02a839704fe22ec4db88732911524e37694a100ae1bb4127947523fa1ae48fb86870d0a00cc04191ff292e21f2a3ac7ed23e61fbc8f081ed010e1ae48fb947523aa0154a4991daa8eb1fb48f987ef23c207b4043887b12e224048ff86e9049e51d2a51c7c90d590ede02b947887630ec41db8432a9271a24342887b12e2230c13e830b292552869aa91e6a7cf075c37093e6a93f26e44c08690a93b25c44d84923849e0a6a434c8691245526e4db89aaa9334f1c04053e780ae164c2588927125a26dc4ce88731136020400181a68f3347d49b1879881131b8c9f34087810e0004044548b875a0a6a9c3c033094d1e663cc91f523ce015c9c391d504921b940fc91f328c61fbc8f081ed010e21ec4b888c304fa1da4a4591f8a91b07c49ba5387a3ce1e648fa824f0dda52348f087f9270e0a9c3f791f323360a6c8fe85bb03ae1664a3f548d8dda093c8f38057293247cc0f6808710f625c448091ff28eb51d41c4948d07b15266376824f23ce015c01987ed0fe6020c8ff91fd23f621f4370877f292f243c4d994950f8a0e24a3a5495906e524e3b491f8a923120c1ec548fa3fe523624291da8f3347d49b18798a9170c2c8ed54898066020aa43c2cb08654f1e9e3891ca8ef00cc2de4799a3ee47d48f3879928ed51ee12486e504fd269637693868f33015c019808310f625c4471887d121e24c443a89b9134a07e48ea86ed0fda47f4a26919b270e47843f991ff23f61dfc40d87970f32159c1a8836122a605540f991db03321214023947b067552162b384a683f3015c019808310f625c4461887d121e24c412486e50fda47f4a26827f23360e241cb948503f24782a42c6e510fa243c49884b10b1a06f29eac24903aa0e549ea8086a9070c2413e5477a8ee1fbca3154818602042aa31d1e723e6015c8fe9479124e26dc4399462a8ef479ca3b91d50dca09248f9805723c207b4043887d10f6243c4b8893113b6230ca3c84b104fe09f48fe858d07120c048ed830b23f2519c41a91ff090a19bc42a5477a3e6479c12786ed28ee0a9c9c3829b23360eb42c981d70b7651fe1f68ba8a8ef47cc8f3805723c207b4043887d121e24c44b1947923fa51fca3b919aa8ff479c8f9859328fb176c33791fea8f70b7c85654798dc2164425854778dda093c1dd94758e2e0a6aa29d453118951ce2bf947186ee0662a37c971118551b6a32944ca8d7184428654698d621c12a33c6ef0fca169e35287668b47169c2d18620a8cb1c149d88986a8c707a40435461861609f22dec6bd0ade129a2ddc5bb0c1e16f2a2fc07726a151762ac85b8a8b715c4253545989324cee03b933aa8af073c0425455873e50d2a29c90f13221c020d2c4b1034a50c4496545183ae513e2c98bd8a89b1b842cc84b0a897506402b898f010a51264b8887aa88f07dca22c067013d0f1637a806b09750f0e1e1841f0789510e02081392819510602c81a4a747091c9d15435849250d2a1fc8470ecd)) (q (ReplayFast.packedGroup 6 0xebca6d81bca6eb015c00186d709ca4dd48a9802f03c602144d1887d28f2243c8fe9451932253329bac00309ca536ca28919b00e60eac9ba54db80ae000c36b84e5038a07c44d1919b2993164c258540ba052479c02b80030dae47d437e84e523c20aec0f68d450b26466c9a79153005e536a9a7d029000647d42728a5f14c205540978b110292052c0368047281547d6814800323e653249a7849923ea1fc43fb94df23fa47ec36a86b30efe1c044c389b7117626aca7194e5097616342d587c723360e241cf89b123a9539637c86f123aa47e4a30c24928c147d69a7849923e6532481491e129ca16a42d585e923fa466c0ea8399173e47d443454e5a3c240a40f3934f205253948a994e7093253a403a84baa9cf000c37e94e6a9d300bc001919b00a6137443d54e78de21de243dc4990006021443e887b121e25c44c888c310ca538c8fc86f1097553968f994c92052539400184dd174553969a791f3205207cc8cd805300661264097807f10f625c446194e309761b4437a86f923fa4f5c8ea54e3800601dc03891d529a643eaa6fc05529be093c8ea54e18c0625664ac89b512d1537e02a805323aa466ca6ec3ab2659534e36c85d8a69f47cc81491e729a6015c00184d10fee47ec9a794cea9b70214a6cc87d121e535e4c88706a9a740a48f081e729a553560928082a9a747cc81494c923ce4784a69919b29aa000c2688ba2a9ab000c81491e709a207140f99153005e1ad4a2554d380ae000c26881d5134651348fe87e923f61acca0c94d1931e25c443d81f8a99f1acca0c548b8dee522aa66c7eb29971c0c35991faa99340a400186fd056e0aec3f887f707d610048fe91fb0daa1acc3808987131e26dc4b8892710f65324a2f91e6a993000c36a84d100ae12c4a26858d233601cc0df815522a600bca63c1db01094d3e019898f12e221ec97ec12f0105443e43e910f0e0547d603b934e9347000c2688927053726dc43981f880070a6c8fa86eb09324bf44d1805f000647d43f791fd0dc609241cf87f523f61dfc3fc91f30b2a1f1c4d7899d118209fa496c1fb125916c69e9807e8b5f16c42d754c5918a1a444878984a95301d4a54457b8af6188297ed2fd2335268e8fa829b0dd612644d191d4a867017ca1946418c8216129cfd39f07b1523e375808989320222001c29b23ea1bac24c8003011301ac25c4003a98a47548f0829b2052531c03a919b072a075400191fd00aa022445d89b711f6523c1ec4003a05247d400187ed09b647caa63c29b26c647d2a62d1f5053652d637593e78932268e03b84b8920325c4480429ba3ea479c14d804f27ce40a4033806900ca466c8ea90fb04921b944d191e10ff21fbc3fa91f323fa47ec2c9839f0efe1f1c4d7899d11820a0418491da93474f9c81494b523e6268c8ed54b585364f9c814806923aa019c8cd839523ce1b9402791f50fda1fcc8fe91fb0b321dfc3e389af133a2304a2753e7a96a479a4d1c29b00d24754033919b27ce479a4cac9b913290a6e8f3800323ea0a6c3fc89a28537479c14d8003134713048f9429ba3c2479ca5a902923b647d43f991fb23fe1fb48fe89a323aa1bb414d49a3890a1dfc3708063072e022446288bb121e26dc4d988fb0f8e0f541ec858d0b320d840e2919b281e454a14dd1f50fda47f43f991fb0efe093c154829b12ba0e248a9836113461af42bb879a934747d43f991fb00061fb48fe877f0dc2268c4db89ab095a1f1aa5ac4c5000552761cb83d70111222e4db888aa92b0b7c35c8503295d524e9de8336a907042c1808336a8eb1b94124947b04fa0e2418081b928df007c0855463849252d29f3c063072a0764a2791f7917626dc47d949092bb07f4496c043013d240e0319474913f197433f458b9396240c2094003a3ea162c027800300ee01d403591d5233640a449687f90fde1fd48f991fd23f6075c1cf86e30b2a1dfc3e389b3121e227c0d4492d80ea01ac03b91d520524784027807121f6466c0ea83950f32476a495c7150d591e6612481190612021c9e982788007162c02791f523ce000c3cc806700d2466c8ea86e50ff21fbc3fa91f323fa47ec2c994790efe0e7ca4e41a583a6069244dc47309251e668fa858b0006479c81487f90fde47cc8ff91fd076e164449389b712ba518a2ecc249290507e609780868007479c02791e10006019c034919b23aa0e5437285d90f3247cc0ec81f88f3347548f0919b072a1fb43cc45d980d2475437291e100ce466c1ca804f038a24ac8f981f98b2612c4496899d113606a2001d1e123ce013c81485d903f247cc0f6800323aa258c8cd806d21f6045c8f386e52052013c043887d10f6243c4b88931118612c4a3d858d071206f24b1c59328dd000e8f0902923ce07e4027807300de466c87d811723ce47cc2c9902903da47fc4b18003288219bc44f94950bb5258e2c981ed010221f4487896323ed07e69f3807300da47540fc90faa7cf4784027919b0fda1fcc8fe91fb0dc216641cc944d0efe52722ecd02923c2479c0e285d900e601b48ea90fb03f247cc8ff81170cde121c0438877135a22b412141f9822e07e22ecd19b205247848f385d9038a4784027803327ce475404293d3289d4f9e03794928bb3466c0e294c523e617648fd87e723fa0e649f345d98b2615bc2ec8961133a21e404354c5809e) (q (ReplayFast.packedGroup 6 0x12640fc83c500ce12dc00185ab113a47ca8fdd1fb0086454c97dc4d9072547ee15a809e913b136444e519b8c8a06624d9c7850fc92646033940e84ff1b6412482c104fd24069a49152913b000c36c83c503f207bc1c9915285ff120c0d483d91202227217dc2fb08320bfa4afc161040d0f168cd895f078a07e4034806126a2479a4afd2fb078b466c1e291d4918b16f44af85dc90bb07e402180030d6a007c05590ad0072129c2de856728e247ea3c3c6d90e05165e30184130b2e25b2343c4d90f0d0f160fc805f02d201ac1e2839f23fa1bd49aa43c580be05a442e91f3078a07e403580030db250d4462890f132226cc9aa80030dea1a1c8fe485d83f2017c0b480030db212ec8fe839f10b926ae24c858d096d0f1624c83c503f121769ae945328691a3e4c48987137226dc42e89ab00161a3c3e343c58b1a16541e291fca6e71be404481f8a5f707e44468168a3ff04745774f05890a0f649b98708917701ac453c6f126a922360359350897712642d483c482d305a445391f3111a000c35a88bb233605540fc80670006479c45391f3099a12ec0b481c5124f1b5c8ff9377283122ee45391f303a605a2453d1db114e1fc48fe81f90006479c9ae84bb049205a40e286d70e02261c4db88bb28aa09f48cd830900ce51d487d48e188ea4bea453d1e70006130c25d91e102d2479c47094c08977000c8f384c309751bfe45384130b2f25ec48544bba3aa12ec4938597125e25c44c7800323ce1b5c37f4927a3c2454c9ae81f900d205a40e2800323ce1b5ca0c8987136e249c258858d27d63c148fe53eb8006479c36b935d2832261c4db8927096216340fc806902d20714a26940f23353c1678281d123353c160aa8f0492b30f541a881988977475400191e70dae256425d85968dff4d7437f459783f2165c8fe8169038a000c8f386d7096251342c6919b075606f24acc16903ba47822cbc069054a4dd214ec90f118905a60fc81690b2e0a748f991e703de466c2c98003099a1b5ca3e84b08b2f000c8f3829d23e6133436b859712b14f0630385b48b2f479c14e91f3000613342cb81f902d21b5c033815523fe26dc9a6c9870e0d47fe12488bb124e09fc8fac4b1071216340df4597a3aa479c14e91f302d247d48cd80030dae13342cb51f5a3e6479c0aa91f5125e25c44c780030dae4e828fac1f900d2000c26686d7096251e42c691fd1e0b0eec0df429d82d2479c14e84c3000536ee279851292070e9c219429d83f2010c14e91d511c247848fa919b269a511a470d35d03f207f400186d70e0a261c4db88bb1346466c033815512050a769ae81f900061b5c034829d054a4dd478291fd28da466a14ed1db23c236ec8cd81f900d2093c9ae80030dae1c144c3898b131a26dc4d6899d124e238447f944d23fa47fc24283d907120a741808339021a4df26ddc1f900d2476c9ae80030dae36ec382535d8d6a000a6ddc00302aa07e40fe86d7130e26344db899d124e23fc258858d037e0e24a4849618436031a0b4d1e726ba05a48a98dbb23fa1fac8ff91fb0ae6000c26686d70e0e26344ce89610cde17726ddc003099a36ea9aec00323ce130c9ae53bf84920c2c9e0535da3e6479c8a993bf23f6000c35986d7007a15dc9ae53bf8fee05a28fad49723e94d360fc91db04020ff48ff848917913c160fc820100061b5c1d581bd0b1a12c44978971131e1fdca654f018d661bfa0b4d1e702d2000c36b915323e62606266839292b3466c2cbc593096212ee4978971131e12ea1c9c03d27424c7c3c341698006479c2618168871f4fac380435b807a26244c389b9136e247449384a5094e12c42ba856d0caa139c30189590b3d0b069df870482d3454c8f0816923cd0a6e00781048497093c1dd934c82d300f400186b50dae3c1478091db053647f43828989130e26344dc89b7133a260448e885d124e23fc25284a7096218b4273856d0b2e180c4b6897b1216120c1ec83db071e0e4c3df835b02d2104c125800b05821a42a3fc48328a3028c699542b89062d5214dc03d00061ad436b8703131226e448e84a70aee0a6aa11d1531e0642b410d81292979502e3249422a6eb093ca45534f8dea50aa343c7c70d0e1c024a5c9bf12951e1e35a945a82bb1e1c310815d0ac94cee2bb84a6a3eb1fc48fe5029849209fa4d1c2490db252c225ec10f01050ebe039824f07760a720fcc1f923b50a6e3f491fa83f340a48fa829b0b1a0ebc8f384bd233616cc0f4800323fa1b5427289a3121e21f40fc49a3a9ae000a25ec00309ca075c0fc800309ca21f4487899109761a1438444bb8e0e000a1d7c00309ca1b5c02b84b103d2268a14dc003205247d41d784bb2676537c14d919b075a475436c84bd265b2314487899127410eb612794dc8537537c00184e503ae0eb48ea84bd053622ea25ec0030db21264a7194e509790eb6127932d075a47f42ca947ea6770ebc24c80030dfa4cec15b4d45805e078c042487b933a23fca4844bba3ea40a48f081ed00061bf415d83af093213946a29375233601d49a784bb22a61be401791d500aa21ea9bac499000613942ca805323fa1bd425d807700e2475487d86d902324f521d7c003205247d427286fd23ce1b5c02b940b26ea0adc6a2859123fa0ebc8a9802f03c6021443e890f28a10ebe00184e51a8a16448fe85932336) (ReplayFast.packedGroup 6 0x2448424bdb80ce2f6a875c06726ad2f6e9ab89d9897e4b4a0b4c067000247849ab816913b20ac49ae416980ce4d5c8f0800102d227669ce809e82d3019c00091e126ae43ec9ce8169054a4d720b4d35700020ad49d0851f02d243d487f90f30dae2f6c87589d8a2034ddc35a803d26b527663f887f707fa1c1c8819101220a262c359848913b209fc6ee87c110a943ae338910497b7000487e8bdb03be503c8754bdb800243f4336868117b54e868f590f923a647649a6c6d9272204249a6539d83ea4d7687b91e38a3e477a87dc06726ae478400090fb03ee026c8f182a5021a00049ab91dd26ba147c8f591d30db2016c1849395a8c612248f8539180b6534a9c2c6d904f94dde35a8702a6e71bc499f51e3a3c613248ef535da1fe132487c5339930e1c028eed1d909924772996c4d521fd4c5619c93bd04f14c4627f93a4a5df20143c288028e2b1c543f687f30f221ab28fcc14d10bd4786033935723c2511c8fc80010d024bb428f92cd21f94bb68f492cd8cda351a8fcd153000147860339357079200048f091f9259a4d5c8ec848307922d540ee940f22a14bae0658028a3fb120c0f58b54a3f342b41e4809723fa147c8fd90f4a3c347e4154800123c2019c9ab92d389aa47aa966d40f21d6077428f942b21e943ae28f90eaa3fb0f248ec91fb8906028c5a251f98792479e38b82b4a10b479c8fd851f21fa43ac8fc9084a3f747a4855915123f319b410d8b5715c647ce31f8226a3cf047c0959084a3c3132428f90fea1f743ec8f484c92401476e37284830612518a8eac6f30531454e26984bf23d1225e35a94188017225c00550fb89be131c8f550ad823e04d487a4f078dd64cfa17fc05905fd0576983815c9e07014c9eb4ba380ca4d524e5c05b287926fe02a943693731344a2549b78426506a4dac21325dd26be36c93be935b1b6438349a180aa52724b1c06312c5267e223941e933b205c966499383fe51ca4c2c05129a5260e02a85d892f7018ca4b497980c6513a4b8c247270925be404939c8f6f20443db496d8c924c42413c809104d096e123825a84b3091c12c42218422088248cc3cb25d90a06124828084f3092413c427d849209f213dc24904f520ee405883a9083202c420483d901620f241cc80b1071208e4048822904b2024412483f901620fa454c9191151224e48c8892921325ec48440a992f602a24a8c97b12f124ee4bd8950921f25ec49d48e5921e239243ec90f10f9219e4b88866925f25c4497488992e22222431c99f10c524e64cf893891d726d44754907937e241a43fc9bf10fd24d64df89349217272c48548f3939623ca4b5c99d135d251e4d68946915b26b445648859372221242cc9b710b11e0e4d087828e37264c38d4691930a1a424b4c9830d21180e4b7860292cf25a4301496592d6180a485c9650c0524264b68602920f259c30144139216104a482c90708252206484841290ff241420940a9910202a2431c87f0151002e431800a90c32184005485990b2002a433c8670015269610994be93031bc425a4959840250ba48ec06328f50ede26783b6870f12641c34901902a4fc212bc6bb04ad23fe24e93d0913b1974a10485d89364e4224bc811092d216e2389314909301d49b2484780ea4d82421c21325a5057e10a815e8f2320543c842cd84a20b32419c813108520be4098846905b204c4244299849e0a6214bc24f052d13d624d84f4844b084c11242278426089a116c213045909d6126827484e70934139426f849a09ba138c24d04e10a5612782948e4f205c393482b902220ba3d9c8111059168e408882a869f094c1a74565893a1592136c24d04d912e64088832895f1124975424b80e6092a1e2c07313490e4e23b87b283f301dc99c416980ba018c8794003884e10841df4001800212e41c991e702d2017487d81f9078a019c7818003272a027c09c8043215a454c10d84c3181e2e8ca5f82251a8611540b78d1a876b0a0c083400183f20e4c8f381690972017487d83c500ce21740498139095e00049a490ad03f20e4c8f3816900c6475415291e109720f14781915303ba086ca5d8b73082a0892000c1f90726479c0b4806323aa0a9442e8093095e476c8f0805d21f6120c09c90ad000216341e284b900061b5c0338f031e0e0e241dd83b5036a0a0c8fe94bb0216216c0f581dd01660f548f991530b460d442be819890bb07e41c991e702d2018c8ea82a523c2476c25c83c500ce000c04d80430082130c2419422800312e41e281bd0726479c0b4805d21f607e442e8139215a024c03191d523b60a948f083c50972120c000800307120ed49ae84af297650640ee8989131a454c4dc899d02aa247447f948512b112be1c991e7095e05a242ec39323ce05a403191d503f20f1425c805d21f6019c04d800f0022041414181be897307e4001839323ce0f140f7915303ee47cc25bc6d713010e4e9b991d5113a12640fc83c500ce12dc25c85ab0d461bc48f991f903d6478400186d9113a071424c81f9078a019c8fd90fb09b24e841c9898922a626e40218155123a2174014489d83f20f140339351093207e41e280670006475436c84b70b5647cc44e91e103ea13645d1839307d624028fdc0030db2092402d8315265a09f244ec3c5093207e403384b70b5647cc00191d50db21bf41e491fb23aa)))) (q (q (ReplayFast.packedGroup 6 0x130495d817326b64a6425b92090d824e54961920900ce00ec4948155007e463ca2d892510d609649d2835d12be026201dd20924a60d449d581c503de07d48c792710076120c44c82589253019c9eb88bd125200fc9e8892510d609649d28099055248a403186e523ea24729d2c1ef03ea4e929ebd32f27a300fc25385670ae2463c0f78198a74b49c41ae918ea72b482403386d7099a1adc9ca93a524e21c144c4936927464f429cad2530056010c020918f21ca15c416c9394a74b07d49d544b7a6b64a640b992bb274a4b0c0228067096e4f468c793cf83de026a9dfc06701394e96022817300ce0abc04e535b82e6019c95d925326b600ac0228043008248248c790e50ae20b649bc939589b24e829adc1732576019c9ad9379a6c64b0a9adc067013607bc8c7935b24521b6497d535b80ce4d4287bc567033122669bc83da85ff016c18486d928c505ce44c929900d605cc368935485e30bc4136417391324a640b9858d25a505ce44c929900d6473c9ad913900b205cc872804124a64e54914830904fa2304a18809b038a43dc0e2925303f649c41ca82fea72b2264446c88d253122668e7935b227201640b990e500824aec2c99395245201a49d2809d25860a8436b84cd241212c435b8898a72b016492986e5272a24c414e85d8a1ef43dc8c753958b261304258535b82e615f487249a3a6aa4a622bec06527d905ce8e792bb24a605cc89c939526b60aac15082af24e248a4961805f13460e544609371090615f29add35b00ca02dc929920905f60b648f68b1ea7431b049d69325094d4e5603280b724a60274022920905f60b648f68129163d47b626c84c123da4b0a9adc12924a54cd69b68970958b1bb436389fd92460a6413988e104e105ce9298113016e473c95d817313fa16ec035809b008a010c90482fb231e0b640e68ac493fb2bec56085cd1601257e158927082e7494c0898173231e07ec938848301462be2430c42105f920eea01883a82e707149298113014e473c02c814f006a257c10d81732412091c16c8495818a221c4304173a39e053c95d82ab008a125404e92c900d615cc94c85bb02e6164c4fe800aa65b229c9635315a91e4a62989c51f22714c4628f92b0a3f7147c94c51eda6c64a628f5d36913121c02696c3c907860e5469651e38306115432492ce8a2f43b487245118a22182428b51df8dca018c12481092762477448e84b1014a068c42c50f5807a43d28eec6e500c6476e08494a104f9475e18f91d58de64d2a881c31f23a915f60ec83d88af715f42bd50ed8d6a43b2390c06129910f961f2848c85df0bbc3909102a3332334440519786860df28c9c6f70531454e16586aca20b1c94881c0ad059943f635c80a700720b7c0649335094943e63078582a1ef053ca2050f58ae2128a879c63d0b4543b69908bd8a15b017c4d14bc587d606f244cd3b1130e5062384c98f0e0d05a60b490ad0e1222640348bc521da441415290f521ee0744a154bc5913201a48569193113201a499e90ad00022f1404f802b0082010c28f80a1021a47ac8558bd909fe029c48f88872626031a5e2c00102d242b43848899178a01a499e82a523b6475c8ef4bd980724c425e2c069267a454a44cc709215a05a48cb91e1233243e444c90ed23f62f1487e8bd8978b16643f7910291330ac487990ed21ee0e5487a81d109062f1444c8bc8a1fb074c3fc90fca3b7147c00051d98d7a129a8ccd0ad000205a4384919718de147c15891e123be46648ebc1d11715474e66c81a11971465e3848c6f232e43cc15a816921da1c2485692d321f225ec88191d703a6474a8ebd0ed12f6440c5ec859323a71fc487e5197a5a61c24000851f2741465605389caa1f71ad44d750eb847e336a384c70900024cb48f090ea8e1342b438490fb00d2464e1549105813e01049e750fb8e1201a499e89d993b20002384d0fb0e121fe4969800123c6464c96990ad02d244149ad5193a1f60ac496981690002047c8c980590a3e477c8e991d9072a0c242419314a327047c8cc91972326465402e91daa2a3184433f510583a22dfa87dd2d3000243ec0b4910523ba016418491510242147c9ca51518db21b948f550fba3a613248eb47098e120002856d0fb22a208048f690ad012e43dca3f90f4a3f743dc87a848321da43cc1ca94b8a15b454410091ed21ee43ec00090f5215a47ea8f6d0fb23da0002976c44f259d47b608f8afb012e31ba8a8d2d322a243e40b490ed21fa164c87d80010cda1a047005151a5a643ec8a880970002147c000868125d94546000811f15f543ee0008709040207f496989d922a2025c3f990faa2a343ac384811f13b208040fe87f3070614ec28f915123be47b41b08577166a17b459b50fb814612fc87d53a5855201a404e539d849e1bcc49180290692057a9aec649044d4d6e00091538a3e4662384d15300d63c1c26984d524011c1e38486850e0d4c4e855821b22a14b4e0359356a3c301ac783519d89e602d277fcefd1dfe1882882d19d0992466287fc4752625421643388c297b713fc252416980ce05a400881bb21fe019c5ed8f0702d2010c0209085000143fe0338bdb1e0e05a4008800122a607dc0dd50fb870645448ef91d923e247b424283611a3143ae25f90f897b705a40088067037643ac000816900822f6c021908583ee) (q (ReplayFast.packedGroup 6 0x1c864468720915700dc16c93ac911b1abc44686c12411223613f92c324a6087c914803b008a0abc5cc8273239e0d441ca84eb11562302390c27f2586494c10f9229111a473c1ca84eb117a23049b493711a86482402282af0d8e09cc1a887212595350e13f92c3007600fc12c835f189f1fcc964488d84fe4b0c929821f245200ec0fb94a92532018c44691390bb222f49b48b992412313c01f918f04b2010c0aa835106be06642bf92c8989f00f41ae8258973301141579446911b09fc961803b29524a6410f9229111a23f60318067007607dc929809b001e00ac02280412412439416c93ad1133476c457488d827204f48728511256213fc25f87171a8113ae02f8395205109fe929821f245200ec36c827f253201ac35a8701130e0424275805f239e19962d592d289d71b6413e830b265909fe10f922900c61b6401d85c11f9a3f4435a84c3283209fc1ca91cf06b607dc033892702aa463a10fc8fd2586199401d85c11f9a3f4410f82a12412091c35b889906be0d74964918f008607f42bf8199007e05340aa91cf111a1b5c2618061283226244c3932f10be4ec425284a709d612c431685570caa2d562bc8967929a259a44cc8fd2586087c15092090d6e01a45aa8899231d2d5610f82a1241223f496186b700d24e8c9b4898916aa1c0436b89a296ab1b44380421f91fa4b0c3328069007625748c78b551a36087c37c84c325312d561b0835d2592482402289298d9a09ca10fc06912460a6423a925311fa4b0c33283c90076087ca2383c1082e120c2468d18843f011410f920891fb01a401d92531fa63f3c15483050dda257490487f31246463c360803f25920e241b18259116a22ae96593710e4312141ea466580761c8433287f32585199601d835100d20f2435a821f2412011415086652532130ca0c898d26e2027c92981c509060f6a10fc6b500d2087c455472186a201a41e492c90e4248241c186bf11332264455d35125312266034920911320aa4961821f807e130c10f82589133257401d4721a5920d4403483c90076494c7e98fcf008a0a8418292c30d66199494c86d7013e071424183db26e2263426187048ccb0a8402280690df226c4a23829907a70d0c23a83c0834b0cdc9e2870682a318142dc403b87a6069403581512412011401d82730a2f1a4c9aa403ba4a60694035866507a6054490480450a2e00ec9aa86f90de248a49638775061604fc687867b0d2609c233dc45326191996a4781a48a2f0694035937909b24aea25bc1ad02bd0f4e0a892090076043495d925305420aac157922924e24b0c1e984df256204f489c848305fd0f4e92981a500d600ec0a89209055e4b0c15092290e0e261c0849391227204f44538774834b0544904803b2576494c94c83d32586133425b81a5012e0aac8fe9270896f4a6401d8495827204fc9889138834b06940a89209008a439425b827308a6125225bd2bb25320f4c96184cd0dae054490480450d9a4b2440080390b7a246c9d88721061a473a24ac1a5261a0bf495d929907a64b0c26686d702a24824022803b24a612dc9148495227204f428b92b0896f10842138069052a027c14c83df07821a840d593e8892b0c2468743d3a5324aec26081512412069415780450d8e09cc229803b24a60f4c89c80650272027c17e842125b2125493884831a65125687281a508a64a640a8920925760dcc0fa918f044a473c2dd821b0b26313a1e9cfcf1fa6054490483052452069415780450d8e09cc229803b24a60c248fd92b1027e4c34687430d80ce07d404f4305855e01140348ac484871b1c13841a5a5320544904803b2576494c0d2809705560abc93892c303d6120c2668b54834b4a640a89209008a09b413886c70d9a069404f83f9100106960a892090d8e4b0c36b92bb098200ec086925300d2019c0329229239e44e418481a4843f4da44c49418843b148c9964153814e0b6401b8059048e053c10d849482a34aec01d8153011647b495d8151231e15c401d8153012e00fc92993a105b2439409f92b1043a4b320a8c15303f6054210ed2bb231e15c46a186390b0605ce307867a82a705cc8e792bb02a64ac40e983d282a705cc8e7825500764aec929813f21ca0bec16c81d31732023425b8bb082a305cc8e7803f0d82091c01d810d2576494c7e68fd124e2076444c92b1027a04fc89c90e500b2029c16c8483275a22bc459888b10b2221c45680fb02a6054406280c90486139c1868305043e08743328596913305cc8e792bb24e2076401d925309a60f4c04b947e87a74aec2698b8a82e700ec08692bb24a6019c0b9889921ca04e409f91392562134c336892924e2120c0f591f5115623f4122821926b6463c0f783d2a6b700fc360945b06ba2494435825887a750949a4835107120f4a8fac03f0d824cbc9b4945b094e09648c7856706a24e9485e492983ea4aec95884d300ce24a4914895f854a027a494d253269a4b0c158809e848b120c0f582449133494c0b98067007e1b0401d810d25760b649d688b3116e221c9b584b728b6129c252918f0ace13fc0f780f12562086409e80c5014e44e225bd1ed257505ce12a803b2576494c0218041012602448c790e505f60b640ef8b9880774aec929935b253212dc904803b0056010c020918f21ca13042b882d9274100ee95d935b2532) (ReplayFast.packedGroup 6 0xc049f8803720fa04640289313010621dc9e1848906710bae01b907d0232014424282eb063701dc8fd42eb806e41f410f86f31fa63f3c14c83010672238ca2493c5005600c49d2403b806e41f408c821f0de6014401d831b05d6508490442eb843e1bcc4918389006e41f4175804b231e137435a81e11e0a4b2a175c21f0de60a64180803720fa079c01b907d05d6268a18dc03720fa01dc0399299239e13440ea8709010d0bae26886d7010e21dca2493c3131e0cdc38182cf0d5e09c201dc03720fa046410f86f300a23f4c7e7927105d60a5c4d88923063a0c6c94c8019001a0dc4904803b08660dac1a7869704e50bae938803720fa046410f86f300a23f4c7e783ab07520e9c8e782eb06360a3421993e70056508c9048049009643948c780a709ba1ad40a7808310ea512442f898f0d161c0aa11c03720fa50861b889a2a7cf49c401b907d023200ec4d1536d8e12020a996d3c3066d00ee01b907d00a20dc4904803b265a43921b8c6d709a20dc2175c3a70752087c379803720fa014414c8017001a01dc94c84d10dae0bac904837180621adc49842eb9fa63f3c1b8932d21ca00ec175532d8dae00dc83e84d129b20eb21b8c26d04e20dc434a9321859a10ca392c72505994b1e26893e72531443e01980848e13512438444bd8d6e1b4c9b688aa875b00b402884bc843f443c10f435b853e0eb210fd2c7239e087c1ad90e5006e41f4990804f00aa048c02b9229010e4a6499685ab26794c8610f803720fa0d6c872802d0246020a963c21f006e41f41ad90e5005a014ca2b910f843e4c82498d10f010516960e7807e843f00dc83e821f09ba4b0a2d0c5a50b4218821adc21f258600dc83e84dd258e087c96186d3006e41f449892090d6e0d6c92994d10e050d6e1ad9299006e41f40f481cf257621248e74931a7ae00dc83e893122720144990811701054c86963821f26424b0a498c35b253201c449893eca83f00dc0ed907c926324c48c792c7043e4b0c01b907d021a076c0439321a892263c4324931809209349eb835b25321264963821f25861b4c01b907d126244e40558071005205548e780532642149aa0dc07127d94c8601b907d23fb04bc9294931a7ae494c01b907d00a24b1c10f92c30da60464293d4d901050bae175843286b700dc83e8057258e087c96186d31f9a3f44293802b008e463c35a87032202263c2b8944906b607240424527806e41f401992c7043e4b0c369803720fa015c49884b10a4e14948fe80b71f9a3f4435a93210d6a506a498c03720fa015c963821f25861b4c498892f10fa263c9eb808503ce073c0ed81e924e2473c8c792bb02aa264c78092c8a7af00dc019907c843f00dc83e9253025e00dc83e821f25321314963821f25321b7401b907d00ae494c7e68fd10066020c29285270a3a21d4439932f26d204249d88959096248a49eb92090d8222aca0dc4a7094a18b42ab8505127225929ebc2a318dd087e99d821ea74b4824562c2a31589069e0d3858d267d256636f9460843f494c963803720fa44e49eb93a524e24fc401b907d24a604640288873010601fc10f9299006e41f426d92bb295225629f8c03720fa00ac018802f2412463c9f5c2ad0d8e0dcc13953a5806e41f401993a4a7af04249e88529245252d494c53d18dbe260a9cac35f27294f1601b907d010601fc0f681d52576473ca5493ab898a4a629d2c03720fa494c08c8051258e14a49d29299239e4d8c0ea807700fe48a443986df0212260a9d2c52925324c4603a9362821f1b7c016810f26214e5635f825897b71b045ed44f189e21c9a9bcc34307814d6e48d892523ba21f40868082a6771bac1c3532d83d24aea98ac03703ce41f2989c03709ae41f2693c27724e2473c1e183951a4d4c4618a92cd81064f4c13e51fd8a3a4b1a8fac4db257547b63fa92c8a3b74cec9644959839e473a47ec1e30ff24aea24ac03720fa07540e4927106e6463a178c6f90531087e01b84c520f9087601b81cf20f900ee1b882f0806f00dc020803b043e49c41008495253201ac04d813f02724ac410e9138892b00dc020803b043e49c410084950dae1b94961922905621c86034809e892b00dc01d821f24e21c84961849512b11c8626192530d6a1c84034922900ca44e416093908e4300dc020803b043e49c41008495013500de47e821f24e20a9491492530e42473c02f82b125861b64155920921ca00dc16c8971115e04242ec913900ca09f418592c706024da44c486b50076080445392991a864ac409e829b8536026a6a1c4c90e0523f6872803b043e49c4100925311fa4ac4050810d027a44e40538d4300d601a494c92290dca272a6a1c8fd256200ec10f92710402028409e9139021a1c848e790e524a624b404f918f008a054c90448fd8076087c93882011a86027c8729253008a482417d82d911f9350e035806526264a62390d0e500761c8401c8067043e49c41009253125a0284a23918f021a011490482fb05b21b0445588b3110e23f4958813d2272029c10d80c491fb14cc27f85111a0d1c8610f92710076494c15582b1054a482496192290d6e0b6436c88ab115e22cc9b48109278626249c891390e424ac40968703066e13241859299258e22362d589808e4300ec09e88fd10924a6213fc1f72755087e10f922904fe4b0c39086e52629))) (q (ReplayFast.packedGroup 6 0x6a491486e5006e41f402a824500124824018868b256204cc0418873021209f41818307276212c448e887526d2146412480f31f9a3f449e5825911560b5c196833f120a104c69988f70152028c42c83c903460e92345c76d043d1a1e32e882e87af087c01d81a924521b9400492090d6e1a1c95883d70012482435b8245006e41f4018821f007606a491480550e06494c4c4898726d204249d6832f27091a1e01d80092412087c0d49229006e41f402a813106e10f5e122803720fa00249048031043e00ec0d4922900aa2c44041813b10ea494c87293691155091601d821f006e41f49d5821d80e2229a004c21f006e41f41228009114e4a6426884cb11624b0a004c245043e00244539298805f00bc6a293c70d0d002610f803b035248a401b907d043a463c01783d700120dd496482eb006e41f40178055124a21f4a63400987ae00dc83e821d231e00bc00492c30d8e091410f803b035248a402a8273001e1fd4964935b05d516960a58b12892b21d499782ea87af00dc83e821d231e00bc10f803b035248a4372824524e207844df830128de087c01d81a924521b9401b907d00aa08748c7802f24e207840428873276212c42c68109123a0e2443a932f07ae00249618245037e083462782eb8aee476210ec0092586087c122803720fa00ec0d4922900aa012c9f5927107ae08744399315221d08760aa821f007606a491486e5006e41f402a81092762247425883890b1a070a004c03720fa087400482eb231d00262d2821d043e00ec0d492290dca00dc83e8055005e021443a887302124ec413e84b1060200241ba92c90d6626e2004c655006e41f4017932f0d16091410f803b035248a402a80f30ea63f347e88273001e012408290e5021a1ad42538bd91346155c00484948b4b087410f803b035248a43728245006e41f402a83d70b4a463c0178085137e21cc18081092762247425883890b1a4b94085803a8b4b00dc83e82eb85d64b243598572843b00dc83e821d03ce49c210ec03720fa08741b981db231d08760e2821d239e1694a0f918e8b4b091401b907d043e00ec0d4922900aa012c0aa82730d5e249a2b9c0331371091601b907d007601c494c8245258613446374495a65e015412480330d6a217c25384a509de18b4297886d12c90f5e10f803b0352349c9144245843e00ec0d4922900e24a6403691cf001a1b1c1398351092a09149388979072a0f5a122c00d0d8e00ec03691cf04e6125401d806d00e21fe41fc8ba8835301bc881403b8b4a00dc83e913900a200cc44a80832892263c01d81a926ee4b0a0d4c03720fa44e402885a50066225404181a910ea4cbc122403b8352169401b907d227201440198895010621d4997803b24521b649618245806e41f401987f90fea4aec2de92c8835349c42d2803720fa44e4028803b2452079c0d491cf072a09120d4c5a5006e41f489c8051006622540418873021200ec91481a925321b9444641a9835200dc83e927103ce1e642b981550b4a44e40288033112a020c43c935900ea06fc2c685ab25764b1c2ed4799806e41f493881e70b4a44e4028803b24520e24122c79924a506a693885a5006e41f489c80510066225404188730f86042401d9229048a473c4bc839527aa4a6436881c50352163425a4245a4e2169401b907d227201440198895010621dc4568875265e15cc0aa81f3257616f496491ed23b63c1496382450ae608648fd819a848b091492952c78cde4b2a8edd1ed0b4a00dc83e913900a200cc44a808310ea4da42b9835123b547ee01b907d0066169489c8051112a020c43a932f094a4da42b9804b008e482487280c3275947d6227848ca3db169401b907d227201440198895010621cc084803b24521a1444651db84b20dec90445a5a27200dc83e8117043e00dc83e84dd25861b9c2629299096a163426d92bb2952473c01d9229227201442d288730f86073c0d483950ff249c22d2c03720fa131494c84db2576137496194a9239e00cc89c80510b49231e2c588c705cd3f4e01784db28b523f60248270911b176492945738ae64ac48c7821f0eda22322b9d18f006e41f42b9927103c200bc89c8051023601fc43b93c324a600ec914913906120ce424292ca8ae7463c2b9888da58622349294895912a44e2446c03b245200dc83e802f2272014410f81192722230ca24807f010607240f184d1239e4aec44692988ae700dc83e88fd0ae522c63b692b08ae700dc83e8573241200bc89c805124a6046445891ec8ae715cc9294895806e045c83e4573806e41f447e9139007648a401b907d02320ab4363802f00a201fc43a88730212176437292990ff24aec2b9814f2622473a2b9c895006e41f4017803b2452092489c805110be029c872804904e60d441ba81750ae64b22458c6bf06c601fc458825897534a648e792bb0b76164c5d44f05806e41f401985670afe47d42534a5988661e263c4834e87b712141ed487b90f621e24d1d32f006e41f4016868b110a09bc16780c50d6a129c0b8816714b2217a345c6af0d9a476a1b5c21f0de600dc963907c85d7012c366837b04e500ee01b907d2272494c08c805100760dac17543a78d6e22aa1b5c03720fa1374019936c863702bc42e42eb8e2e4b0a01dd13924a6087c01d92c30eda4ac4965821f05d649c4379831b0532) (q (ReplayFast.packedGroup 6 0x527648483f919520fb465c833f07924a6411c8bf908b24d1c43180db27d6335c311822519ba05843ca885328ad525e4a6857892d30a34a08486790ce25a2a3fc7430e761ab2964c09102953d66233883c92134a6451e890919be3d6466d823904822fe457d845925aa4d1c43180db19aa335c30286230c96089466e818310a632a406b94851376271449f89510282052c07985330ca2139c29786730ea6170c41987d119b13d664848cdf253219742f8867d0c7e3d645fc4909a5322424428884f19b651f466e4f59a7ce4bc2484d29908ce28f44848cdb047209043298bf915f6116496a934710c6036c66a8cd70c0e1814311864b044a33740b081831952035ca4287950282052c4dd89c501e614cc4e4893f12a251fc41e867309ce14b43dd85c3095616d466c49099016071494c85f128fa4f9c3408cdd25e2152c5fc8cd5268e18fc32c84e70c66335c97a91cf290a33644e2855712123dd42418f58a533331c9648bf92532336c1199496a533331c2269299274a337294cd2c917f2331c2268637293a4b2c051849319720f241f9842119520cfc94c94b999ae52d62f593e6a9631534440549da5922fe46638afb045e525e9dd8b8aa593331c22692d519aa4eec96486230c7e192c3228cdd1716336c66b85d1198e226c66f884d0ca647646549485138a2544339853719b552464a8948b8a6e19caa42c4430f2a208a964d3bb17164b5466a844d10c62bec11e8cdb2842337ca018c992592124c23780f50a7219642738757197214bc43689d110821f048e78cd8a8ff17044e0894d0af2155c2f48cd881af116406d822502ee0604045809727d250ba066c0d7019951f622d93a4a8f717c49f3547584ba0df2066c0cd005151ce1a18380a8e32244411546f835e0a241de54618c7e5182a36c65d0cf9518642192cf008e03440bb8028a8b70cfca2bc4432452208aa28c63f259d513e3b08479064601bc193543588b250d2a25c55d02bd50f6146943781fe0c82a1ac63f10c550c61ff848ca85f036c11282fd05ee0604a12542b85ee50963658272a84711cc32e84910fd620baa10c44d1135507e0c18380a807113488153f18ab216da9f5c0db26354f9e2a88680a56318dc95853d78cb6179c33e53cb89ce14ba9e2c08f05754eee1ff80a2a757019408553a58c7a4dde3a39330a6b7271498ac9510ce525960a3814b05ee01941558964a62701d49a452fd971608ec57d52e597f2331c1188b8aa5bf5074172513990161f0419f9138a59711bc1f38490a59311b464c52c788a2440a961c6f509694aee32c84e724114ac619f929988861e540b8836911de23ac96889c10442209c05b92718e520bf2929c757107d47b68f6852aa4534c641b45209907e250c29751fd884e0be28fdc42105f147b64a18840a3b7064496751d987e6028a83ec4e70cb2155ca70907ca3af1eac41551cf8cb6179433e518f8f5220aa89cd4031081440e2388492a1cb11c4193507d8cb212b43e085c50aae166a7e8c63f25d93f363e0883c9e0b0cfc2c549bf8cb626fa6a2c43f0c5a030c693c1710441313e2f586390cf92ea61fd80a2937f177c33e49a38dda0a5a46dc8db12892596022809e920b1bd4044488d921e2712440c4f50c4121ee396896f018621e64e189390a09218e06d822a8d7f012c43c45dd809609b2277c3e701450f961418320876b18fc993439d8c7e08aa1cdc07526ad0dae23783e485af015426786e5010a4eec25842d18d8222aa122c5710bba4d6401e892128b5087e0f7940e80771b1c0228270806f014408c807e8013087c01d800906d6087494c80370dca48a4153888c806f2414122887b27ae087c01d821d25320ed41b5800901e600dc83e8fcd1fa21afc8e7925308262234153922928ae091c43a887326d204249d893ad123a12c416b82d1073a0e6c0d1888110be13bc431488d807600dc83e83b5048a4f5c482887b24a6104c87280ab04aa002410f82b300de1a2a35fd253043e00ec10e9299111a21cc08486bf00da2414122887b27ae0ed401b907d082602a487249058d8221ea446c24524a64f5c1da803725fa41f243dd209043e00ec10e929906d6002415192290dca0ab493893d7076a00dc83e84c5111a21cc08493b10d7e24744bc84b10712473c2c688948e0f01b496f46bf876a00ec10f8301063e48a428cc6e504f9104e455812527910ed610f803b006e41f402b821d25310dae004803b043e00dc83e92c30d7e482428c805300aa015c8e7922925320d6c18f836b03f249c4929838908260ed4086887b010d14663838519253122c60ab834e8e0f00dc83e80330e0d1c963928432915b01bc8eb4707a58600dc83e84d1111a51244c780370e0e41f244ac06d28de070a383c4d10e0d223601b907d23fa020a43cc15903251afe004803b006e095435f806f056d1afe961851925321afc872803720fa015c26892530f3300c409293c9074d1afe01b907d0a324a6402b82552586002401d821f01560adc18f8105021a0dc2345c31f0215146610f86f1070e00ea209c03b00e2087c378933f006e41f40f681d5257616ac8e743d78246021a183c31911ae2202004c21f0076087400492988607020ca24898f283102a6055810a80130914004920907ae4b0c92992cb01521afc96487f524e21214a2840a9843e0f5c96192530076) (ReplayFast.packedGroup 6 0x1ede32184570f6d5546120952caa9f0dd4137554d85060fa415c554b8ebe4d523a0c7390e821ab2aa4c6c90b01545622e864b2a2a4cc43ce87b4aa8f09441278320aa8b4c6c02394f4aa8708e411f8abeaa83194c40582110c56241aa9fc37b2a2154f61648326aa77189c7ba47b58e7e1cdc35647a58f4a1ed43565537857e03d4a9b55398c9e194c6fb5537865e54d6236875725c154ce30b86110b7154062f19500aa63194c669552f95f254b611b8bf6aa57417c262927aaa5312fc26b9040aa4f135c26a907aaa4b19143d49514aa47184428753b98c5e1e5441393b92a3954860468148aa3f17949f3551d8aae171c2bc54c38c6621e4a6154f58c9653d2a8dc1830705546621c832d2a0d50de20c8415050a50daa8bc64b2a2b11744155513812e052a9d2c64b274954463668274a9f3192ca7c550f8fa21c5c401550d87d20a24159550b88f20ca63e8865f105d0c961948421064954260c289a4a9b31154a6c496f8c4e4d6c4b75507857e0b9aa82c2830785540e3b094fcaa0306142c154ff8506000c19154fd88f220b2a7dc63f25e553e60c194f4a9ef037498d54f588ba4b3aa79c45d2636142c24b54f18eae0c62a77c0dd044d53b609d8326a9d711cc96c48e7874223cc47354e98c7a4cc214bc6f7052d267e15f832f133d539e2b0815ea847114431e942310555396021809ca9c711c4a70c3ff23e9537e2289330a9bb01bc14a5497a92e2702a6dc473092153660c18224a9af1b2c13848db8632236c29754d388e24b62a68c4451a8a1e5445489c7298553363198824a99705643c58564a9930eac0399348a98f0fcc24853298d9609ba98cc7d3105d4bf61ab822098df4c641b3440f98de103c0518cc698df103c66383fd18dd4bd62a5863b113d26fe31c89bea5e30a0c1914cb98d9a1b2c25c4c8581ba4ca249dc745092d24261b488e711de162c49d85ff0af11936228889a8903190c228918e881f24246428a3d147610e424092fd15f64bc40e2824117f2336c31f92f5081e0f24243847f079631bc65c85f128da337c38b86810cfa200c402854b0c9a1eec3eb879319aa20f44e689bd2986337422e93310e6e0672a61c72d0c66209a9d2c45d2661103e642840f15f5335e319896e881f17c431f83330872473c340867d19b214cc2a5864d0cba335466f80c109ce202c233840f19ba18cc396884f0a0a122c48b893c881f18fc22e92cf045220ac9d2816119ae1e4c31685570a0a24cc49b890b11d6103c1b4549188ba08a29d2c72926613d76173836911d6232a27cc79528ad120627c8f5d19b608e45fc8481038a24249d292f506a25244637809708021c5c10582b9041a0aec1d7818104ea53063668800a92312047ae8cdb047213e45fc8a3d147653042408f5d19b608e427c8bf9147a28ec06580d518de025c20087170416083415c8155050a00a29d2c4f91eba336c11c8bf90902242464284390c4619243258cd519ba1cb442988251386271c4668939122e4e94a488c99298602dc7ba54c3947a28eca60cc6f2683025c200820b028208340aa806d01fa4d02a5fc76128515276245840906d1524621c82bf065a4ed417283c904aa31bc04b94baa74b3d7466d823917f2192429b8cd489f33d7466d823917f212044848c850b8217a42f78cd919ae193c2ab8625274a527466e84f90c9233544b79491138913e621c8bf9293a33744048625038a4bd4a428795137627044e189c5129a23344a885790ce6058411380b701ba335439684f912161044174825518de52f604b840129771c5c15d549d97f2192c22e931b259e03740b08cd50c4a20ac3c98579129625d4a4553a59eba336c24085ef19ae18942f48cd90aae170411c8bf910a619c466e864b08ba4c6c967882b266202dc06e81610f261ca466a92e58af2253c49c8f7589ce14127aed47b090132a62f8867c90e317c43404481921211f49728b8b047e336c7ae8cdd09022e2c31f845d1eea4c6c06e92cf190a10e466a8161016e2e2c642882b26621ca43c991cf0f561ea466c8ca919ae171c2ab862d0af2253c4a988cd10e20b9c20683689eeb0f448eb8ca8890311f49728f5d19ba4c6c06e8cd5171608fc66d863f08ba4b3c2448481090631bc2a8882b0cfe1a04326865d0cb615fc66f8cd919ae139c40594bb0fee155c31689cd1eea241a7aec47d25ca2e2c11f8cdb0c7e242464293a52532337c23385511eba0cb42418c9918de5274a5a8cd7297a0e748f9814b082e105422a8161008632a44db8795290a515c32c89bb067e272465c883d05061eec1e354bd990a1544a4e863f01ba33544b789bb139252ee38b867f0ef21934a5cc753107d527651e8a3b0c5e18cc66b8cd501ba47cc0a58147031e05fc04694c29ebb3d7431794b89ebb4a6466f846708723d7422a8ca907a2122c48989bd290a52e27aed29919be119c1098439073a02dc06e8cd50e5a25bc4e189c7119a245c173848b057a0afc1e883cf193232a465c847506863d7421952998c7e4a629d2c47d25ca2e2c11f8cdb0c7e213c66f92998cba43ae2a8867e92134a6423e890925ca4bf45c5943521d5242694c81c51212527457d92f104822fe466d845925aa4d1c31f8cd519ae4b3c97a862d02c207fc9d28cdd2976213c33e865d19bd52ee3ca83c928ae0cfc65c83e918dd5276a4e947b19b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1df44bf8f88933b25fc73a477d85be1df24bfc6f9070d24c6aad8e691e1e04943bec33711be2654a4a4495883610b417e84952ab6360c6ac877d12fe38cc09289311c423bda498c4951ab225fc3be8e33024a106c21682fd010a360caad802b133a24c49a5937f054e3bec76a88772786120c19d4ed5824a00ac30f86150c1a186caaf808307ae015c02981ed1dfe3b54a548f08aabf0494015861f0c2a183430d955f006e01fc748805726763bfaaafc1ed03aa3c2476a94a9098a3bf29bfc02b1c66049449882bb1e160eac76a805326fe1374041537f8da61ac430f86150c1a186c43b94492786263caaa87031d2213441c38efe92631b4437c86ed1dfa3c2c02b86b109a224c24cec21719fe0c3c0858e9092ff1df420d842d05fa1254aaf8d828efb356420d842d05fa021424a8d832ab6183430a861f0c3626740158e691c4a1aec9d688af021255b43be8e6b125701544ac477d8e3239a435d802b275a4da44c488b7289222bc1238013002a55bc73f86ed054e39c49bf897f0efa24aa9bfc6db0dba3a2473a937f267639ec73181ed006d55be36984dd0e0555b620d842d05fa085cab68cfe9ab3106c21682fd010a12546c1955b1ab239a435d871900564eb445989970e66350caa98e63061e31f2aa9c2172aa53566306861f010a145420d842d05fa12546c1955b1ab2557e12b88b3132e5252aaac30f02260cda6acc2170a063564683830f012604047484d83aab6360a75dc10b26dd360e7428a798c3e183428a8503190d1256042841b085a0bf430f82130c1a012c28a84951d0a3b4428182df145f086c61144958c1a187c28a808500960114015841b085a0bf45178a791c4a399435c84951cd60a6436886ed2aaa39fa53cc21705be140c6ac8a79021655aa53ccd590c2a108c14c86f710961d5c6c14a2f80960114015826314f228ba710c30b0dbe015419b93bd04f929ee2d483c094f30b7c10985030d7252546ac8c231aba2664185936b094a12a40b88ebb1c560a8c26e8eca945f012c022802b1c4a399435c84951cd60a8c73f86d32aa9125610b830b0dbe015413e88bd11864cbca248fd31cf6042c7318529006e39d40e488491ccd021620d842d05fa187c10a84230c1a085c24a8a2f049a09545448e210052145424c8a7b14f20b7c0428e851cea39acaaf8323061639fc1578e25098a2a0a53cc4990c1a187c28a842d0426108c7418fc71f0a29e41918f2b06162a1c0618a1e94f31b7401c82a1054639447dc8125098a015c2934a2f892a106c21682fd042a108c10b8a792ab655bc5178322aadf556caae82170216085410b956b145f093c517556d861e042c731555baada556c741556d85b20b7c786556baad60c3c1848f2caad7187c30a860d0c363a4c185936ea66b085c0854a79883610b417e861f0c1a3d3453c8e6c892b106c21682fd0c3e183424a8f4d1cda388453cc5151df20b842818a789c4339b47a6841b085a0bf430f82150c1a085c1268a890052145424c85031e7a2a9c26184c51e920abc71c4a89842a085c7104495892a106c21682fd266a187c10a860d042e29ec16d82df1cd209340148515093239d45448d431cf255a625f8aa695130b7c24c8e750c1a187c28a8e6b085a108cab383211cc62a24184872d150d559e03186e509f638940199565898a4b32544ce6b085a106c211860d0642398c184933115114b3610b810b263a0c0408692cca9034f4c0414e2184e2093434c802894f7106c21682fd14e529e610a821714f229ec0144d4389fa140c73c4a2f945e00a2539c215042e24be5178a2d005113ee09e931c892b106c21682fd266a085410b849500523cac1268f0d1d061a8c16888af021213ec9aa8f8489f7085c372806309f5125620d842d05fa4cd47958e830ea6085c24c8f8500721b9403184951e1a0b6436093ad125e22ba24acf2b09323e1403186e500721a6410b827104ea12547dc82af1ca20494262808310e624be08484fb8bb209f4a408eae892b3cac24c8f8500c61b9401c8e21085a083c109842309861ad424a8d4326d624bc25384a517b212c431684fb0aae195448389410a5e03cc1848321143e030c5394d4380c61b9410b88c3131e4e4413e8d431d5e0c047d09553827a040224ac4991f0a130c37e8f2b00c600e472882b9024a0dcc1ba80831d9e12547e453358c3e08543068217049e00a424c86990a2a4cd47418f850072554c786827105420a8c7288fb9024a137402b86d70a4d554e16c8a7b09fe3e84aa9876d1f71554e24c95531f094cd6306861f0a2a126404282db0d7629ec2818e75007e559473f86d709864cd2ab2c60d0c3e145416d8a7b2ac7140c27e95618eda39e2042c6990932021416f850314f5021610a82131cea39a435c8271053e0a841518e711c4a39fc01984dd00ae1b5c3818989131e4cbca2484a7010a159c0e281e1032a3992aafce851d061ac420d842d05fa39b410a8423042e39ac191830b2aba0b6c734824d0052126473a8063098626baaaec215042e29cc5388028aab70b6c7345559842e0854369824f2aaa00a424c86991cea09c4261852905421c0c7318e25131e00cc02b94490106555e086931caaab00ac022804b1c4a399426e91010e0615dc4c78e8728921b34aaa81e11ce20a7caa75555842e021c01b810d0206398aaa9c4c314ed) (q (ReplayFast.packedGroup 6 0x106c30a84230c1a10a430d87f30fda1fe47a985891eb620b47ab8f37070215dc41b83611b85031677c8ebd085a106c2118429042e024c15482b106463cdc1be810106ba3a5c08a8b32810b3d0428f8e96809b4d5479e402f805e39b47a68085083610b417e861f0c1a1ae42818515009a0b8477c8045009638e475e80c51e8a136c0f18fd3034b249443e83d6818b012c75e80451c7200ac109860d0c36031418184a51236247c4928109110e21f425e826f0d9a3d4c2c485771b7a314c05e816b034912f60258ebd008a38e410a83d7038a07240f08edb1e6e50ec0dd829f071216ac78a891d1e790c0e26e84c506063d22062c0451c72012c20d8429018a13747a487f9097a0e02062c04b1d7a011471c802b094a247c492888710fa031409181a58102001c4b040c580963af402281db1c710136306861f0a2a00bc7368f4d0a06021420d842d05fa0134022804b1c723af40628f3703c22ecc0d28d5d04c6341a25ec4db0fe63d120d2cebd0426308c306861b02e235dc6be84dd098a160c2f18f491e0e3cf2062c0c50d9a553c15687351e91031675e860d0c363d4c2c48d58809b183430f8515005e39b47a68503010a00ac20d842d05fa3be40628e39009a12f40d2837709723d4c6c0881b1eb512f671c8ef90a061ae412b8d07116e0aec9b584a5098a0c0e9b18f3c834b140c35c81a5038a07fc0f88f451db6136c0298123293212920d2c5030d72084c0cb8567095224944358256818b084c611804304363af2017c085083610b417e861f0c1a06947418515005e3944022955b0606031212dc12d09fe2c82062cf85018a3abc27d8fa109fe12fc6bb4163963e308405f8d76818b3e140228f0d0d82091c0218ecf0056084c053811300ba086c56c80c50122220c4448b6d10b222dc0b1825a8607229c0d28085005e39440228f0d2ab63a0c7e382d1081e22cc9e193631f7213547d0955509f63aba017c1a5083610b417e80851d0600ac09284bd1e1a012c1818fb909ba00bc3818f850d163f1c4328387130e1be4084892b1e551a2e99a831f0d163caa381c4dd042e015c36b80832892042c966898f1e56219418f8fc6805f069420d842d05fa02140158e83097a3c3402583031f72137435a8ecf1d5e01441d6802f10e651247d78109131e4e4479587030daa1b5c7e78f850b524cf2181c303098a4d8c7c243039d9e0c0c43a932f05d63f243f98ecf0426183430d8faf0b0643d42b88d7901863132181c12506060e140418faf1de2015ca548f84897b049416888b7289212f47dc93631f0a015c2628082897b0b4445b9449024a13741d68083097a3abc02a8fc7266a0c7c795438580a6072403f430383c60f5c01b84cf09ca3abc7c2933b1f710326053811301910696181841b085a0bf404281a5070a0b7c53c45018de6552c14c4495842628ba1c2c02b0c3e1834712804500861454aad8e690a0239fc1c2876d1a861fcc732860d0c3639ec2c185711af90e167328e6908361834214861b1d0e0e142c484948a031ae44b893691312229c73a84c328310c0e0d285010606229c73a43038a020694042802b133a398c08c83031cfe360c26595609b0700ac08c83031cfe015c0418875265e4da47108e690d76360a710c02b0096399435c8fd305d639ec3f98e86933b00ac4ce8e790996357a6c1d55b275a39a26afc057042e042c18f8e6b0dca4b324ced335063e559c7354501834a0214015841b085a0bf40928501133a015c6af83031d564cd418f8f270dca5592181c0570d6213441814d5f824a13144bf499d914e0b7c7c0861f0c1a1454281873589ba35da384c70907591a2e02a86d9259914060d2808500561a2c35d8d5f0a02015c26284128a03187c3068513133a1aec45588b3132e049416f807b083610b417e8d83028a08747bc8f8d0a021cd440d8f949b07350c5904d5f8eda06924cec6bb115622cc443812505be00acab180c9000e104c3b6812505be01ec20d842d05fa187c30685131642051410e87f3133a3de42708f7c933b132c2678f988d17069416f8085083610b417e861f0c1a1a2c4ce8d5f0096098c28a8d830a06084c6118d5d0c1a186c71081711afa1fcc2c14e218fe635dc26d8ec89b07183430f85150836084c30d84b90b12558c6ae8c231b0235f43ca81711da5357e16f807b083610b417e860d05661fd425c8f110a061db430f860d0a26360440d8f12933b0b7c0d2841b085a0bf430f860d0a2a26726acc5771af92676ab18d0692631214681468b824a0b7c03d81a5083610b417e868b03522c243b681448d1706941518931042e1a2a498c1a5024a0b7c03d876d126125fe28190fc9263106c21682fd0c3e1834289814500021404590477d93324dac25244958aee0d8c6af41a5885a108c24a83270602021420d82fd042e06944bf802b12621df471280452ab639a435c8337275a237e9b488de9263187c3068e851caa0b7c28a85031a0e024c59041a5892a0c04042802b034a556c49886bb275a22cc9e18337085a108caab8326834b10b4211849506460c9c042841b05fa187c30682170a2a06944bfc10d020506960258301005625fc0d28d590efa13144ce4d59810621d443b932f27860cdc16f8e650d723f4c1758e7b1d0e55643f98e7e834b0c0474282df0a06341c1518fbb09ba06924bfc057133a) (ReplayFast.packedGroup 6 0x3de402b8033009a39e402c8001098a388202cc04d1b06016400380810dda0324216842305460a6453c83268173069c01980b9000e14d427f8e75029e059e0b38e74817302e40d3c0071c82032428e8e548193013401780591b06001c3b480808173135c0268d8300b2001c04080b9019239d20b3c51d1d09053e28f8d5f1cc50326017851d1df102e6026802d164201346c18059000e0204017861f0c2a183430d80b91dfe147410740b9817200b40268d8315ae00bc02c80070102187c306850f02ce35041518f1b00aa020c43a8873110a04240648959029d059e02b8d83017200b40268ad700b2001c040802f0106147443a8877110a4f0c0648167029f0a8c0a741678c3e360c306850f009a085c58994830289053e3b4861f085a1854211860d0c36085c1918eba8173059c439810910ea013416c802d1b0600bc02c80070102069c0a7851d0172083e3b48f0e8173147499782cf005a187c10986150c1a186c2878769094a1a1434486bd1faa147c6ac936f1da24b3479682a30171053e99782d9059e187c109860d1dfa143c3b484a51f121a2435e89591f1a3c6c6ac82a31d8202e660880b9029d069e0268d8315ae016400380810c3e183402b80551e363bf4151850f0b49059e02682d9059e360c56b8059000e02040b3805700aa014c78d8efd1dc20a8c54483c500963d7c76081e1010d059e026802d1b062b5c04140818c3e0854109860d042e39fc7268f9d1f0200b456b84cb00ae13fc04082d91e1609342878c4b154a2a9c05c802900963b2c0a788750105053e997885f02ce128a040ce7f1c9a3e747c08ad709fe015c265802d0c3e0854109860d042e053c785824d0a1e312c6bb8aa70052012c1348ecb1b6a05ac0b88081278e128a0a7c4ff00ae132c01682170a3a020c2098fbb10ea1a1444280c91d564b34085831f1e4d001e02680591b064d8c7ce8f451f76393456b8e1f1cfe085c10a84991306093c014802b0df2083c26b84ff16423c2c0258ecb000e0b7416981a71dda014c0e4814f01020e2443a89b1265e0a7c2518f6b0aea15b4290851b07220e342cb41a7842e085424c824f005200ac73f8f9d16423c2c0258ecb09fe135c37c835b1ed607841eb8875265e43d49b08faa829f014c0a781c9010221cc3e181a6800f013402c898326c639fc7268d8315ae3e7426b84ff042e085424c824f005200ac5908f0b000e187c306850f1aed001e10b82150932093c014804b1d960b3c12f82f10602001c47183369e8b01346c1805926c6393456b8f9d1cfe085c10a84991306093c014802b005e187c109860d0a1e13fc5908f0b00963b2c7a281a9028a086c5724f458e3a1b2c9ec841b0c1a097c3a88f378f3a20aa590c4d716413c463ce87909df31da47424bdb81064f4c4ac488989ae3c7a2d8c0550b622562063c4d71f45001e016944911124dac04180870946001c0b680c696430b449928bda93074d8c6c18059009a39fc7268f9d1e4e0154092802d09fe135c041887510e64cbc08484a50d0a260c13e8b211d55360e02c804d1b0609bc73f8fbb1c9a3be478893511e4e01544ac88bd26d24d54345804b05a23c2a788c04d00b209bc7268ef91b062ecc73f8eab1f763b2c78893511e4d3c460538051005a0924087895909b622f47d5885f1092053c7764f0982822c2a77cc05904de3e047268edb898a103a76ac2150426012c1b981ff03253b4e19193349d93320c75ec48309123dda710c6c10825370e974827c9b071dac0174d81898a136c7be4d7d806200b47344d79898a229c7c04d59809654fa02cc02f00b21dac6ac4d5d898639026acc40f1a87137426a8e4480b3103c26e805896672ccc6044c238c3e1854306861b1dfe1a3c7c4405980b201347128e551c661a3e36986b723d60e9a02cc40f09ba389472a86d3098613647208e491766389c10b8215049a1264014804b1c56029c01c86b5269e21249ab93551cb638bc2c686f900b2053c71a8701073e1a3a5d9c42d0846085c0859353070d2cce9a882b696430c0499a4ad98d4a1d4256bc133024a39e2556ce691cea0dc602b837094f3052c98e4a2f9c82395428e8e44933b018c4d749618906086c60643d7810e0f5c0998e789257015c25840c58e3a4f62026c0c51e920134443c4d9081d01360628f49009a3d14736840f110e137471c48878426010c75e84c309aa3cf410d88871d2e0444495809501222b5a495c21311063b6c0e38b6a910f13ec7a04883842a16ac0dd485984d20bda026c68b018a3d2420784c300991cd6261840e8e0713fc52040c59cda187c10a860d042e0314381802909323cf41378f410a1e13fcab44703805e1dbc216824f005e39b430f8615084618347a0850f09fe1da47a78323105a2a143ab8aac8d17085410b94a4897b3a5c2948f4e860714a474b4085810a3cf20d2c4bf081d040634e8750818b00bc3b481011e8a39b40628e3909b609bc7a084ff06063af40f181a521e90c0e09384db0056012c77c8bdb124a21f41eb8083038a07b40eb80551e6e3b6ca648f1484df1dbc01740c5805e1dbc0808f4500863af42b8861b0c1a160c0228e6d1e824ebc27f80c51a910406015802f1cda0404021804b1c723be43b48f4f04de0b863b78f4084df049c26b851d17b63cf449294a910fa3b6c0298082820300bc3b48f4f1d7a))) (q (ReplayFast.packedGroup 6 0x39ac21195471cc6083e1848a5481931a8c12693550192297a0a7c0070426083c0228043029e39a475c821b17d9053e003820f083610b402282f718ca010c026814f05b239920a7c41b085a001c107804505ee02040268213029e096c20784c31cea229c5d991ff1cc5096e0408059000e01342168423027a0244731840f0986136473a8e7b114e220c74283271cce0c3c0e38b9a829f0b640a7420f842a085c51580288193130c77e40818192020473f804d085a106c126801305ee3c2c16c820e81930164017876b0191044e2608faa8193020473f8007009a032412d842d08460c9c089425b80b213ec003411381023eec02c80072aa60bc475585291f0103267dd842d08463c9c191830b042a084c10b8c0914ae00a4021821b1d9502061378059805e020412d80590ed23e7202cc00700b2093c12d8215042e0b740648045005212647bc84c314c1032612d8e79009a016404082dd03523a9408986f305320c040038001074e22cc9e180c885bb001c02c824f04b61ad473c861f0c1a143c026842d042a106c10b82a505420bdc16e800111564da44c4835b005212647bc83d78986225a1adc0011ec6106c10984290086024c762837d092a0d7460d80bf1635096e30f860d000e0164127850f009a10b410a841b0426085c1ad812d07ae0aa415082f70a021264014809305a6135478582d904b514062808f0b1f0213fc01c82d90d824eb425f93250949140630f86150c1a186c26a8bd921da249436b886b074e3bfa1ebc217042a016412783d70052013404081a906b604b430f860d0a1e13fc0a389f687af140402683d700b2001c04081a906b601145ec892510d60e9c748851f1df9140602c850101010f5e01780590c3e1834003824f0a1e02043b481a9009a0d6c21682150836085c27f83d7093200a4022804305ee3c2c76582d909290f5e755851f1f010d6e040802f06b61da473f435b80b202041ad81a91cc6001c1278215042e0f5c022851a87af093c26a8e63042a085c1eb851b8052126428f8e7487af010c73283d726ea3a2436a91010aee15c474387f71cf50f5e0218e651cd2106c2148e7106fa0d7468d435b800e01641548e7f02cf13542074081800e01640268215042602040b382a505420f5c1ad8e691cfe3a14738803f0d6e13544328989265e4da425382592746159c1a88e650086066a1adc04d000e0164040816705420f5c9a8851b06b6048228dc61f009a001c02c860d0a1e02040b3841b085a0a8417b83d726a2146a1ebce791f463e74347800082cf020430f860d000e0164127850f009a10b410a841b0426085c1eb81671cf23e74290849905e200a4180804505ee00041d38c071a0e22cc05f932c8a4302040b38f9d0e6a3de20b3c00700b2093c10a82170a42011401484990ada13fc0b3456d8c3e18342878a408a430134003805901020f5c216841b05ee4d4430f860d0a1e146e0b384ff1aee12fc26a8f8087af0b3c28d83d705b9146e0228a8887af0f5c26a84a39cfe0b6478543d7849e085410b83d702421264014802b0086128c16c8f0b1e1e1b4c87644a3842639a473f8e851cca1b04369910110ca26249b4825902e2303a1ebc4ab02ce0d6e16c851d1e1d02060038059009a10b421182a90dda0a641938ba301020b3c01d8121034a0b7673c82d9000102e60d987d90781020610b842d08460164376800705520a64193861f0c2a093c01789231746040c306850f009a1ca420d82130c36124c33f808101720b743fa83ed07c21604415896506b6358c1eb8c1b184a309c5b68c2b082705bc9dc43d784622e021adcd5b183e2ebc6b78d6d1ae611040b593b885bb1b0c75e82dd0f9a28e4356873b19050b7610a84230c1a10a430d82170782087c0dd8583012200a454b8a95093e2a6a05cc4230c1a10a430d87ed0fe625743fc8589078207dc2f940818836108c2498007009a10b430a861b0fb216d42df87f917320bdc764405980b2069c02c931d00b2013400380b9083610b417b82dd01020874090c61f0c2a183430d8e7505b23bfa040c21314e6010c10e80931d82053c73a405981720164026802f02420204ab5876906b60e441d388b726d62f621c8ceab06123c9a1adcef706123a42040c04d0242108c216832105ba106c05c82f701021a8c53882d926aa3bf2040c059009a04840968423085a0c8416e80070c3e085430682170a1e02041ad80288243108c216832105ba0164003804d1cea39ac731812106120d6c1c6c68b26a90d6e30f860d0a1e0d6c5948535164d0d6e0498d0f0a6a344216ec1a500b10b4e5a88ae301862c7a0d3c42d08463b4a05cc059042e085430f860d0a1e0934003804500520694040c4990e0639d202cc007042a085c0408f79093201641268045005101660d38e79009a4c74752811300b1020673c804d025202040038215042e069c1268045005202e451541a79cf2001c026842d042a106c10b82f700020b640d3892e841f085410b8a5114a600a20d3c2130086024c762814f8436301a064c33706723ea416782d9090a00047b1804505562a2205cc2af0e6a3e72040d31d00b33c7c73c8007009a10b410a841b0846085c1908ea5061227ac4f48029008a0bdc00082d91631001e2168423042e360c00380b91ef203247d180590646042c2948ea480b3360c05c8e45000e) (q (ReplayFast.packedGroup 6 0x22160e78e6690bf4d4471a45978b2e3e72381c6cb05ea09c212dc2132aa2096a347c50b27e51a1609c80068b2f12fc7c0457fa7ee2b0227dc00d0082001a0fec0651e8213ec74b4085800e0194035808482a7130420740bb8612319a017c40f0176394426e84c50066136c7dc8f85005e3eba093c6e31e0500be01780751de20074006811b1e5601c4757804f1e9a00dc3fc8f6e806f0c240ea8395006e4f4c13c40bb805e0034216841b00ca01ac0338eaf1f0a130c2608fb91f5e049c157824305fa0abc05d8fa1027e47fc7a641279de202ec7d0842d0836084c10b81271d0604fc17c80e6824f3c3410a841b042610a40938ecf03fa06540c9857f0ff20dfa093c11102a63d32017c02f024e3ee405d8fa10b2e04fc3424597824e3ee42cb80410d0b39442d2c4dd081d165e0938fb90b4a3e144538fc70da6126435a82150426085c34580e7023600a41c382cf1e5609347578f0d00b60c5401f85968b4b049c39a8fb88a2710b420d8213042e03a4076804905f1049e05d8fa1024e39449b18edb1f09049e093802f029f04fc020809c824f10b420d8213042e0abc00382f9027e0104073411b842a085c1278077005102ee09385330c1a187c286851301763a0c08d8149085a106c109821700820be4077411b8a66183430f850d0a263abc0938f0d01763a0c0a793f3059e0104728811b09ae0144360803f27924eb22cbcdc32759144e09380bb1d0614cc216841b05f2053c09c81151ca1068e265840e829f187c109860d0a1a03b2093c40f024e068c035814e834702ec7418049049a085410b80290932053e25f8f84822b135c20740bb816e0454757814f01761a120a7c597024f135c72840bb8b4a165c7288127022a3abc29980b70d1e3ee4017802d00aa020c43993b1021221d413b82490c3e183405b8513042601c40368f851de2053c372891d09620ab40d18c7117da02ec42f468f8b2e3944093802d00aa020c344c875265e2f62342cf2b00de001a2d2cf0d0b2e39440168b211e99165e08a8eaf016e01940174115822a3944291851f1f8e22ec7c24115816e045400380770a3e3e1208ac4d7014e04540288f2b075a21cc07d83091e9903ee44580fa86b70034085425b84260d6c109825a8aeb052c083456d9e92134479e452180d6130c750451b89f61252178c07705e11406466891489f7148c28f8f88892b187c30a860d0c363a949b7851d1d410d6e56a823916050b5e0268aee84af2ab473f414f9e563bc47c28f6f1f421b9426593d481930b5c38b8007001a053c713806f05ae106c21680c905fa394471280711c8238d40368e2f048638cc12b88af021225e448e8e3d073e1fbc72d40c985ae001c0a78e2700e239040378e350dca389471c804d009e00341ad82d9019238cc1568e3d0ed238d471c8e550616518c2428e5e86b70b5c003814f1c4e01bc71a8e39009a013c16e87691ca90b76185949312b10b5e003814f1c4e3934038826f9aba103a0bac3951a15002e0058174829f001c1378e411c7201dc71a8309084603cc2168321029d09be16e8e3904de0c3c72a8e25009a12ac16b42dd8a3e3912137c00704de03cc71c814f050a05048ff42d78ed61db47288e4d1aba25fa064c2cf0191053e079814e84df03cc71c842d084638d41908309029f01340a08af281930b64a6b8e3281031f442da405983ae164c16b404d800e01347368123022238e40328e96809b04bc094811d1c4a01947314007805e03243a480c9005e001c02c8081009a0854211821704de09343658045055e09d4014849905ba4b6c1ad8129029d0d6e54a833314ed0b762a789e484df00bc003805901020134109826f081e04a416e82d906b612540218eb904362b5224ac40f009a0b6401780590d164d5409084c30ede3c2a1adc2d9027a024c748868b26aa04842618f0b0ed214a478742dd842a085c5788093125d09be02c8007009a103c16e95531cc60d6c08e826e86b701642a780c885bb001c040842d08460d6c193832317660b721adc00700b20204216842309f6229c19082dd8552053a137c02f000e016402695531cc62bcc187876b1d090326017800700b20204026842d08360324022804301260bdc3b5826f2aa60b747428e63061e047457942dd82520b7416c8af085bb04a41098f0f1d223ae4187821b15b509be2078059005e106c21680070192011417b876b0102024c0268423064e0c8c5d982a9029e04a457882d90242130c785425baa5e2d2a0a7ce7f098639d2089c113098613647be411382263e02064c02f00b21dbc0a78217042a03240148499005e001c02c8081009a106c211825b0ed609bc15282a1091e0b7409082d91e163bec78984c3090a2a5216ecebd14e909be216821308460c8caa9956b143e55740618a8684b7053c10b8215019200a4017800700b20204026842d08360b3c17b82a104b61dac24c8f81085a108c1918fbb2aa614a4755425b893210b4211876b0646554cab58a8309863c6c7508f8927224ef4aaa414f842e08540648029093200bc02c8e750ede1cd473f40c9805e001c02c804d085a106c10986150846093412782f70ed61dbc41683232aa655acaae8a811516287454280c31cfe3a1474584c309b220dc73a8e7b09763a22040c08100b2001c026842d0836053c12682f714a2032416c84fb049e) (ReplayFast.packedGroup 6 0x391471380c78ed2225a043c087081e0144064802f1c7201fc24c8213042e350c285813b1c4e031c08d80ef1c6a0b3c17a93911c6622f401f936912e1031e02880870192103c6a1813b1c4e1ad437e810d1c7201fc21682130846003401580470092229c7158e331caa0c9c1878b33018e09640b5816504de0bfc19c8e3511ba1be499e87c3108e1634a208e2e84df122472f40c7915e22cc08493c327220ce471a8483046207e41788e3d07d22e0a043c40f00a203240178e3900fe084c0438e4d1a86142c34780ed001a00ac02482cf114e2ecc71989711caa389c459830f023a4cb2043c0c9010e021203fc05100fe09bc03f80c7081e13542618f78818f13ec03f802f03fa031c0038303070a1cd479e438580d21cd478d8e750db24652181c0650a42103a03fc07f00a200bc7a48e4d1f0213ec18181fd018e001c73f806900ca3c9c75586e523290c0e03f8597081d0b8601f838484af0134216841b16322c2c15782f683fb04fc34741a7807e1b049d641459e7a3d3c032830280ff1c2c01787690ede014403f8007028a07f40428041145d05160d38145034e10b42118323000e085420d8217145e55ac020849304ae0ac475e8a7d14fe00a212bc215042e295452b802883fb28bc003842d084604e41548327053101fe01787690ede0144006807f010a07f4034806f116d07f612b81fd1c71095e2168423064628bc032956b0836108c04684930ff23af468640858426085c073874901d101fe01787690846187c3b78051085a183402680c900ca01a419080850a1e55ac9e68b2716520b8429a8fa280a300bc028840f00fe095a170c1070a3612542948f78818f0434347804c80ff126403f811b018e001c03882e1005e0144211842d06421da4ab58075081e185421483911db23cb426d8f230fda1fe442583c71e623cd478b8399106e365a1c8c05105c2103c24c807f0236031c026800700ea01c40178423085a0c843b480330dd60e44ab5804f0c2a186c25184a50fde16e425a44a589b63ba401b8f668947013403d841b08461fe424781411d7a2c921c8ce931d623a3426d85b103aa3a9c3fc8e9a818f01fc170802f018e043409981190d1e3a94038931c818f00bc028876900a200cc988849900fe046c170840f0722222406385b109ae073c7724391805e1dbc0284385894a4c949d642e180a200bc20784d705c101fe017805100fe095c207433784722daa12bc76f098a135c7bc410f821e2b1c0b68adc821f05c40b78abe810f00349b1407f801a4d8c028c40f09ba103c043802f021e01ec21682130846085c26284d71f023e7424c850b00a2046c34780ef02760bd41908391056e319a028c4db1f5613147c08033085a108c006804704ae35e47658fbb17663aac1938051066e01fc2d888731e4e1f0c37c933d03f2211c2c6838929563bb219bc1c50392220c77642d7849a01240144257821a046498e8eaa810f001c026804f010e0e14037825705ae0cdc735802d010651244c78688866f001c1c2806f04ae021c16b833700da013c02686d9094600b47368e751cce147c742899d27aa1acc73887eb1d0d128e36c8007009e01342934337800e013c0268f491cfe3c9c7dd802d17b50b5e26e84c51f01095e017871d000e0e14036806f010e013c026876b0ada095c25184bd060203fc262804d000e013c043838500de01b425182d71cfe39ac28f86d7270a1e140848e87130e3c0216bc007070a01bc027804d0c3e084c306802d010621cc43b81092786143c5a88ae301860cdc7a493851e29095e003838500de021c00d801d009a01ec01782130e821ab4365874305ae0adc12b8c0f1a0a030c6a0456d805e1dac377856d1f0239d478d8ee11ef23e4401684e3290251522b6c51f005a15b42628f271dda25ec7e0456d89a24db228fce7f1cce39ac74484d112f512f61c2802f0ed601ec2ba44a39f0239d47bc802d09c64db21c2c087070a3e047508e7509ba1c221c2c385005e128c0168e630a52147c742876b1cf1128e00384d1009e01349b643ad8d6a12921c2ceab125e00ba16bc56d098a3e0473a84e31ef21dac6114145897a3cf207dc76b005d021e003807b00ee01c404382b7028a01ec0038077010e0adc2118071085a0c84027802f0ed603ec7938ef71e2a0b5c73540fb800e013c07d8f4f1f763c3c74282d789ba1e6207dcd7d27b6001c027804d01f6230ca248083075a0c5467f810f09ba128a087c4dd1e9103ee36f895904fa0c5474b4087800e01c403b8075009e013403d802f05ae0ae41c2876b010e3d3c78a8e971e9239b426e810e810f03ec0438eb11d5643ec7494087810e21cca248109131e1a244c293d11f751a2679388651e5903ee26e83ad006639fc7768391014e136c07d43ad89ba3aaa1c2c07b000e01dc16b82b900e201d4027804d0d12103c1c28eab09c63a921c2c07b1a8639fc77683911f3a00b405384e101f703ec7d588731daa0e147654087810e0eb44424689800e01c474b8f491cda3d04271868907590b5e4b28f491cda001c0388e9700ee3c54027807b09ba043c16b8f4e92cb001c2118071085a01dc190804d00f60b5cab58f0885af001c038802f0ed605160a282d6925f14a428f8fbb0ed63e7248ac3e107f206f2381c0490e05238e28f8e40916f146c72248978a463952445c7f71055)))) (q (q (ReplayFast.packedGroup 6 0x4c62744c37d0d9a0e02743c6d90e013a1603a81be9d0711b407a87570cb214e427388da9cfb0584a7a41918322399a73dc37f0d9629da73cc2b5057601a49a54e7585ce231c46786011ce3243c2824e6b80da06e2734c2bf05c5399e2f092dc9ccb1d4ca144e6388da03d4a784e5f8e2e1dea72dc5e9100539563ae88448e731d6439c4e51841a080c2f481c2954b0344552802886ef0ddca7a4e458dee1ff271ec659241138e60328069064138d60d789689c6747ec2474e2f8e8e1dca715c70b100529e62af87cb0f4229e2712c6f7100538862f485ba9c3f08241bd88009b87130c8274db586860ef20c6c453031a03841124d79813235e402182249b0726ec6bec9c90ad935e602080989aef019c0dc438b8e1a1ab2188c38b062135ce020809a90771594310436d86da10ca188c469072e0c4441d4d6f8d8209126b6c067037d357e02082f69abb0c9c19086f31a8701a44914d4185760ad468dc0692811344603491d49a1f038417b4d078b8e4c02604c4ad24710a5e14b81f9052a01cc2dd426b868609ac4708815181130ae5d583cf1a5d309e9f0879a984b10f44114c238f56545a60dc4570f560e4439f8a769823115c49d4c0f887610e46144c098686238423a8817125d1ce639c84f0980f1bbc3f24bdb84ba0bea5ecc74707212ece37386ac97471ebc1328382973709541bf4b6d8cb2494a599c283077d1d3e3d0874e965b1c5c3bc4b298e2e1dca590c25314e12c6e16184790ec2095c52886f7262d2c6640b82c7086509ae229826b0f5e0dfa56ec06501392b6e29e84ad0a592b5e38b825d05692b1e10693bf040d178e2f1855928592ab610a834525f12a9e90d91c7072a49924f4ccd7111a27a2552c2b500d20aea54dc26927e92a2e0398298951305f40c6802893d318cc39689e8950f155c2144a858046040a541c46519412a0638e82f894ff109c20c842d14c129f60bc802894f30d1c3c84a7786fe0e04025827094e70d1c3d0938c94e30d1401447e1865e0afc22386330e5a030446e88cf121e26ba3eec7e10fb929461918a51064d28be9678a2f045529869879153086529562318cc094a301bc4914a2f808e03aa50fc34708651e2e3c586ac943b01a414a49eb8eca1ab23eec7dd0d5927a606089af8a723dd246ec72d11b9267622c80e505f926163b0877293070a2c15a497f919a54621c6c25d071a0df2342c4550d09062e0c5858692db0b241f249658ea60c5a497c6ad11c60a3c1df48e38f9a1f5c35648dd81820b9a45bc2e70a0a225e48788ce911321dc3b9488588aa4b3a441c2c305f121de3ad875f0d59035e25e80d681f7130c07d403780aa00da432c6d928d1218e007940a8827110c209485f88a250c2407c08f2a1920362ac95008f8703fca9047998a6e54ea3c2c6592a6d1e0e12095428e9f1154a0f471b807e4e822ecc05b0bb11c2640687828dfb203c38d456d88d615b21c8c45707211ace035814e84b7198c12d451980c61462347c07511051a2e317948485d7136ca3b403d807a0baa10fc067043d1a2622c88628d0b19148ed466b89324d3a30fc06128990dbe109896c82371b2c08d40c986de0322301c45129d100ee157803a8b6311e43b28287262d165e115954501d515d614194108adb195c7e645278f9a1f5c3a045218cba11dc417451f8c76152c33c451b88b2518227dc285056a0acc3b48065064912f606d94d8894b0a1c3af931689470374a84449788a6084c06d88e10c1608b20a2c7170289125673e8e7b0c4100d622a82288017029c01a800a87cb11d41f2442989ce18b430143918f561eca1c6c427082e097417c438588a647f41bf43038fa21ffa170c06f28110b5e324822a85831d3c24b425788f21d8442241fd8f9e528a0a2c0db08b209741fb93090576109c046809306fa05f49f4412184ba0aea08dc04905ea09d2089c6c9018903ee01986b513721b5c35a9419006626244c3932f2762129c2e3892a8193055c3c440c78d960bcc138408580ce05540f781be80ff085410b82d680a30b0413e404d805e014402680851c4e032472280c7009a01440648e45010a389c471807f00a2013472480c91c8a393426f8e39010a389c24c80fb02364d3471a40fb9c92391472684df1c7200349a6885e819300bc3b7811300a201340428e2700fe39240648e4d01f6395436985291c82126408d804725f638aa089c051009a0214713807f1c9200bc71a805b1c6a38e43b58e5502261dbc72641138d6a13644d7408580a20134064802f010a0034089813b0d1d044e028804d010a01c4720807f1c9201b471785930c2a186c2db860d1c8a131c33c8e5f0cd63802042c051009a03249f6807f00a2013472480c902763914269840e809b013404280650d090216026807f005e10b4211840f010a01ac034808d0642044c3b481452ad6319a042c4fb000e1a2c0fe9355010a3df42698f78810b130425f8f98809b01fc0428007009a0484035811315f50486042800700d6185430d807f00ce16dc2118069085a0194190804d005e1da40a2956b02420abc585414580d60512090c00700d601942118069085a0c84026956b04ae2c9c59684ad024109be20082b4810f1b041704085805e13ec042407f810e01fc03584fb0719059604d809d04020ad2043c07f00a2021c726933b00a200bc0438e4d0ede) (q (ReplayFast.packedGroup 6 0x172469c520b89aa41aa896cb8704662fd2883d20b220e44b41859110a41733fc925920aa86308fc5014db9836636e2a16c415078150965fa856d1809507e65b856d19a550762f4933e955f17242e78aae868b05e41a254198472286aa08c6530c9e33daa05c653160d502623d8432a8031be435653f5849616d29f9c4c320814f86262923aa7b7131492e53d5a77e4de69bc906aa7a740f42619036a7a30cbc6ba437f883e10541bf53cd830608329e4c01f002203aa54dc45305f22a6c17e44b98c9612e29e3c5c919d54efe26e84c5250d4de626190509bc7189c3128de2a6a34e244004c1f98da4d4457743458ac20d1260cd379183e0cc460c537986660cbc6175193a9ba464c9bc4b5b8c4e18945ad532da65a2bc29dcc64b263602ac2cb46c58d8a1b1c1bf4c49989237ac05f8b4ea76f4edc5e685cb1bd94ede2e885c3179d4ebe33193ff158208cc56a53a995de3f9611e8b7e82573f949d4812b026a3f82286c6470a192b6634b8ad88567093415944b7817e2fba06cc0d900510d161a284b682031a4c0804c578c5218ac3138c56a74755243a853a198da08e45f642b3849e0aca9c2d2792546134482e537f999208e45fd4337866e2e241198bf6866f08fc19b4a7d808629f404f536f80d6011404e536d818202f45fd5361808a2b723c1c6630f0620c4570823315914c7699e931ca6a7554457c823915a94d461998c64a43f18a43138ce696132c2490f4de98c52189c6f44a71a61e29c4219531d9906325c1978af8a43f343498e8d0299ff0c3c184921e961333fc584524b862a492a9a7caef269b31b41988c6685af037416b533da67a31f41988af0a67b0cb41998af2a66b31b41208aee8747118c1d1532d99ae2c12992c99f19054c761978b0e9c0f18a431386251c0d4c6633193fb158208fc57c515b98ce0cb46324b0d879e2c328aad035207607848ad4b0996122c2a67fc333066233fa81ad231206a078c8aa53098e5a111ca614b09865a2c22982c6450d114c0600c800d03353b963cf8ee4a5f3025c0a44f238c863c8a97bc46719f54b9e17e804b284906262f7818904194b7632187a310554b6e0d7828d07854b3636186c90ff9494e227889aa4530a2c15c4eb99d723302406c6451019486e322822a8537019414d400387d60a0c00183e4a41b1b2c13a4eb99d722e4a392c01f06921c92904cd2f1a460f2c69d4ba387ee2e8a687c25f1a1d47fe3228582a3fb03841d9c1810449056e1d9815a9fcb4ea47f28129207147ee007800d020547ae32f882c8f174c1c3c58620a3b71d348eac7a70f65056e0ad919498c3318411a8df8a3330fd41318095056546563c6834e8a5f196407a852e85270a4c1e14a1d88822872693c401041528763188d26852b0a5450e80730405463e1088c00a2a7190c2c04fd58c9206047ea4f1783563c5a880cccf046a300287ed2e70ad943ee21e83cb0d163c4e97b93b49d431d5c750435584223c4c1aa82209ea705ac7a950f588a24b2a876c3152419421621b83689fab038c1134fd382360aea7e7c43d10493f369148fa09f931f2c3ea947e9f8f05bc1b44fc19d9635ca7ddc5e10f713ee637a93b69f5f05bca8e4e83857e0cbc7414fa9857e10fc43f499d8e9226727d1c79519d914be3ab852e9f43110c4134f9d8d261b2c73c45a78d3e169a7ccc00f003e06627cac6610c413e46a7a954503310d66464887f06b20b92160c45b05813cde22d8f369f1b098417d471384c20ad21c5c71307153e262008f858e2e0ae279ec7d11e790e961e683a49f0311347be45fb8632236c46a85fb10fd3c162348f049efb11cc9fc478f8f1e15841a74f798e8e3b843d94f7782c20d927bac34b077d0d9e19f83669edf213c67c4f6b850611d498b4f678ac61e42750c46b1d421f040d094009367200c4d988049ec71ee43fe4f5f902a0d342194f5b803e03a27abc7950c5e05bca2b4ea18cae3a827a9c16f18b53d3e126824f05693d3613087b89e9317a43ec88029e1b190c8c7440d881a0cf4786452f89ce14e42974f4583423c2a7a0c34907813cf62f0945c9e6b11342494f318e8a168a3a5c6470e953cb620c8ece9e1f0ad478782b89ddb1ea4776474b8e963cae3d385a29e4f1bac3564f158f523c52791c7a90b450d561ae835523320b8a789c43f1e250d5e1ab82e29e3f018c84285189e370f9421385749e2f0d242ba4f158bde2012789c8a1114a162c46683529e1f0114a884f0d877e09dc18b4353881a0d4c1714f0b88d61f04a00856c9e13206c9824f038f261ff277fc2c3261a3bf617c80491df71b1c1394ef986963bde3cf890085e31f640d9886905e23882778c7ad10093bb62f787fe9dd3004400c80989dcb1eb43564ee185fa0be402489289db3008400980e89dab115ca6349eb8ec627aa769c43905cd3b4600681949d9f0c9c191806f27d93b2e00b800d01d53b2622a8ec49d573aac022837c9d8b060c47e94d8985730ac69d4ebd9cb2206c7294ebb8592034c8ce42d585aa208275cc1a119e53ac642789e89c8b1c2c7224eaf80e60c92755c37d1d1209c2753d41d05d13a9614383249d431f044204e9b86861ebc3d0892e9d2f205ca434a1f902a287a749c32706421bcc4914e9188ae475a1bbc3772a2d3a362b0862083231ec4322819091fb3a2447e837c97371e4c5cd4e8b88ee) (ReplayFast.packedGroup 6 0x152c07680511fd222ec86890c10ed6437c871866300ca0c6485a86b902ca436c26081a905b642bc02293610556026c86481c512c6091485481ef214506a626080ed216a01940d490af007e069c682871b115e0ad42b3857123be477485190a9001e07ec07841a9a1824d8415590c9090a028c6b541658aa2437c20790c100ca4df485190b50dca059416d81a9215d0596032937d214642d403186e502ca06a60229361055609fc86490a9095a50ca0b2d0b500ca42bc0b2800f1132069a082c0510aa2152c076876b0352041420785bd1fb208742ed45bd9fd61ac42de85db89863f8a2ded45f1fbe0c242de41058aa2152c076805103521db43b588bb0bb61a34076840f0e5e1e6c08284c321651e6e26190d6820b1e6c26184890f7e041486390ad214e09fc0fb8045056a0282082c0650402028404d82ab001e42ac08282db0602069c46f83348f7f1b6435894528f470b6c9d6479b89861364867472f8986434a346c5db117615442a580ed00a206a4207868d0986435c85984890e13047417f468d8986422a2edc8bb0aa2152c076805103521dac18c840f098617f486b90d3211642ac244811d0bb517f60348045054202722edc2db0682069a276c489023a4eb41a0c8df067506a60d48fe086330c7c08341a9881e22ec26190ba80a315442a580ed0eda1dac0d4879b218242c486184dd1cda39bc3a9866310ca26349ac805121761bc445384b5002e01d42c6885d214a21f485f81d70bb5014636c805510ca261c0849029131e51249d889890d62014412490c50a66092c34694890caa11a44ca86b101ea1e8c15f831911b6235c2fe84e709da1cbca4f881b06821efc38447a39a0a308411a822f1ad60fec5d8479b9db615442a580ed0eda1e6c3d186f1114e12d400b885d09ba3a0473f887d09b6436a43ec6770b411e8e2d290d08f3706a403d85510a9603b43b6876b025e27cc4fa8b1f16a22b8c3cd872d16b218f499886030b46105420c8457168a2cc41968b11164e0adc3ad875f064235643d1821d213a05c45a9479ba1ce437c86990b7043a424c24482fe835315442a580ed0eda1dac2d281a88d1b431426890b901f642fc051848703ce17c45e441a9a8be438c86f90c121a206a4262868d053e4324242812f163e2d445a2872d0c062d62346d0c100f60aec85782db163e046484888ad063e0f8c6ab83311ad506a60d490910232131458845bd8db21c044c381090bb214647ec821d1fc515be4288f588a3b0fcc9f244a9889e0892028c6d900a10e1622b863d23ad0dfe239882e860b4cd463b42eb85d60e1482d40378e2e00da0bac17520ea079480a417583da07848c440538a3a4a14269928e8077493c2609242806f1fb401d830500a60bac0ba838526760dfca4c938909b600cc911924f006e47221c2c4db251d0dfe26d913282eb1db4029905b2676420481f8ffb061e4e2481292c328be1f64819832502e90c16182907509a641a2182c4db09ae4a9a175c4c1098a41d201dc0530fde1f9c3f682eb0a3a1dbc3b684c1249e4afc241924f257a4b04255803b09520e1416d835f1c660dfc680403b9f6a3edc01d8305059e488c2a4c063061625649de8334870b12a416d835f1a060e1468c451d8a3a12fc953451d8956131c8e844a9a3e2481a175c6e90fda0bac044928f09a647443b6814f027e490c0328069224a0c9490c8309023a2c2a175c7e70fda0bac947929f21ae1af4269856f007247443b7876d24864a6c94e94950a0612a44cc42eb8dd20222096c065013500b601694d480a71fbc096904d246a04bc3f787ed24da1f9c93b812d209a0bac492887d0066530c041805700a649849c491b289fb0154041412d8fde48d43f787ed24da2b74932866d0259092e37293e2825b1f9c3f787ed24da532493b86bd29862b74932824b219613fc250891f128e04b42a4424b8fde2b7493294c30fce1fb4936804109fa49cc38b92770d1a479401f85bd124a21ac48d81090496483c3b492750a3a2564930805f23c216cc8cf424b849646cc33681d311891a36157870289fb1fbc56e926529861f9c93b86bd0fda49b4a6484fd0942247c4908997134e4464399868d0f360d44a7291e5055e3beaa72c7e70fde1fb493694c929861c6c88cc2cf05b600ec8f24adda9861fbc3f392770d7a1c5c3b7876d24e649d488c90cb027e2b7288cc50300721df4a4a4add80821acc56e92610a524462a61c7ef0fda49b437494c2a72b130493051d189824a128cfd1d12366467c01f9394a9bb12b482854d7a08a074c80b54c98ade49daa61c4c109b641340449260a95718e42c054a9898240daa52c4c12081409e2609026a947113c90d536ba6025392254d36b09515266a2c87d9136123162b788c4a4d349b440d92689da300647684e33889a38caa4bc49f1a8d0dfe225837f092141c68369075103641c2a49c6390b02183c33e51f1898247c2a43c4510f653d1619f8f44a90b1d14791548388a224eaa40c3cb091551de23c8844a8c31bac25a53e18d161e54a4b51db89ba4f8256bc3f715ad218e10988629e2f116c8ed43e987d23c5a5b6c46d16d93d9e1a68f66a85f10b4026872908360bf2493c063124d44e623591389a5b1164a174715833e34b2387c70f0e293d7e10a8f5ea89b30141198b96a8832dfc1198beca8771f642da524b9a66))) (q (ReplayFast.packedGroup 6 0x26244c7932f28920eb404184f7021a049408c8e73281a3a721bdc24b09a21b5c403803301f60dec711857303c20eda1bdc6b500660dd41bd89b901f600cc26886d7100e078470e83b787ae26244c3932f27620edc1d6892b0c5a155c2bc84e70caa259a1bac6cd102a20443dc856707ae4c7c1db4373902a204c37b83bb0fc9092e016829f09a2015c01994cf131e512444c808303ce04bc79d402d810a00b412585a51c6d092e1258085118a38ec0168373130e04249c88e2906ea390c03189591cae146418084ed0dde3974a2a8e3100da10049d88989265e1ad42619479124e392c0aa87f71c5a13a472c44ed902e204c3b34375810a23141258e3b06e6261c084802d079226349ac93911c521b641ba840107fa0fdc27684fd1c9638ec21784251022204c10e83231cae0c2c4ac8d9f1b322edc6d08d8d00be213c19f8f0b1eae08fc2eb44fd89da092c04288c51c7600b41b9898702124e4471480710db20dd41c48989265e1fdc3f88e591cba515471885ab291a00f471644ed8496021471d802d06e6261c08493911c5201c410e8e5712b2017c71884d926ca392a274c4c300790dd613d891d06020c2c72183751cad0ede35a84dd270d0dce46d802c849700b426e88c5005a092c4d6898f28920dca1bac8171026176a1b9c03309f90ab62748e710df9092e36c805500661ad41258f550e0a1ad44c4898f265e51249c3803d1132159c75f81c500960dcc0cc8155039e3b72125c6b5102a20441ba86cd0f72159c253931f0f0d016640b842f084a204c378821d06421d9a016c8c5055a3ca4042802d1dde0164727805509b601747d687f10fee3f147e18fbf073e1b8c3bf9029118225ac3e387c50b1a20dc4c08fbc80b30fdc20082ad010a393c02a8f4b102e2054126812f0066020c43a8873265e04244ac8fbd00b23e0c24c86f10d5a1abc9c38567114e13b4133801903323b3202cc97b00b23f0c3f88fac805b23141f583f708020ab479480851c9e3d2c019802d04960edc42384fd825e13f2423c499010a393c02a8817102a093443a8873265e04244ac8fbd0de21ab427686af04ce3b349c3815521ed0ede26d8fad0b56211c7428693002209d2125c085118a0ab41f58e4f005a126479480551e96205c40a824d059e098435686f1123500b672780331e523d2c7c1805d0dca00b41258ead0bb20464461944909f9092e372803300aa204c036812f09fa21d4439932f02124ec413e824b06021634a33948d1f863b341db803d1f5a1fdc7df402d9e5201547a5842f084a0c8c7de89590a52230c756944900da00b404194ad1d01246e7de812f05b9237e40b881509323c9a46dc6b51d0d23160428f84917b00340258ecd135650ca44cc4dd221d16a62d487e48ae71ad42b947bf873e16643df4865898a3982397ce5d098a3e4a17fce37098a3c72082c1051c9613147bf41058982136c721408585420aac207808505fe1cbc482836109760412397c2ff010a103c15582a10e5e041608284c31ec23c74771886521591cbe17f86130c321cbc2dc92d28f7f0c2c6c9472f85fe021420782ab05421cbc26a8ee71e863c847b290ad072a07448fb472f80d60aac022872f0f7e026a432c1090d6a4ce23dfc42500d61074246860b26fa4b3c3cd85e725a51e6e9a9910116051cbe21282ab083a182c04b813f091a08ac96985e50ccb0cdc5c985ad999e08c460042ff85fe212420782ff2712126404282ab05420abc40b8815049a200436686ad0da21bc426c8f251e8e3da47d98fb1072e0c2c35a945304f50bfe15082ab081e0bfc04243d589aa130c7bd42ff85fe0d8626184d91efd0bfe022827f09863d8479f8f1d021a13547cb8f7b090a04f417f8ea2810b103c15582a1055e10bc20e842508563db47948f4b0cca3e0c39783d507120e5c7e187bf0dde0c8c7de830b0b5a0214766879b0fd2123c7e28fbf070212141b08d8a8f7f205440985ad0fc91c6e7a58f29085e10941918fbd06161c6a2d6c5ad0f3713047d643d59e523e0c48e88bd00ce018c1248f6d008a109421583d5077e1f6426084bf1f5a3e7c0fb827f027a04fc7568e810376029c01c91f887ab3ca47c1891d11824dc47a5848307b20f540e281eb03ba0d447d68ecd010a05542f081988e5f0abc1508f290cca3e0c1558f6d1dde25e41ca88c126e23d2c7b6848303a20f62332c2af1e960a8479482ab0cca1cbc18583091f7a0874756472f9e523db47778395085610941de842f0e5e0874191871a8e5f3ca47b68eef072a10ac21283bd085e0c8438dcf4b1eda1074212872e8ccb1c6c15782a11e520aac7b693891f860e5c2158425077e3d2c217841d0cca0c8c397c48d0906364238dc2af1e960a84794830b1f7a19969c486648d631bd41c3468d9e42018c7bd46658556199424c82af102e205412686f129821ab22edc6f10ecd13b640b8815049a1ab4366803d1f7d0596a348f011f95041636b86d91e3901767c184c51c9d0146228882a8057152c2a8876b0eda03b4028810521c63fa445d90d102ca424402e80ed21be430485782db0d76438c01590c9090a0c660d388b32786047419d402ba182438c18c802b09d90c6618c90b50b7b01a4152809c86334304122c6e50bb206a645e9369034d0176848805d218215442fe90b50dca0c24244811d28c505963b681050aa2) (q (ReplayFast.packedGroup 6 0xc4a57928b098a021a018c031059e266c43593ac84db131491c42678932480c8f4871900661ae4262877d0e65098e36a92fa84970ea44814249872e0c2c13d41f389061c220b2c16f02d6304a092cd1f181605b45ce4119889e440a05dc0bb025e04747fa40bba222045c81d4085a3b64f4a041c23116fd01862f7858680bb15049bf405ba74231da028c63d00a101662ab89672a3900e67748198805b20dc58b400b8a4a242a002c40f0016001401c80590e1600b202cc4c5097e391a016c00b000a00b408280390d8e21943fc87f3049a205440b86ad083a1094408876f091e131471d8e3f1d7a12145504005801600b401c86c7020a1fb43978817102a2044409824d1c86135c7bd876d1f163e5c41b80050dda1ab43f9876f157a3e3c40d8f86800b002c0168039000a04143f6872f1c86135c7bd876d1f163e5c41b82ff1f1610bc21288130646345479f40398072002c016805c80af4ffc9d78b02809f4c649fd8b02807b20c43c18acf169608c45744039898600b400584dd1c85002e005806500d200b401e84c3005a002c032806900ce001401e8425085e0c8400e8817102a184c30c824d009e3bbc76e86c70d5a1ba437385bf098200e43fc8eea809f00f440b8815049a013c7948e950d8e1ab437385291e5d013e01e8425085e0c8440b88150c2610ac30c824d009e3ab474c86c70d5a1ba437383c70b7e3ad43df8eb2809f205c40a824d009e0c2418a8f4b1ea21b1c5d9404f884a10bc190800518cd00f6212842f064200147518f1d01763cfa01cc42508560f1c01c8ef50a523a3a01cc03d1d2a3a7401c8eb4807b00f478c8f331e5e16641cc830f1b2500f62948f711fae00e62cc8714801701140168005085e107404f809d00161a641388273097a00e40a782fd007a0d843b78fad09823e0a01ec09f084a00e496c814f083a10ac4ae820100b21fcc01e84c31ec23cfc73b89611d8500f67e28ecd1eda3a047a5848504362fda01cc41d0856015c1ea80590fe63e0c25f8f9e801718742178005008a02740058039003e027c016841d0856093402b895d040200f406688fd04d900f60028045013e00b430e842f013a002c01c805704022574a2383d5021a205c40a841d084a10ac12680b501fa123402791931b6a3aac74482cf0d5a00f425f8f1d1ec23cfc77183950906349201ecf9f1e863c8434686e705ba3e9201cc14f027a02d2005c005008a027c0e2809d005a205c217861d102a107430984250c1610ac30c824d0052053401e8061029e04f4027835114fa057c0fa81ab1d123a4c356829506c2002c7bf8fad1e8e12547548f250dce33fc01c80a704923c7a005c4c11e3a39dc7518ec30492016c2b8800a80c300b402bc0571efe12fc7cd405789a613047bd404f800a10bc20e826d04e61b2c17e403da88e25740af402d8932205c217861d102a10c430984250c16204c215824d005a1ad426e8057007a3ee435686d10de20184027807500e201ac2598e31078e0cac7148e371cba395c1cf83150492364c6cb82810eaa1ef4a624061805a13741268057007a136426a80611c6e205440b84990d5a1bc4309860b0c3a10c47dc8e5d1c960014212842b109238c41e3839f1cae38dc21784250646020c71d4061849a205440b84990d5a1bc4368803d000a10bc30e842b0c3201149b7809f04e20b3c030944712ba08040af8029019a02d409e92d31e423b9c7638f650b1a50ca030c10d1f363ec409e8ea91e8e3c9402d82dc80b32574100838080af00b426c84dd0d9a1b2c34986b5084a10ac1c38517009e01d403b806b1c6238dc7258e531cb238a436c80591cae1c6418a80611cba1fc41de805680c309243bf839f0d220a74140402d80c200b4727806b0a2e0014030802d1c9e01ac022809f26de126440b861d102a10c430984250c1610ac126803d1f721ab41398f291f861bc40428f9f09a63eb4a2382011dde0f047b683990e3502161248351013e0714217861d0856186409e813f1d5a3a0405a805b005229f40a6815f1d9a002ca2385711f59018612686c711bd00b626d8005085e10947d6802d0fe23f0c4248eef00c226c4794839f00b23ef47a5832301070c2c68540618fe21094215945f078d00b64248f6d000a10942158eef03aa00b479483bd072a015c7e186e3117a20440028d31173e26842f783511a5624a43ca8fbe80af205440986f50b5100b64d88a7b28b10016016945f081e001401682a3010a390c26e8f82807b205c40a849928010016016800505460a7c01e86cd100900f60428057005a0a8c002829f0106093471f8e3b102e205420e8425091e39842428a951c4a1ab2002c083005a0a8c04280571c9e1b5c35a9465049a0014042802d053e015c0418e3b1c7e205c40a841d084a204c01e86ad050e123424193d91cae36643ab8de0807b38ec71f841d084a12342418a94800b00b4151808500ae393c35a80830dae205440986930d961b3413382651ca639640b28989265e00f47168061096216340028e310c3e39743f2828309da1dca002d32f007a38b49f7837303e6055472e81990efe159c3cb84a1094e1cac002949e80c31b5c030935f1c62159c0f990bc810700b4151808500ae130c7274057895600b4151808500ae0174207405789a2015c016829f04960dec79d8f7306ea098c12e83d70066) (ReplayFast.packedGroup 6 0x19f214cc23b14710a568b78d6f24d5099e08881171fd509167fc8123212507ce3dc88048063196c2db4023881e007601180312776007400a8081a80a027a029c395273d00ee16c8340804728e4011849900a602040f9803b006200744968015061a027401184990fea1fbc2a885870b760caa0f9c4d9098212640f982448103008c018849901020ac412284c109b207ce244923a8103008c24c803b810207cc241803a848b130424c84d9252d07ce24c9394820b18fc33e40818046126424384c1091248b202ac4d92475014e01180310932014c26084d909a649ec02a82b10101015601184d909321304269927b00a60154040c48724b1015600a801d0062008c24c830d125a1fd43f785bb0b0e1a04195402383e6008c02a87171455008e515871700460a649598267225607cc515803125720a5490e8081027e041486d82df0489020614c802304ce44ac95c8295243a07cc5158031003a005404d81c5248e1b9495c8699002a17644609371048a0b3c040827505560d441ed9266848b1b942ec88bf27860c241228335240212141559266852b28ac01882a50542499c9239201090a020418c4267803a00c409e8a84804700c400a802304ce04fc285876f01d61dac16782f5052a00c409f801d27d90a560f98a2b0062130c92392b52572480489581a7061e0914459921d27860a9419a848524cd099e51581f30062005415d82990ede1dac2a790db248e4ad414a92472572499c24280a304cd0aee0f98031057604f43b7876b09864ad4294912a857728ac0f980310d4e1a6400a876f0ed60a6492390db256a4ae414a9267090a0aec3a882cf0a924874150920105a222cc9e1812906750aee0f986dd002a0074018809b14561d1c15d82d9240217f490e80630616518c0608ba9152d0aee5d48a74852b0aac2de9201052a487214cc4c303e50a5616c806302520b72133c12913e107ce24c8031145607cc90982a9250e135493c82a123d21b0401f9239054a496c00a802304ce0a641d389710f46433c16782948533005400e8031093228ac0f99213054a496c91c82a123d20aa494384d524f2099c04d81c50d821a8445988b526d24f0c9b8898909061c041ec86d307124a2c73c88ad0602447408e833884cf043409f90cf09060b641a083a683e712645158031003a00540f991e90532496c1589239250e135436c92790802026c09e813f223a433c13385d885330f240f9827723ce28aa14ac0eb0a164a22133d2e9074d07ce24c8a2b00620abc94384d524f248e4155925b003a0054133809b038a126494386d90d6a48e492d8699002a120c0f9827506a20e3a0f9c49924b648e494381f3223a1b64167849924b648e424192870d6a0074011870113164f0ca50833484cf04f40f9911c835348e4082c4c3248d020690082db2565015625f84c3254500c624c8105052a0aec6c0837b010206a43b6876f06ea099c1cb84c50d42126400e801500464a2402a82db12460a6452988e108ea0b0c1938eff05f600c422c813b01d1099e14a849905760dec34c86a103520dd4175876f0eda02046c08267020a007400a827304e227f41c88453098a484c945830b14da29a452b88530a3a29720d4c49905761c5c1bd40558932484c944928b00aa0b6c0d48958872f020415d8499098a47a21bac08105761264136408186ea126415d837b05d6099c38b8a6d14d221342e48a6f0102299a1bac49905760dec13383750e2e29942e78a6886f7136c9df42ff8cbe188215dc2bb10320a5434c801505fe0dec3b7876d0e2e0e44836903b20de09cc35c8719205600fc16d8731133621ac3d142ff85760dd424c82eb052a099c34c8015093a0cac1cb876f0e2e0bfc1c882730fea1f9c81394a50b6a181499894df08b6130482a903705b624c21cbc49906e713041b942ff84ce0aec1ba832b052a126424e876f0e2e0e442d194870c0a16d417f87ef294a48242e78a6486eb1ea41ba42bb84ce292c15d839707521264175884d14dd0ea61d4847301020eb42e485d52776284a1d6c29506f61dbc3b690710fce21121d4c49905d621344298aa301022a742e494dc872f29b415dc49905d61a8434c801d002a0eb42e485cf0baa1c5c1cb8805294a200c1d48ab3157228543d88db9151e2a441e58aa11f120aec9a5885b04e90eb638b837a86c3112ca6d4295852a0d821d4c7170d421a6400e801510a621341d482bb05720eb455d8a17156a3d243d8934b280609d21d6c699002a3e047be844b04e90ea655187d115390e5e20083fd142a214c505437b89324de21bac49d22a50cae5578ab70b8a2ac2040c65f0101099e13384c106550dce26c90528657099c24c84db1c8212641758267052a1544082903709120cac1b989f113fe4eec2e689de865712642a8801d023a04a47f893ed1fc5099e24c836105d60cac2a88499098a4efc2a59239025e12244fb89f1093e028c4fd87f504cd0cae24c9051020a0cac1bd8375003a40ec05d812927da3f9a1bdc55106c10dd61b984ad13fd0dce4df865b13f64c1c24f863b13ed0d8624c836120a212fc82e436189ae12642629278865712646c08e4885ff126424e943a852b136c24c8294853b13746e1429589a61304827428188961472040c499093a020213dc44b0925099e24e94aa810f22a4214403189320b3c27b82670d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x942b281990c7a20447c8854d120f05b40b78a208a9b006c351933f002600942a68ec1200a027c354917309aa06ec8bb9141056207448b246a98d520084483454d80361a8c99f8013004a127c25f84c31236153442f917f0376027c158914303a2459a48dc4ad1555241e33a94b081cf02e42f580250be23e440738a0d13e608bc51140e7817217c401285eb1f22039c009801b01360ee435185e5267e0664126890714122774500817106be1314091909c920f0934483816f06be01f44f089e7098a079c118916507fa27ba1afd0051ffe130c80587f90fe6400c1af9010920f27b41178a2090bf217c26284d722e5217e80284bf200d0ee605c85eb148502e631e80b908ba217c115947b0771217e05c9525004a3e421dcc013004251f449d80ea8173286405c8295a7ce278a05cc0b9045e280a073c0130042039c1608ed8833712b420740b98c7a198c51980b9239e51b400d86a3267e066c42f8a37143208d4a3d89e28337291c50c81c50026009412684151e1a290c0cd8171120e0fb41039165229e45a41dc8591095a0a52483c907080228a205cc3c91466093c00980251432246c05c84151e1a290c0cd8171123a28dc1e58a3508ea21a45238a31149e1aa4351801b14764cfc3b384ad0eae45e248ec63d08de473c48340b990be0f24351801b04a628dc1e58a35145202e411a848713c6025c99f82eb1475246e2909423146a0f2c51b49078d46004c00d80250d56070c3f282071dda066a434c1b310d1240e38b8f4e91fb197c79e43a5867e0e92471c7cf0f921c5479148df8e6e237c41686050c224cc420c872691bf105421093310c121c9a425c741270107863b0884a83ab030405f8c2c8393072480d91a903c2450a0e4c1c9200e07548b341c98396072482140c5864e031419048db8a6e2bf2074c017001a03a2462c34312d1230e1508d4287030d0c1ef83809183202431789068a63195429e84ad0a6122fe0aa92ce917b1f3c3b29476916b0cb49da48b38be2219a44cc65b0cf922461c5868a911335b4008827e90f30fe4103437f8cba0dfa013c027122121de32f88328b3718f43d4859a90eb18fc8e74873895a46da435c0970419219e31f946c90cb0bb4179843290b720ac302860d105e4c3c0fe48478fb206cc71040158156011c00a47318d3a0f841a1869f0d261cc241cc45b1e6e3c5c998873d0d5914863e98520906301c49ab48079e1a3c8c20b8415271a21143ae87148fcf1f4c9c147dd8aae193c2ce47c78c76153433f42498db6092238fc13b28191c1e38f80af09e9005600a87068f7f00545904189802a06223dec01514e11ed600a92dc8f63005454447a5802a3b923d1c0151f911e5e00a8e9a8f0f00544f54783802a2a923bec01514c11d5600a8a7e84d700541354741802a1f720fec01503f9149e00a8526818b00540624113802a044a0a2c0150289146e00a851a8e670054a3f4731802a24ba397c01510ed1cae00a88888e3700544714719802a545238ac0150f691c3e00a87408e0b00543d24701802a4d12066c01501991bf600a934081af005406b46f5802a4e72377c0150e1d1bb600a93e88dc700549ec419d802a0672356c0150d5900a600a80288dbb197c3e888328daf2b2c5e48b45045e30fa36ac5570da718bc9f046c785ae19921c5c02713750ace00a82b307151b0603482a912b91aee04d804304590ede1db8c8c8d730c7c3b346af8d6e1c02353c13f1ae51a860218067279d166e2ac85df0b01165e1e98c8c81b3005406780d88a17005406a92ea82cb4e9c80181c7202d04960b2812480ff4edc2854007802a01fc003451d802250e2285cdef1be6171c5e8440ba6fe33921e9cbef0472320a1dbcbef04662e0214cc18328e9091e1ef83d28047091c360803f10cd005600a83b71495002e32b880b0aae189433989731392255441e88390b36102c0054015804600544f285970a160a64505450b84762812186c45b0e8e4e62013c9c916d9007639493a4802b00542858a4a802b103c00e85eb0b2e009c00a830d0c7e26d406e851c8d33197441946918c16184c33f468da22a43b492b461f81b60bda2fec84d19ad176e1fe94ba86d7113c1b545d788da1d5c07a8e3c8b7b17ac0cc45a98c5e155c0b793e08b2f028c1fe8a2a8ae71fe405140238be2008a2b8cc231f2115be04b8f888ad713fc84b4567a4c6130c92c4549a48a130c91b44ed89da416a292c9c50b824c52276c4c320f50c361868a1a89a30d74903449988b212621edc47329c10ede26884ed076e506426843b78a160edc1ed8a3d0a3b290424f8a448a3324e44bb450b8a16134228bc4ad0a55142e11f8a0489fb214c61244ed84822792274c56b12150eee23c83ba89a328aca028a3889631e548c144a78fde1dea250c44b08e6531a1eec3dd06c11276273887883171ec42f7818a8937036c0a3449981b64c321dbc1850bde0eda24ac747274912363a293a487e3192c22e93a512760fc2218c45b0e8e1eca214c45b26ed0fc63a3859686eb0dd49ed904687b7126c32483d78a9e037428743d58e8e537a1ddc761064d0ede24e91fe875b117411643a98c9253ba1cbc7ab071f115c1c0437589ba4fca1a0c3f101450ce621e9470866b110c448868a8657194418cc53712dd0c3651c823114090b76329856e85b74e2c33942bb8c2a) (q (ReplayFast.packedGroup 6 0x1d743ac87151e561ab250ac34b1e211ffe2f48a7907221eac1fc87150faa1ffa42dc8111d220e4422b87ab0c0e181439f873710b607f420f879110661d7438a4a1392021cfc39b8a118faa1f2c3564a0f8e523c8a506c75911bd1f8e3f181e0812b02541f4808f0051282e36e86f10e31038e06980e3005128262e4840e940f1d640fe4a0583060d14a6c850b0362022c1024a038b9e103a28cc5190ce528062a0840e93ff1c642f487d51c5527f60d987d92a0927ee66b832d1e2527e63ae86dc93ef06ac0d7850a93eb1c044d2438f87c20e3a4f9c161075121c62a5887093e319d431f92ed076a084c409939710ba15ea4f7c77713db1e7439749eb8c7e15444f3c0dd2a461f1a4f2c07526a9278625a92c313c1278e2e2840e93c31d7434c49dfa6364f242b849dd8586105c1a482f9261a012401449b989ba131494b49ad8c8a1c042c4438f86860e3a4d5c2c30e5e2ca477049a784ba35024d0c47529fd1a1e31e87f70fe220ac20a8686933b01c4783499b82ee142a02ec05d081d06560238f5b0329266622e93b88b2b1d1c3bb45918b2a16448d3498ba702262a4cbc2c90169265601481930332034490d498f88b208aa27cc33f09f126368d391b10b2246aa4c5c8770379261e4c3898b16e605c45eb498b82d605bc626498798662ef40b68db692ab0d8c61382588e430a84390401380262552480c0131201201e00988069243004c49048e38026238a00ac0130029212e009884a9073004c41c473180261cc2285c0130a15036600980d88f17004c3c54189802606223dac0130f691ec600987b08f4b004c3d247a380261e8a3cbc0130f2d1e1e0098786881b004c206426b802609aa3a0c0130e8107f600981fc8a4f004c293473380261cca397c0130e5d1cae009872a8e37004c38d471980261c6238ac0130e291c3e009870e8e0b004c382470180261c02066c01301991bf600986fc8a37004c28d46ef80261bba0cec01303391ab600986ac8053004c0144979882e20a43c8490389ce21aa133c6471e61009623692e0802728a41338025002625e451b40138026240a4bdc63d21d525e6a188a4892ef115416b497187f2306a30ac4230c2a20b24b5d527255e13748344969a33608924b3c44719ae1cb496f451f8cb6179428f49638c524d6c34549619382271c475891729392566130888292ab19143808e66928f21445b4493193624fd2497c7790e3a1dea496c71712570ae402282b492530d24a73488983ee2222318c63102e215e2480c6430f523c8c39f873710561fec20b870b12021ab2493c7111de12176057850710b924962a586808973117425c41bf802200340df4721808a1c82490c215019a50ba48fc1ab040d246e0b0822081072fb40418c6c920f1d74a1448e38bde50a41f687d30eb21d743d287fe900f238c3d488068f2f0f843cb48dd897a34b23eec5c30fb921960028864853b135414e4869879a3d123c1c00515891c1e1f6886883c311e40f046a388421a8a284c5090e0d0d660028ed686ab10fc1ac4315888a0d52188c315062110360708782881310242064725842a1c923cbc4750f2d220632b9138880b1b0c7ce4353880a0d4a435c65515b51d5622388dc84d70f8413546ffaaa24402355c3ed1e911a8e21787548d3711cc194461f85862672010c02122760c2491545db88b2187a009c3f7002515361e5833f210913f6a4184510c960f5451744b18aca22021d6c76b06490bc61f682f086bf21342b642bb8c1a0aea187c65d2a050a5619f8f56849b18a427e40b98ca620fa040c64b075900961fe890280431d4c346830f0616442200dc6ff1a89004e34d8013004a1aac12680b90a9a0a5401087b9033202042ed8a0706be006c52d435f852a15340108081049a176c531401b82de297c2e9801b00fa135c4f38a6b0aa212c200dc6a30036093480485e5267e0d7a040c01300360202129c1dd1ff9094612881df03d207ac801425184a241140ee900884a3079c0ed9168849f093c12881cf03b64512128c24f2012071c80e40218a9a0094627860f0bd618e400980210326160a127c1df03d2074c7fe40218a9a52d4009801b01360a5412685db0041083e0f381cf2355008614a85eb2926094462786150c26094c227843308e226fc351854d296a004c00d809b081e0084081933f01461fd41bd808526f2093c260902d041e3fc214ac86b0172241c48d8a4d0c7e004c012854d052a17ac0cc92cf08b217945168a330c7e4b3c22c801b0d464cfc0098025136a008448f89f9013627cc075816f0a96217a48fc3a9148628fc523891d8e5a104a48dc90710d6153405c86a30d36004c00d80250d56064c48d891d123e4f9c2a885eb0bca1ee499f892502d608c45498921153124965118a2502de24863ca917b097e460a48fca9f0462289a48ec9ef0462278248dca8d04622882483c54d140521ae2a694148d530bac207454d9452099e2008902848b099c12243b9880221aa013c0272769039e3e083a481731a8c00d80250d5602e42f885eb0bca159499f83b901ce103c2a68a111412004c01281990c7a20447c88a0102e212b476086a9093e19fc507850d8c221d14286454d817217c42f585e50772039c207801b0d464cfc00986ab004a15940cc863d1022153403d8f91120e217c2628ec10d51153620780130d56) (ReplayFast.packedGroup 6 0xa452d80b494cf0b145334441888611046234acd98de3e82389c71708021c4a54dc9f9141a1ab23c1cdcb1b92127c6e3467b81ea325a134c2c308a619ec17c8a9b0ee603a4134878295971ebc3888804958b0b1c356438d88a60e3203ac5590b6a01d4a2e4abd88ce118c662452d8ca2139c29b852c957714ec57d47e38cbe1f8a55cc6290c56311a55bc5e10ab2197c3e888fd10ee4bfc2da4ab58b7216d40d888a695670bc438b86aa95631ee43fd4aaf842a3a32087c10f15ce2b340b58b34845b116452d86ed030208b24dcc459259d255655789b9287d1af695692ab22fe15dc35e877f12a92abe34f86a5287d2aae0db81b500512a9612e92d69073192c3ea8838908f211ca2f870682a3181c0a84aa38e4e1ab2550ca110b7d0db6002836c953f0a74a954a9d8f721c2c3fd49b9869e2c62276c9b909d92a6634987b8951f0b0c547421da8be087498b4a978086020254ac55f0f212a4e007819901012a46070825f05f52a3e22c8d0e951b034453e42478366091a53ec1b114f9296e0688a5a934f18944d34a8988b2181c2b0898f259e03840cc4a858c4a189c67049a78c4e38224a3c49519a122463ca8ce083c3198c0f087db8f364eec02b41e183c22244a01931883c322443ed940303c2269c4a3950b169d07864489403048211640f0849514db334c4268cd08fb7116444881e10fb608a457f92d515fa502c24a8a6d160a2bd434589c514ff2544524c40f0fbf15049cd47db88b222445208a7e83c30b0c32f84790ec207843ed87df149129fe12092d51992151422c82291996224424a8cd114da329c53f950b19a529fe3298a039406258a53ec1ad005129ee583884d160929ae5cb884d17292246535889114eb028c1fe93a894e306b40bb820694db06345364a6f8dda10ca535d3bb11234c64535889114de269e4298851160a269c5834a6f94d62be2448d319148e29b44484a0b8ca214dc4b149a7948e282a448d3190bd229ac22c8229092a224432f8e8b15f22bfc5798af5160a2bdc87d89a7269d22465838aff15e62bd44488b0494d74c645238a6d14d619bc96a82411992151422c9319045217a46538ccb192e116424a8cd1109a1e5466983930dba0ca4210810701ea449c897876b134e3b82535d319148e29ac536c183068a53640688029036221e62f4887894d7090498c8a6b19a6291c5368cd1141753d498d817701a200a40d887d114163882536c241194e29ac66992d51992116412093190452332c34589bb127e325c32f85450fa220cc3a9865101ea4f2a535d2d5048233244a18c968bf317e43694a2d88da28b24a3c835092a251a534c79502c20cfc1e5945694cf034405a8609131d0a561e68294928f299c429894694cf2d3c4268b4c8533116414c45198a321e62532c421280a3b82531c0ab27760dfc32580ab29060f544ef4a4f8a123e523a0c74104ad291600c800d033100e6021803882af007c0ab93208973544408d84b881572c040558a4f199902ae522837f160253d498d8161016e298c1f8848d274a545c05580ad0e521e4c666823b1916338c5c894fb292232bc675862d135e24dc49e88eb11a21534a8c8cbf193e0f9463a4a6386fe51f452249ab88b61d1c2188f170f3a26aa137c28704dd237e3b088df2a06181412b87cf0f92297c38a8f2a8f071e0c1924a619e2e07f252fc1fd28ed277ea9289de94bb00743cc4357919210dc23282bf06ae3ea252dc0e1005126161a480288e9b11746118f0d03311cf63a6873d0d5916c62d8876108f21c5c4c288450f921cca52bc47525e128ce38b840125de2014519880294a71bdc3f24a4f846a2ffa51dc54b14752936142808f1f11269e20087171006269c40292ef1e9a350251fc7330ee50dfe1bf8cf491b303a49f6437f86fe4eec1bf8a3f11b20c3c6668871149a2c0411a8b0114a6293c5ff4a5399c627a46454a4fa68e292e2078ce3093e33aa46ccccd11b208d458048d9999a28fc1bf8a4b160217c4340854b11b229364278cf691b3327c46c8ce2949728fc1bf88b317fd28fe51f8a4494931ccc767930c948b33cc5228ccc948f11648fe4a4584822c02521ccaf0f2a33aa520c3ff27c928fe9dd837e947b0ebc40143078c020c1a51dc7491cbd0dfe67a837f172128e638b87fc86ff0dfc11d8b00946f20549bd4a2582be00a246cc94319ed219e427894286ff2e441bf886690df1dec39485271449219e580822f17fd217622692ca903b05ac0b68dbe8eab18bc3ca8fa0876b0cbc15f875486ff219c5808ccd076a3f441bf80b702c2046440e92d519ee327c645885d01ea0afc73188d910de336403e853d026d207667b8ce3193e18cc3f0853909ce250c2978c8b12823cd4474893508de028c8ec8505197e0f24657881d1e110d564de88091f9e4ecc2fb8354946b0f4469049438a5e250c5b64a339e1e1bdc14187e493e321344298df690cf33cc580823d17212176645832f193d19762f8946c86ff3f441da863f0426204c32e939706fe227c433885d13e2532c3104a318e5a335c446c88d0f31277639989dc945b1d5c29b92ba945711bc1f191f49453192c1ea437786ee028a513c7cf0d31269e38b89a710052896781882694471cbc19343b38a160eca510c55f0d59286e12e94bc94331e943fe87111df21ab250bc7d31d16183c50a81c12852))) (q (ReplayFast.packedGroup 6 0x214457c481f8ebe3a923f1cb3b109a2ce20a6c14d00462f2c08c93188ba311d49ef44e995aa030c578440795be030460e414d8046542c0a68bcb177a29b4a92823f18410a4648788ee83230a44192414d847e101c3f18bbd196e2f2c31380232a1654c447e86730b8217440f581df199615640a6864503223344653945b0f261602203c7e3177a2f2c011897511d232dc2038cd1128e549461195171906332c6538793079a2eca203d50b19a654c44058975137a189c66b8c8308b2036c9868729104a207c2038443194e064466589730c4e139c27447e3847e1f8a062c4750426116416180db04d6176c0628225000a012c07f88b913291f8e6128bbd0c4e1f8c2ea8cc68fc7008c3f1953111fa19ca612c23f1849309e22e864b0e321d7c385828f064a1de409d822a984b25d44de8bcb177a008c1398c8319ae3344a928c219996129624f840e84e711d410984590586036c24c826b0bb62b7451b82250e66012c25282729837063c609c17f17af03f407f8028930b03f407f8984800f001400340c588ea084c22c82c301b6126451b8add0189125e23a83252a7a0a34380436d892e0db42ed4a6d94da21444298cfc97972ef419b4bc999a225bc6414bbd804611c499b8b7a97670cfc21f8fc6852f21341198c0481df051c0a4804101dd008e011869b052d2e965c6823317f52236396888c96a350841958bee852f0a5c5d28b5119352e9614b8ce896a32d4414b8023280a2e925a8c29716a221345d98ce696a32ecc5a8921f176f194c5b689d312a219cc5d8c53b081d2d462ea840e8b6b2994476429780460a5ca028c66852f008c5a8845125960f54a0280a316f6192c9d29545263616d45d8888b0ed61c7c337829700412ece0119405081e1754a208bb1814650141ea84512596192c9d29545263616d4445876b0e3e0a5c8834b9d8b9e258a5a8c023280a2d445bf4b7ba80a51025a8c023280a103c2a085d5162231ec313865305b52b465bd823715a12c8e39680c31119299649c8798942b225c17346eda66e10848ec848fa80a123a2dad1d90902114432587190ae2028caa294f50e161f5400c888b217a1de445385ba891f113c06d85db25ce12a21eac45108621d1c5ec8a6508621e741ea86050c0e3c5c5ec845127f2123c7bc86ed0fee0b1c2da8a150de21ab24d3c9a72a4a384225bc0c1096d2b6e67e8cd719212abe08d87749503107c73d4a1587aa38bc30386050f1e0542509c32f192107560ea8aed01862c8a4fdc46d17051cf629f8b508ddb116c39e44b98dda2b6a1d9c01107650de629b8a8086db0de41b64049809212e22d4c63f19510a661fa829888d7171c2d440e788d6039a220c437088126ae5ec89aa90831f3450a473188ea1cc2188c80b0621002e2e1800a881b0bd420640e78342039a092c1c5024915c6a9285708047008c420823f1719008e01188fd8a6e332245acbc9046630fa382c4570e0a20aa420c53700451e0629b8bca8e9b0a8417d46e19b9e335c6b244458c4e18945ee431b888620242e8816f0f2a2422156c16d1b5d05362f08a131e45008e011823f066e4c645c68b830ca205345ca8853055a2e5c5b689cd13a626f44a88cd717024c145c782e9a736103a156cab703732e3c24f8b8a829b08fc98c831b26364fac5cb80b7170221445b682bf065a2734464801d1da503e621c88b480eb10f44fd4023804637a419b93191712325c6648cd10ca201d4669846d0eae213441f89cd13a626f44a885fd0ce6320c2e89305199501d6011833726322e246688de901f2197c3e88393065210540a68ccb11fa178403a93fd0371053636e8753065210541c98cb70cbe1f4466484e70ca24c642e8829512de19cc6538c8312e61a2406d893f0c0e0894540852b02fa03cc25585bf1aee050207ccc970cde0e4c1948cb7082a10842308ab71996053465383cd067e110c3ca816f01ee0da415f88eb1906270406d80f8829b27e436e87590fa229e45a286ad0e221ff41fb8c6c81f349c441340f790121e541e6833f02de2422011c31b066e53d40b0931b016e1174325931927d654c440893a52a2e3a44786872905de1e4c7c88de3117205342308b89192e33246698c83194e332c27387990eae0afc21f85d1126624dc49e82ad139224fc4a688d110822a04295857905d21e0437080f701f2008a00dc44504220cfc00d431b9022197c36e83370c964c6ca7a954506362abc3a642db85b62db25a9d3d11b392d4629b8b46968b29e43d786ac953309d4025804901012a5e0208a96800f0b0c00349dd8ef61ddc3858efb13ba1d9a537ca990ff91a368ca8a6e804300843464a818ca24f2a17bc6ed05ed27761638a808d070aac34182f6800f0a344ee8007086527761a5828f13b90bfe40982fe966b1814a354b31915a0ae2494c559166224a404d42c5858a02d2598c0430b0524a6033806b27e106d60da8928964f1bac15c4b2184c20ada39ec7cb0e792c7e3c785b895d33bf417e473d8faa1fac39e47b390062ba4402473d8e7a1eca3c7d3110b6901be0378065057107b68aa903503da0794800461b8c361e3a022c2c31c7202740228d5e9173085445c4b1781d235ca588cc7b109a31e2585c779125e1d9a0f9d2ef03e52ba63668a1095cf181c0a893130b692b7617e86cb05ed2a262ac8a888f1f18643c7843295b7) (q (ReplayFast.packedGroup 6 0x1c5c94b49dfa8fa277a5ddc4ed081d2e965d28b8c97670afc1969534974b2e4c9f385eb037125fe396897f19ad2e7e6c18cd692ff25fc4e140878cae021a4cbc76104ae1f3c52845178caa139c29a85168447182411187b101fa265a4d0c3eb1341021e1088d450aae021a5c5c00f05992dc623a828307d61c6c7ba4b3da6ce2e7a588c2b7152747ec096495b92b612d2442c455110a05f4540c50b0455289e3ae8a26943318b44d749a7a546136c82f495b90621bc247ccb71179a05c45dd46f18de2517c19244ffa45e13fc85c487fa19613fc932484b84ee0e8a3a0c7d10d311c9652d884286374e9439f84950c96283422e8213102611dc18d87410e491ed638886ac829b1f4c1f3942908e61d743b087592596286420b814c8e0b068465d45cb8c523f3a2cfc23f19910c6e50687050d260c6a0e0c1c1052e016411f9253199110461d28c3502de314a1d2c16b02da36f218dc75d10950a5e02c831b03820a5c31489a686370a5c0e0831b0cd20e9218dc2970c5201646734297863601640e0829710a22134673864b0852008c6718c23162233221d2cc2300460164671823f00b233246558869266611bc65d4297847e0a5c18dc05919d10a5e0e08059052e47646644297804601646718cc91956113c43492cb19750a4659e80bd1acd09ce1c887ab08ae2f641f98ed5280a2a020e0cba500b308fc02c931900b20a5c331925300ad016614b8ae700b2494c3428c2080b30a5c573925304e6189c0118ccd0b9607040de8b530ce2329c65b83cd067e0a4402c8c9704ae103c96184ad234e1fc48db4291a4a612549d2951729ea4c6c64187290f26058405b843f09ce0da4148850480b319c49298cd108862024234833f079a172c32792530c4e139c02c8ccb260a320c15f831b0f760e9447a88f910fe256c2ff859e8637494c2738443067e0f343da875d15250166404864f02de0c6c3ca841100b12a4e9828c830e5a103c25a84ad23761dac8da47b5901211a44228833082a18141158689016e320c15f872d1cea141449988f30b160e841858ef28383494c66694bf24a6329c23b821310261ed49298cd10fa650a40e087590eba1a24641872d0826332c50c83eb18d91ed624a8a0d08ba4e9439f872590961d7439287b50e2a28dc8828a9305992d4e0d08cb696a30d0c23b87d328520f8412b87590eba28640a6c5f302992cee20c83ba94cb4cac683429795ce0a5c1398b3b14ca308c5364a65852e2b9c59d82730c4e008c5368ccd194e4e94a8b952526361ca43c98ccb016e3ebc532894e967709cc313802316764764588c44f259604642e59337280a028c23083c916221204a8b94f50f26058463d8c6918ca319c6358c73101610fc19f82bf12112ceea028c7482271c5c1f587790ef624bc39f871b0ffa1e740898f0e95cf2b9c19b4a3988ae1eac1c883e106861cfc39b8e7b0e3628e258dc71b0ff92b9e119940517d92ab66ce8b532a0d27763ca8fae92ab27c46fa4297852e1d1c22d93a517b20cdc79a94050dcf10847bc460d90ba10c43ce89ab17b210a4306860508b61d1c40885951cbe1dec6038f7913ba1b9c210801112a90a5e139829714da1bb411e8a7a852f0a5c530c23318050a5e139884d052e29b43768ae68e8328343a0873f266123f650684290862181478b8a610f3a20cc42cc75d0d5909ce11f82728b631d842d89429163509ce11e827310b20cdc98d80b7004633342e5864f274a1ca447e86270a312166011885904e633342e5864f11fa2f22139c02304e62ab42e592530c9a08cc5a88c02955b494c52e492183422bda40ec81d186e05bc62c48599676216457c8337028a31b242ccb3b066e2be4011930527d6329c6668ccb08d633423dec81308f22ab416184530776513c07e8921019a21643de4b3ba84209ce11f827295bf0b242e8427384e62b7c11e8af8967322e40cc438f8f560e3a56fc27315be2b9e11e8b0695bf09cc56f802314c608f457391d915e92b9e11e844f10d24b2c57b4adf84e64eba545cd7d12e529761198bfe932b02dc52e448f875a4e92139c023091e2a2c666953919a6265447e8cd30b96189c3398973139215b41398cb7184e2f224cac5cb132a325a545c48f066d2656313888b8a6e0b6a247c023132a113c8ec92cb266e028ca0281bd084250442478c750b962a2c4458adf19f9222e325888b239206846354adf998621a46594a8b98f6172c18c8c7f10d23202005c5370f82002a4cac2330046476405183e717fe30145f9886917e909ce08c8273283d16d630787908b673c8c48085ab8e7e1cdc38d414d90060f041df87170e162a2a011c023171a08fc0118bbd199103162d985ab0ff5008e011814d132a2e2406288512a162e5a062c9952632008ca85814d132a008c0628b89066e53d498d8161016e545c61193a5184e1e4c5c28729170e14962da854c818b2e5c3298b8908ce2e540628b8119ae26ec4e4883f0ea627144a889c3127224fc396853712de0cdc292841508320c9c079852d09822e2a292c799016e08ac3228b8f0fbe2e2a062c6531712189c29b8337018a036c22c84990d12089439487a30c0a2b9c2928fce932b05340118471132a1a6c9998a6a932b008c9638023029a2e54a018b810e5a335c4e1893902322dac0618798892f063c6098496928f157c78848ef960e) (ReplayFast.packedGroup 6 0x335a16ac8091222244c2c589bd05a9024604881fb14491026469840889a706ac7a044cd96da33ea1aac35512250cee1a0833a86b722c40c2835a87ab41240ed916c86b7117c219434189a613644d3433da0be4e14266904e8677482c82e42c1801e0d6a159c82d108a183c30287eb0b09021e8778529234d006e00d82c100362f6400d82b327d611f404381c5090243d40cb83d5037a3ae419d8f5319610cee1678819021a44f48a6885713b6239419d42b380360c341598de7101637ba159c01b061a021c24a8231067a3152043c01b0582006c22d89df010e0d045d486e70925021e667808719c901fe35682b32451006e03f8c1100fe09cc00d81c500fe308c332401b80fe277c1a08c23081601fc4ef83410036333a149c19d0dee0c92101c203012e3aaa03fc07f27760a4c439848d0b2d21ce03f93bb052635c40e2801b1afd0a4e1498cb08e9710fc15f888085270a4c03f948529224eec667874b00fd0a4e03f8293091a1d142a78e5f2776016a149c07f27760a4c6f78de72776202e24f8dde85270a4c03f93bb038a006c205807f032223b446e429380fe4eec667807f05261d2e9dd81c50036102a230c6470e8a168c3ce893b082a1d2c50681fd1caa1ab20dcc6f126a905ee07e953c82af0d240bd944a80ff01fca028c7681cf195c07387c10342299203fc07f0cc9032639b873f0e2a28444a3407f9962333c03f87190e161d7c3bc848d0372202c1e8931b027e04ec40f86f108060dd46a3407f99624e9439b95252a2e1174109880b102201fc23d94f50192055c2198b8b033101fea8b87930e321c2c9d287370d9254940fe89f90eba262c75c884508c217cca7a880302c229141e493570df609dc4658df300fe21cc6ef48cb99820cfc473854c901743d440548c78c8e1d142a7874b13de168a405c80b18ed228e1968d129017199417383eb0e2e260c38c47ab8f56079c0e890208f57412c0e791ae8d9b0fb45fa42ff8ab20bfa247c097040910ee1e78c1c872f52dc1e342e788ba192c65c8a98810f006c1868ced093e336a00dc9df00360b9c46f80870876084431a83971ad235846c487ff0f6e202c6c38d8520fa35ea1cbc43b0c6a08440c88c0f0186123c40586cd012e1c5c2008f891e2a0a1c65887ab07221ffc3fe87150f1a0e5c32c8161044222a46768a8719e51b3665883f90f560e444b8873f083e109c1a387150e5e3914191448f91be33ea21dc19118721edc19ecc5b093e3142043cc8d067a006c17389df010e0f2c66040878322016c46f94bd0e2e100478a8cfb010e17a43d992ef0d2a1cdc39540879016025c7c4828706a2100438b8a4d146650741ba8dff010e38020c8c64b08ba4b3c98d871913361d7c07f8190867b0d44173801b13be10ec1e59209067a30f221dc9df087630545268097297a1c5c2008f89050e123c40292ef0d9a1c54395448fa83a232a21dc33d0875067650682572a0618140ce443ba922525c6a8433d8c961174967931b133603fc3e18285091d0b9e00d89df18ee012604b87172a99006e650801b0092358422b8f0d1b0a127c6bd42e3810a1214276404993be0b8c00d8049087618d41088c251146202c232832d057e030c65883f907221ca417388c7119e0cf4968891b072d01264a6832d0092314460a80970e2e3e240fc808480934c6ca7c8049297a348a451cdc508ae3c3470b849f1c09006e00d8c8c86af2044109864b08ba4b3c98d93a52a2e0bbc18ac0c92811006e21b835105c611944ef8c25065a0afc4b282110c6a030c507880b06ae0c5446a88a31a5e0cfc00d88c70e523c8c6a848a38802228a440c7571101283e0618211057e0cb421b846513be376419f83cb14b2006c4638a0f1c2d29666aa84011e71259660088ed886e0d44325845d259e4c6ca8b8161016e01243c994bd003a153469748a5803a1532407c2ef14b1007615f832d11da233400e82e685c7277c612880f05c628e465842e3991a0d4431a8465065a0afc06182e310160c541ab88d507da31dc451c097297a1c5c85c8f89023609dc4b2877286af0cb421d821111460d5c11042e3865a0afc061843b0b56385c6a288a5119a0b8c12a94bd1aa9203e4ef8c8d101e3004a7c8cb0901f203c600494d985253e46b042938c961174967931b13ee266c9d287370e7e1c641f682928b570fb479185ab1dd9232e1ba8c50901f0d44325845d259e4c6c024899b101e0bc4325845d259e4c6c4cd808b016e0584a4893a52a2e1ca43c99519119625346a8862d1aa6155c2bc85c118250a4e38d8292984b32846468a17184a309c42d8cb0984f0afc19684391802030c4038ced1a8a229446682e304aa52f463b4c258c965244a7c845d274a4b3ca8b931b0e5205843c980b72a32232c4758cb10a9a12946eb48dda9f25514a8b9511297a344a0c3c2c311ba116452380db044a061c0bb8bd6983b119c87e4c1387da27dc1054bf5836617a41054bcb8bde54240c289f7040d2f262448bc8977b2ef492a4bc9890e48ca5dec48324e51d960458028830f025c0a0417982f2061c01447639d161f4ca1483ed0c1e18143b2876310821ab43d392cd0b452e9629a840e93bf06e4175d40516fd06e65c48b93174a2e342bf89df0c7e473c055840f095a2e540dc85eb28da2e5c42782eb1706250c56042eb92b64a3c17584d90142)))) (q (q (ReplayFast.packedGroup 6 0x1e5c1da40c78cc6112c2cb81c30f0e0fe40c580c704860d141a18247071e38d417883b50b86017405a854f02f2247c06c43458896070c0c582430f0e198c2cb840f0b9e24c417883450ffe0ed402e854f01b10e063708cd284872ff411c8cca818f0fe422587870cc6165c0e185c10bd20bc44988343071e0fd471a83b500ba02d40bc854f09e20e0c06c83810022031c121877a9263103c3c3893113a625444764931a83e08e4a1247878ca654c4370c23918090ed6668823918050bc61788ccc8387112c1a8825b15be53e434291e317d2070c3708035004a193c1da897511b624c433943b5919226f4996824119a20ed464146e1a3c6536476593c925e618140c1845507f211e422b8e51008203ac04e82c91746287c3c394fc83872b7c8f1868529f2112c1a881c3006a00945f486e11263170c6448cef133e2bfa370c44b15be478c5f483510386009401a896d0ca6536405b81830d0a53e422a83f90dc2465c12a840f0a8e19cc4ba88c9093e24c25f4ccc904822bf2498cc8911ce332a370c58d12da194c37041c395be478ca6c8ecb27924bcc3028607030611541fc84571ca20104a2180eb05922fa42e08207038629e44984be995be115c225896d0ca6478ca7c8be901561b8620785470ce629943708c0f84822bc25f4cadf29b2478c76593c907f2060c22b8e51008203ac164944325e61814303845514f217a443c893186fa3b14498841f06412b7e2259352953308dc1208c428a8f151c2a08afc91b7236c120873c92db334c1208b0692d7070454c41f9812e15bc38b81f9177523069d086630b2e4d4c04b8717081e01742a7896a8f2f4d4c23c876114e61e5c02ed37f00ba25ba2fec88d0bf9036605a88c101fe0364964802885030a0451c444b88960d441f993bb27ca28e2280c50111cd0fd61fa834305060fa471a9199005203f44b64a6592e625d44e489bd1446335c65d8ce30ada33a2511ccc319fa15b467a48c3812e022c3df8eaa86fb2e8c40f86a30e5e288c192841f11860df222bc18308aa084c1a1847514ca0e02101c3df04050a4e3b0829328ed0e3e1fc845710222b7c1c74be58ec21dda5f1c4790ec252fc5948996848f1f641234be1896e4db46434bc382021dca56fc3431c6a2b7c0bc4bc180da3aba56fc21715bd070ea6c91e327923b2c0e14291817e0a421b6c4750586084c1b64b8b97c6214c5e74b51972a214c5c44b4597ca21445e74b31972e21445c44a99819e2e5c6c18b86950f2e3c2e18b908f2f153c25740cf971a2e5466b8b80816b0b2407e84f3019e02d2398cd43064913c639887af0f421e5c351870f0e5e13c21bdc62b0c4e2dd21b9d3d506f60dca05cc4670171132e265928694ef41cc80e859920a1299674b879694c31fcc1c14a5d94a6200a362c6c514ed02660348098947300948ec8a388f631ec41124a3994720cdc342864f171e170c331931910ca2e3429b86632632219452e8b89172a2e34429833712de2e040a28b7e94bb308c19b4a39a3b228e252cc537171928e611f86632632219402c8cc894671a5c34987e4941f29745c8484d97c621345f2496798ba213462f48c18292051c04580d8804b476401245698e2e2012257c7770ef21c2c38743d394c22e52012c8d5004a0f4c0558ccd095e15a411c8bff184612f4a6c8cf5191602dc429897e8ad301645c844af804a338c1e9c02511aa008c2f487ff144a29b42578a3300461ffc2b483d303c2286c9d043d380461ffc2b4866326a608e41e98c03057e0cb44b38255297a016a2b4c9db03c20904a6c8b0515e202dc4bf44af804617a451287ff14da28cc01185e9144a54c43ff8cd119a6283c4ed818b17ee332c10886270a6e139c5b682db139a26f44608569095d28ce66480230cc6090420589db15f9283e0f0932515f127de38b8b310ef100960128c1113ee3334506c85319e927de6088a6d0cc60c0c432898a804b00945078ccc85e308e45ff402591aa3044331898b13ee21941fc85e905e2289406f83d3057e28342a786630ca228cc11c832d180a1d5c01280f325f2016a519ccd119a6111c5b689cd137a208c3c9805b0e2e15bc47282e11001289653c87d113f21b743ac8b450d5a1c443fd4a0f847227dc5ff4a0d8c5218ac6014a05828e4eac0a549f792ee262e98c91e326a525c60e08bce91ab324c01ac9712776262c64b82410472214c5798bf1006a12f48f189db193a31f464d88d5193d080e1a18455030653644fb820286070fe44fc83030dba1d645a242f187f217a43ec81b305e2025c38b8e1f297927be2f4950e860717a418149db8bd228124c5cc97194608e4a7c8bf092e3324c8ec89711705260e5ec8a3892e308fc64b496587262d42432c9770cc90d3e1a78864929b12b493c492b856a24ac906493b847a2f0c4268bc08dc325cc4ba89c9137a15b43708dc89237170c2e48dda8b1f139caa0858f0a551e66a8c88970f3123b629d867291cf10e41968e6891cb153c97c48dd8b86222a132c3f704ca39e246ac5c30655232e327888a8f9b1f3477c40df8a9e037c3a485108c6f2f1c5f487c117c1161631b8809087e030c2c28cd7137627142c592d125f922062a780dd028d21ce387851085ab0cfc21f891305aa23a41b348578fa650a43fe87590eba1e92405c7610ef11b9e2a780dd2a25161639680c31d4e) (q (ReplayFast.packedGroup 6 0x103c24f880d19590e8e27694f52636266c0458049019652440bc954514fa17a41058401081e0b7624f8c7282f305e405c84ed006a01245f4880d19ce32ac90f8ce118e217a4200809717ea08345348cba82f302e45f480b909da0124a7a931b1336022c0d885e904161004638404989da01240bc9525030a02e401a82dd0156338c67a847f0452269420a8419016e03544bf83a3193d0b7616e84ed02f254940c28241134a02dc2808435160a25fc579443589da05e40c289a5016e00d402482dd2a4a02e4518921f086a28242a3450189da05e40c289a5016e090416e95250a022c14446932c8a03012423c80b9006a13b40bc818508fe08a44d2841901aa0e8a16ec0b9006a32ac276804902f206145f48229134a11fc20a8419016e035465d83cb05ba0e8c64d850101f10e8e1dd89970e3e1b820bcc651006a02e40bc84ed00922a1465783a319ea160c4e2895119c6292467543a399c6192c22e94f5263620ac0b093a5016e1e4c29b84e70e52141449b893d11d623442a69519197e1d8c64f4179848202e454284ed006a193c0bc83a315ea2bfc2e18519160a236c4b14519a636236c9d280b70e5214621d1c04902f202e454283a3141200d450085478c9e25bc3398cb312e625f449f88f3122e151c66194290ea6145c2074547867e0f2c07c8ca318f21d84a3b856f0f76212a29dc46329010e8e0bc864f01722a14276931b274a02dc394840f0a76172428c41798c9e090405c8a8509da00d46558afd19c2155c2e1817919ce2ec44b142dd84aa52f46384179a9ea4c6c0b093a52a2e02dc39487930af2253c46695190322326a024c241009202ac0bc84ed030a02e4331896d292208a44d28be9160a4cb420b8415016e26ec4bf89c915e60d7c16e8af70f760fb41df8283060905e602480b90156504401a8af515fe170c0bc8b0512c6151c2074179809202e427682130cc62044325845d29ea4c6c5178177015e1c6434f85651f29012627680b9006a01240c289a5016e52442f7847f02f228c46558ce319d232ec19f83cb1e16067c2478c7082f333f467a8cb31446330c4e7833f07961f0447b83a302f231e223fc3ed179510d629b8ce6809310d405c80352822012423f840e809325d44de80490b07335c1268891195501265328389150a50446738cfd19ea33bc2e1888b0092328a23fca850a764e6c9e38672886b13b41aec66306a753d40bb931b0c96204410993a50e321984284869f1075050e73e85788173050c05c82e9981e320a069c53b173902e605c865109da3f540a18649006a329c57c853f05d2334423f835301a6280c6658185080217bc106808f005215742c14353aa12280c66542e9891a13b205cc143048200d457a843909da3f542468b0508fe02e499e8af3020e100438b82e9016e034c1a98aff030a17bc2078207041a29f496980ab0b9230221a9c24108ca0afc40484390d1643ec19a89bb1386271c57b89c9119a2db4473835312da0d7448685ff0fce170436942e99faa19249ae822b086a05dc20b841508320f2c8ce8af728de00a205cc62904821944174876515fe08a4251840f157602e44e689d3137a254441186730f2617242f180aa8ecb0ba4324868b1376272405c84a3259e05dc52680e28947105479640b98ea61d8405c896c85d30904328950915fe1a2c4e2895115760ba223fc143266910d6a84935d15fe05843ca89610d15050e27681430dce31b20a1c4ed05ae106421a83a902ee05847ea94f701ba128c3b2854f0dce050c0798bd718ca31e4639915b0fbe1e543458961137611fc1e58c6711a61e5c63547df806a31a23cbce65282d1d9616b8419075205dc7ea80dd0a9e1b9c0a180f317ae31943288c7b1766319a0a1d19d0eca050a276d353081e4e8404b856f0e2e517c27641ab812e349a0abc1ab02ad0126661804918f10cae20785c906551e1e2a7876104ae1f24257458f8b1e544a370c56f2a260c7c2c746d5a9721dd2361c7610bde540c307860514be1c44aa487728c5714ec4a646258ec2202c5f286c314bd0a4e1dd84190525165e328948a8b1f52f438b8aae89e313c465344d387da4b6c23a84d3005113c611c8bf287eb427c1b190d8871f17bc0c291fe83ab07545af43458b920b6a140c4e72611091e327858e83f31e9440241c38472317a06cc43701b105e613b856e81b30f2c60e40c78b861b5202ec5c312c500d601a862b0c4a189c02e80c701b21a144bb8b8f047a2bfa06cc05d0cc619941a88280818f07045ba868517b9017601a862325e61894315818b17f900d62258035263200d4225866300ba07040118b81171a19943428a870656308c5ca405d806a198c2258864806f17542e48bce806b070c01a845525e65364101860501aa032c063805d07f2540c4ed840f03f23b1420f87bf105e022c01b92c309d9031e0c184550b820fe446193cc80bb017401a81c30406478ca7c89db081e504453288ec80bb070c01a820323c61a146488c811912321c32989db081e322c54587de806b112c1a880c7004a03643278035182223041da4035806a112c1a880c7004a036432786630b2e017442d83b4806b112c1a880c7004a036401a8bb7070103662e1818b0485031e06c80c70896103c0bc85c92a160bc20bcc40f2a160bc44ad84ad251d03662e080c70cc6112c2cb865111be) (ReplayFast.packedGroup 6 0xdec22e82570ec20a4c0ce86e90ef204ec98d437b86f6033c08c83d710a61e1c02c8b9487af033ca8186050c220f5c307837b10a60e3c21cccef19ce127c66e437b86f6033c08c878708632d4402cc0590b3d0dee06795030c1e04643c3836d871e0cae2078cc9093e332a067c0cf023229b2067c0cf0232064459840cf823229b4a7b8296818f031c030800b047e08cc0678c8512ee329a067c24d0cc619942258bf280c3033c005836d24a6031c195846b047e0184665436d818e093457340cf8656031c235800b0a9e08fc1b68c850752033c665436d818e0934331944d0cca21a4277912c868b08fc668432b818e002c11f832b190a1234668432b846608fc005824d0656520c1e9432b8a9e311c3a28e5f1819091ea7b800a818f0934063824708962e12123c00b049a198c4328b84818f031c0059405190a0934a2040618752192406e854f06320182063c00b048e0ea40b094f70a9e09345ca80c7171e033e067831981ba153c44080650295033e32480dd00c31c04279850e806f494c507400b849a008c0e0803700c22e3c543800b049a07041a28023171e2a1c1954061849a07045b58023006e2a1c5c78b91171a033c030831928424b1c01a8b81172a53445c2406196d62e3c1d18345032e05c40308b950c9a4ccc5cb846f0146462489687f10f824642067c24d038200dc01186630cca2e3c54380cf001709340e0802317222e341bd8b85006a0db43de8b8700162e5a1bdc24d03820cae5c68a0b09ee2e544ba931b126a2652067c24d038210e45c6802317222e3c54380cf172e2e0c1a283a3049a2e2450584f7172a25f49f5831b122e2e04a0980f8819f09344658b82806f0704126803706564b1c5c68b9506f650849298b81019e2c8c5b5437b806e0cac08c8319849a07045cb92c7172a2e345b5940306322e0201bc1c1049a00dc19592530c9a50845b58b8d1702033c5918b948657091c12681c100464c14a928b8d17022e441958b94848f093419b4037806e091c12681c100460dec2278b9109024b2c4b5437b806e091c12681c1068a2dac5c68b8117062e5c4fd8211057e16142408b948633030c2fe4037848e09340e080370cce19b41bd9525171a2e0418c8b94806f091c01b824d03822e0c5cb8b6d139a54944de80ce848f091c0e0824d14b10dee1bd82390f010dee29b8b74848f4c1412681c108620dec0118651141e2e345c18247172d10c612681c116d5091e3ab82db048e2db21a2c3a3170900de126837b004607041a2823917aa22d4a9c8bb5006e0b6a1a2c24d06f6008c0e08b7d16ee2dbc5b9865306890de622d8bd90e8e16542188f171cbe1dec2d38ee10e162b12123c9cd13a221b41234375880231b21b2c7d10bd22ad436e424d881e09340248375268e4fac25e86ed19a2329c0698cca849b01241ba845905ae4d1c25e840f049a32ac24f8cac849b01241ba93eb01b61164112934705ae035c0a5853302c2151c126804906ea035c06d814b0a66050407986890c464d1c22c822502c2061c9f584bd05ae15043028e8b0a8e10f46708cbd067e0f2ca2d8379128223a41b28255297a31ca1bcc52d06f212b43a986dd1485151e673849f19dd15062a08cab196a28b446a45418a8e19442a08b9d19c228b467845479946339c5168cfc86eb0dd404b856f0e2e151a1bad3bb27410b8e17183748a8f517c5dd424d8b9e09322a0cc9d19461a2c3ca80c71382327c47586cd0a9a325229dc5c90c55034e32880d2852304341484501804625c227cc62f09f113de313859689db10dc29d447f8a4225921a0c5c10681118e34b8b70888b18bc4ee4203897a080a21cc44513bd0dee0e0837a886b1f2c4a3440791aa363a1d1c351147100961a88024852f071414b405989ee01620e0c1c5038103de22180f6849b17e44b141b5880e30ea0bccaf5046e2fca024d3bb009102e61e480a280c305c406340498092320c024806102f202e466889e915f105e62768179101a01240da85e9081e34dc04b8401035652f438b83b91ab24d441b9417989da01840248179036a0934207854112de17042e48ded030a0ee4925424d8c9e33320dac4a500c105e60248cd1017313b4a48806100923082030c04901723322024c049181e012403080b9190e13b4207880d093e3222030c04902f2323c276803518fe06d448989bd0d1609346448793030a01820dac0491916193c0248179191e13b401a8c7f086e02e46438627081e15042e48b9d0ce632244b989750bde11fc4e489bd19020e3c12685cb07960d7c29d860f0f262b6ca81915b080249a20bcc4ed009202e46439491094a3222024c501009205e40da83a30bd213b401a866304824cb44dd89c711e6245c21c83050802081c0c28434887317a421c819f03662bdc231833f079614ec48c83a1183e1eec13b84010e2e3c3c4004519879631aa280c179036a13b41209491086b129457f43a3806a0b761208af4836b00d4276804902f210d42f4840f036a022c0d8880d0416100416e41b582f201242f483a309da140405b80d50196266c2858a7d040a539c0da80970272107c2138d5d18f225fc6334501809217a41d184ed02f254242808cef19ae26ec47985190a8e01d464e86fd18e5151e1e4820b012e31ca28cc19f036632f4231833f07960e8413b856f18e5140624f8178886b))) (q (ReplayFast.packedGroup 6 0xfb438d880284af44a48788599223508ce07a8c9c815302a423982570466113c1ed93f91fc9095e00e80a908e608cc22793f915dd08ce0ad80a9846602a400e88df11fa201c230803715f2378c9a982e917d24c749d2843f057e03043948a15135d08ce12080a9003a237c47e8a17006e0ba457b93532a2e1e4c22d41b5852206d20e1c0f5057e0cbc18385fa815302a400e93188153198c00e83510152033c200871704220dfc0c881c3196e238c1218af90322103c00e81070cf608cc256931d2219070e0c8801d15f2007401b8469067e0644668880906a2103c083866f06fe1c5c200867b095a070c2f78ccb0f2a08cc1748243222e3a7c8908fa90fd2255c89183990fb9090e25a92c30d3e29ba119cccb081e4d4c96a849f1991070e40192c30385033e23c82570ec222f459487c90e1e154c06742118fa2396a0e1c10715f2331c33d84ad2239067636e875913f2197c3888a2106c9064600e885304822c12064d4270bba089a054c663003a0c1202cd21d09ba40c201bcaf30482325a00ec01d006e4eec0118c8502b500de01b801d01524eec02c848104e620443318a0f04264e94325931b06ba53d202cc01d277600dc054884d052e32141198966806f016400e869b015200da02cd3bb003b067406488c70386214400e8059004606442f482110472305a0e1c19d015203244638501033a03240e185e918da08462b78401297a1c5c14392ef0f661c5434a872a8387070c05482f08387067405480c9118e0644280419d833a198c332801d00b20674011848d14d9067600e8059156603241ab85e9274215bc2008717147a06aa064c01d14d9016605480c90a9e007402c87451cbe12340ce8851038506760548d38819300740548297168a0164331835305e101664f8895510a2386200ec0a9003a542c46f8787019201645c540c9803a02a4a8588df0f0e540c3078a0d015237746f282f1071e127c6f6401d815200740ce8461019225c411f8b90833b0074331819d004606b619484150d8d067600e80a9171608fc666401d803a02a4012819d019232ba0cec01d015200941bb401d815200740ce82f1019327e4194841f082a10d406491d51535067600e8293003a02a41788393033a02a400e82f10cde198c2058ab70ca2197c55c8cd104862fdc273817104220ee42aa8364803b007405481ad0dce0b5c20a83d7065234e20d6c2810152214c67a85e9035a06ac63c42818ce202a414086890c0e18141b28ccc850333342f481ad035634e42f4865f0fa227e436e83290eb210540d681510b7208ac2af80b70d5a1c443fd87931a7a340c1408d34835b0ca420a865f035a06c4285822b0c0e0d921dac60f12f10dd620b942c86271c3c18940cfa97e202c31282cb0e2e265a054c0a9019e056a189c7770ef608863ac87b482b750149dd9440815308841ba8c110f6e033c0548313076a21440ad43b5847230443db83819be237ac24f8de086270dd411087b7019e3044189885106f33104621849f187d0c4e06780a91809088611088510152033c1c0422184420c4a156c8f906b60ab2110c2210bde0dd432184290b1a02a42d589010f5216042ad8a530ade3c3460380cf06f2084420c8415064613c469f8d031a1a1d2c692437986f23c8c3b78f1508023032110c3750442191c3a285a30a9e033c72f8c0d123634dc2ab879309e218c44a988a9143a02dc288437986f230342b7811325f222b42c7437993560de21bac0a914d90d6e0b5816f188502a60548313819e0cda170c41914a102a617080a908c2033c40386630472102c121849f17f10b86054880708c20886067815b8cc6308420540a982b6033c054819d833a4e82054c7870a9e4e842b788e5051202a4a89419d8a9e025c472840113ed056e40980cf033a11e412b87610b6252fc3e48615076a17bc0c586c308be0b2c74b899706b6056c247419d819e0a4c1da80cf03160ddc2208c57199233444718809019e17bc0ce8161192e32dc234833f17ee08443318cc70626228411080b706ea016c04b856f0e2e0504170880289e74b4c9ab8071028106762f7819c862712b449f858b0a2e0c4c29643b5819e0a4c1954377994e214c659429390a60ed2067c293274a192c40882130b1a198c067925306ee4c9c976835309020d767c88159149d0d4ea488352819f0a4c24680cf052e2cc41499491019e16341ae44318eba1de2067c293091a10c402c80cf07460c6c32584292a2e1e4c5c28b8917022e0c5c3845b886e4c6ca7a80b702c22292218c293019e00769d2864b0852123439495170f264c6c05b94f905ce285ca5e8c6d003a2354655879918fd0076a7a8161263602dc218801d18cd10c664385251901007621b94f502c24c6c05b801d0a9a31aa1dcc8090f2a2d52149c2930772321453643b985260a5c53593bb14da0a4e21888530526033c1dc854f01ba13cc1d1858d0cc617cc22d853b19b914de2a780dd10c6051c18c810a88630a4c2a780dd086213ce16b8417082a10641bd87390f4a4e34439445b896a4b0c34f8693153910c62c68663077217cc9298293019e0e8c2a782d707521054522837b267e14ec66343b98526494c37383d718d90dee3e78e548527494c218829306f617bc0c283b907af214c63c437b8526214c21c4293a4a60cac2f78185033b0ee463640cf819e) (q (ReplayFast.packedGroup 6 0x2c00e848d00474eec005801d274a1ca424a9491263602dc01188b3169e37c46f58d750a72139c316843f0a0a225c55640238016379c5a58d9b1bde35c429c84e70c5a10fc19782bf116d00766fc88b31bf9002e0128239047e00d45b5801d006e002c01a8025047e25dc5c28023004a08fc01b8035003a002c05a83a905ae01245c78701286e2dfa024c01d01a60122011c037003a002c96a80230ca600d4012823f17022e0c5d980f31101012601b8191006a009411f8b94804700d4012823f00462e5a01bc035004a08fc1208ac0806b009423e801d0cc609343cd8037004a090400e824d00920784580864f08fa096c011934725aa2bfc5f48b07006a2c140ac8af504d62bdc1af8a7f13a50566012847d003a0124120824d03c22c0496a9347006a2c1457f85c3035900de0128241003a093402481e11602193c23e80230cc61e6c01b8b07268e4b545ad8aff11ba2fa2063c3f904ba0a6438b93c50f7d01763ec8b32804b031c02e802504322dea063c05d004a086419b405da776009400e824d04324d4a012c05d004a2dec012805d066d00960638119018e0174012801d2632002c06e8977016a329c18c89f51996034e069840e818f0174063815b14e9031e5d8805d192e05640119531004a103c06385d51711031e00e862905b501769dd801d049a0094331805d0dfe2b8202ec01d049a206402481e106fe193c3148023268e4b540638ccb1992170c0bc854500b905e600e824d15f1031e00e824d00924b5406381591992250c01b41598046334a063c01d00924b549a3824d103207841bf864f0c52008c5a78b49168e2374592405d80ba19cc06389731392507a012c179021a08f4012815915a24eec623415982f2009462293bb02f20074024802502b226ac6174159803a01240e0817902b2194c29f85d70bea0b6a0e0c179021a078405580250b860c3454c4025847a00945ca802527763342012c10d006a0a4c086802482f300740bc81c115d609341e941c182f2007411994830382002c9dd8abe846705e400e866315c20934332417982f208cc0ad8b04846705e400e8b4d049a08da0bcc01d032208cc0c88025803a009498c415980460564602823d021a008c0bc8dfd27762faa0bcc01d02f208ce5148049052105e6011801d004a2f520acc02302f2056400e8179049a008c0c8944c82f3008c5b48aed169e4eec56982f1052d05666fe815b18c5031e161845904260dac653818307be465c00285d081530344003c2c308ea28dc39782c308ea28dc98b828f000e1ccc17c4035803a009624a80488047007433180a9046600d401187bd02f21e6ca6c931880470074119803508a6008c054866311aa00941d180c70f364b540c1815929f2536470380b717d2236c123824106ae3342123ce070c9e00743318aff160a170c2ab880909ee139c4b9890b0aa63e9a119c01d046609340118247047e2e12123c0230152329a119c02301520b74653405d8c9e007402e4023804602a400e86630cca09343cd414384662bfa030cad501ea2fc2011c023003a002c16b8415028608fc126806106522e42011c0a9003a008c98c934700910566114931880470d4400e82470cbe1f440f080230092192436e8329082a0dbc9678a45217a06640ac88a70b7d091e0a180a9003a02ac98c824100922bfc47e92d50b862c140d6ca0b17d1050e123801d0286002c12680a90cc606b2123c143003a02a40308ccc846f0d145e94143815200740a181e100924c620a1c0a90156193c00e931900924b549a38de30e7a332c2e1855712c619cc668814312e9064600e82468047007401181e1009105e616184790ec23b3a0adc01d190a002a054d25301521a6c00e815b018e283a0add3af01530074a108048803b056c0548191003a05e44288c23046e30120bcc0a902b606440bc8c232a5902a600e8179015232d44288ca6832300741a9415b82f229b400ec15b003a02a40c8824110b62bd20c8c19102b705e40548ca710b600740bc8af90152329c0ad95030c0a08dc5fb92f32631056e0bc801d15f214fc0bc80a9194e00941d188d519a218a400e866302b6060c1748cc929b202dc1abc3f915f20d5c3f084e71266320c2828729071a0c121abc93f15f219ec4818cc685d305e405482e9194d0d4e0bc835685d305e400e898a82f30d4c139817906a6520c14b80a9170a0d4ca418179003a198c174835d01520d4ca418cab08a2290446a8179196a3a0c63f42e983c20ba21a9c44b02f20d4c05493bb12750d4e054801d0fc505e61a9817929d604641d1435381520d4c1ae823d17090d76054801d15e90d4e1ed81798152007425081788287545c4a5879302850c561f58b1a85e3120443184fc815302a400e815b05e20c541488a6c862b0bc40ad801d06a6123438c849513320d741208315103e31b218ac35d0482056c1a9931b016e53d400e83f1015a4e943949517091a524422e881105e2084c05481610f2619c4334866f003a332c18a8be886bb02a41788357803a23ba18ac315156602ac2ab92e486a70bc40548a6c860f24fc782860110d50bc60ad801d27760a4405482f1047a4eec53542f182b600749dd82f105230a441f842f18152007453d415b803a056c9a942e98aa61832104c80510063c3c6a08d1b075e3564104429389fa0a4600f85708503) (ReplayFast.packedGroup 6 0x291c96a84590bd201c43d1930d01a2023c2a984a6811f00745318a7d14e2082c014808f060901c600e8a63008a033c16192d508b208a42f480f3092a0414200818d02c205dc0f881fb02b238840a889b10456296c0388553064a02ec20783410ed22ba20c6ca4708b24b3c1128a8d02a1041600e8a63008a03cc24a8a47019e0b0c22c82290bd229c408280d1131e08940a8816103de05649868add02561dbc0f9415980162cdc5a58b4107960562082c5e914fa00a4710820b09660222079c5b10089033e52385e908b21f640d984d302a203441154045803a298c2f48045018f196c0824045803a298c06387d90fa211ec3d187d51072291c96a8459045217a40838a6714fa011420087ef031a03cc06792cf044a081430285b70d66129a0c6c459042600648ca8b190ece154c3b84045801600745318a7d14e2081c105802902c2023c904804502b1031e083801d14c6291c2f48a6714fa05448e7801d14c6291c5338a7d1c4217a40a8953308b24b3c063806b041606062008178808b055c0058cfb19f2213c0224179801631da0acc00b166e2d2c5b28b6716822d8442784f880e306c40388e2082af002c69d40f388b2084c0c08177018e187434640cf88b2181c2b0822d0c3503267b78cfa818f06040bb84b8808b002c6508ce5128633ea00ec01d008a534c063804529b2478c9e48ecb01920fe400e845703061154728944300820df404e40c987f20d1c3a740c7808a53eca6c818d01a2031c18240ad909e15b2022c01d29c600d42f88925006a22cc02280ad019e03cc57a8cb3196a213c06440f3806a011400e851b149a31a2067c01d1356055a064ccb318fe27a46554045803a538c01a88b30be216342d486810c1e152c1c78045015a055c064843902b2103c0798cf1191232f40678ce081e72af43ca862f01e6146460f884f06710566200871702f23c3c9778a5c819f213c5cf40c9808a055c05680350b52183c2f886810a960e3c31f88b3003a16341f6815901c603240678c79035a33c46448eb119c106b62ab840f0b8a307c0798467109e0cd426886d2819f033c58a840f0b8a127c5af84ad109e4a3a0abc0350be21a042a5801d274a1c64aa2931b05ce26643b78ecb02ae1bc404e815b86e6103a056c0ad006905661f682830e2e3c3c0bc4045806a16a430785f10d02152c1c7863f1166007422c851b259e29340b080450656056463d884f18d60f2c27c8c7282b3007428d8a4d135631e2067cb5916c6127c5ae404588ea0fb40d78045041502561b98d32806b012400e94e30016007401a8025012a213c67d800b019e31da04ac00b012a009401a8443003a00dc0ac861f14aa330464683cb06660cd40c88c1d19da1e4c67d81850bde1904307950282b306b400584430b6233ec6608ce50c6605649a38fa2812b002c0128035003a025442794bf19f50256005801d02b6187c04a8c7682b7007401a8037035a002c23a821308b20b0c51b815b18ed06b60058c8d13d233920c8c44309160ce42fb82d482f310042b440e3896a1bac12140958c920fb452683e905061c5caa680e31256025475d80b30a29056e7b582830e261cba01ac00b19f2002c00e803505ce1c6463b81578e1609ba01ac9ab003b055ca7d801d19264eec0bc803502ae53ec00e815b03224b546538867195506460ad8179006a055ca7d801d0322213c3c28c7e832353ec2f88d5b0fc224946d6417982ae22cc00e94fb196900d69dd815729f6007465988b329f600d20adc15729f6007457a41599b06208a0abc00b003a012422a822923c6103c676849f19c903660058cf881a7002ca7c8cf88093002c658401d803a012406985f1116616a4340860f0a960e3c0ab884f01b2327464c849f1935055e6788cdf01e7127c67440d9803a034c2f886810a96055c45980d901e6250c3c28c8681b3007402480d3116616a430785f10d02152c1c781570662036431f84590a364b3c0b0815902b5036606c90fb19e1056e670815b19a905662078159197a056e2ab85c50da505661f692e3128631ea0abc5a90c1e0e3c07acaff15f6127c57e40d38016012400e8443101216345418ca116060cc40ac8645030a17bc069884f19f6238c660833f07964d1c64682bf19b6041c07a84ad0a7a0c1c0e1888f0ea608a4981841507360acc88b40d3801605642f78185194201245818331003a110c4049347191a0afc4cf8ce519b6056c67d80d919820fb40ab80d32a11056e0058b030662238c66084ed01ea0c1c4884159801600740248b0302b23284198847d090e041c07a83050802442a0acc00b19da328419890fb0d1633044dd89c9127e13340058ca128521d4c07a853119b503ce648899f19d1034e106820700ce038a024d3bb009202b62f885a90d02183c2a5836c80934eec012401d8092328c00e800b1942012602480ad0be216a43408cdd0c1e152c1c78546815b012400ec01d08fa0d444598035a63653d49d282ef006901260058cf9003a00dc0058495091a323467293a501821ca4a8c88cf121e549450c8cec806f002c581401da7760074438800b003a12346fc401d803a334441a83510c96117498d94f5004a51f451780ad006b4e9439b95170d92117440882130be21c643ce870b0502008a012c00b199d008e4589408803b002c011801d07b6520c4388e1a803b))))) (q (q (q (ReplayFast.packedGroup 6 0x6a404282e3066a04a416f844a8353344478780a082c71dac9d2881902ba01c42a5855128fa00ac05e863d1e461464301851107221db40b1837300aa34445848f0f08020f4c0cb84df021e12dc1d28c1882bb14643ce87a70a221dac9d28f230eda204487a851b0c7a152c2a8947d266200ac20b8415083602f40b1815d263a01520aec5e502b9058e8e78980817b02f40b14055852601540d44091814202420aec6750fd21fdc1df83c10dc61c8c0ae451b80361dac9d287da8a331dac28bd3a521e6145600d87da8a231e9c4f644e58e161f5c3af828f0df504ae08680ed211a2a4c09544d38bd616ca266c7a90bd6524a260c23115a90cf6207945f067912aea2990ac852712ac26081a884e705645b6822c84b750ac0c641778bce0812047c43d088e096a038c27300e2023c0bb83d30526123414b429387a6520c11a82f082ef05e4038808f02ee2ea437f4177821a2ea4269408f80e209cc14993bb099a0434177808f02ed13369dd80d302ed08f60c6832080e30364139801b047a4eec00d8273047a006c3cd8c2300e109ce0e2827301b2006c266803c89a3006c14844cd80360714148445188ae188221fca7306250cbe3a98b2c84e7036400d803704e6071426684512206520c117826b060e012417c830502b20afc19780c1087e4e94a8b94f5067e0f34394879302c23d72266c01b1452015a172c9bd1192111c4138b9b05c9132e3788088812313941e9408b8116024219ec33d099a132c26890508397072c2b3427ba77609ea264d15922ae13248ae44fda30a13548c644f1839e076c8a0427b81460ff427884710926105c13d933709de15449f3951f0fe21fe43fb85eb037a256c3bc877b0ebe13f41e9840f03de140624a853508e5125626a849483df04940f744fd8f8e16d438744f78c7243e462744f188e209ec99b94b5032d13960cb825089c706743be44e18a3a027a1cbca951ece06ea169c4752879078e23a8396817b0b3c27082d3017a312a0ebc1d703c607347ee41d7a12e075c7ed435b8e3a04043b342ad855a0d6c61844df89be45dc26c917489c312dc16944df898613048c344c583ae13940f1914688cb119426184bf2559119694184d5252910d694984d525010d5e9e0867c847349642629042839710d426184d503de072c8da4233879e0f441ab4211842208e423682328423119c232821086df1c5c050436d8e161c440ce42db86de0db419b416d82da0b6a269d4f9018d0d5659785431b5103e623282bf06aa03e20d6c65b0bca06b2268c4cd099241aa266c33d0996137c26390528997138c27084ca867b0cf49c284e5099e49ea25ccccb04622ff2259cbfb046233220b9c60702e512b64249447053912a62c8925e88c31474a23429d853a1182253c68f1d6d12568e284bf2371123e80384d5201511ce3828ce288d334d41e78d2888c32a7c26b84bf20a50df61be802488bf18248a8445b97922ef221cc63f003a10e222bc5590ac20662136c26d295240ea136c4db04d9114e1c295250331112e2a88b1c888329f443c4439a39e2c0221ad1c524c6072c8bf425382ca4e9c1294429889e192c4158fd1073a011c9e48f911326007433e865b14c50fc61e6833f0f2a3f321b6c36d06ba0a5420343d580860104254433587aa079c0ee900c812307d40484237846e127c19a43e9896a516459343478f921e8453983470ffa105438b86c481330a9404c400b801618da1efc00b15050f6e0058f5287af002c451401b8016006a1e9c00b13bd0ee600585ac875f002c75c43a380164bda1c7c00b231d0e360058c2a86fb002c52a437780162e4a1b7c00b17710db60058da486d7002c7064365801621521afc00b1c250d760058d9486af002c6d543538016374a1a8c00b1b990d160058dd88683002c676433b80162f7a19cc00b1bdd0cde0058da2866b002c70a43318016385a18cc00b19e50c360058e0a860f002c60043058016339217cc00b19810bc60058bd085df002c6fc42e98016379a16ec00b177d0b6e0058dc085af002c6d842d58016371214cc00b178d0a5e0058b788527002c5f3426f801635a2135c00b1919096e0058d70849b002c5d542478016348a121c00b1a1109060058c38847f002c6a6423d80162b3a11cc00b1b3508de0058e028467002c6fd422d801633ea10cc00b1c1d08460058da6840f0fdc09041f1801a00644b4898e83df45fc261917283c30784571853515c9078629c853d1895070e5838c05046a334a0bac17522e107063a18f8c836b1ca43a1804d000d053e074814e836718fc97980c6835f1cbc3518326835b18f433c419d902a205c3564191821a06d20c6c41510c105de0058c6082b3002c650405b8016333ca3d805b012e10042b7871728b20416171840e81e7002c60a40cf87364d5c9699301040901c606394f5003a298c2f4864b11321234005801d14c617a4a8b89ff0fea07ec2a9807116ad031e00e8a630bd2031c0058ccf011f007453185e9018e023a064c00b0191023e00e8a63011e067410884010609023e005808f008a007453192f7009233e46468cfb0666213c3c28ca1019e0cd467685e30f26211c0c88cc0819f002c1e483cb198227f4182408f803a298ca7a85e92a2e27fc24681fb0fea154c20780718676137426b89a6808b4eec00e8a630bd2031c00e8a63008a) (q (ReplayFast.packedGroup 6 0x39a07dc13901f640547fe848916a503ee26e81cf228d02f624784dd09ae45fa052c819005a01c404a90f30e7e1cdc1c2808108061c5c3fd8a110046065c96184df081d0256016881900e20e1404084030e2e008c095947d006a1ea43fb8197012a0a943b9874528be03b41b98987017a42848518fdb01f6427204ac819005a01c431e80810fee1e743d38035012a1c5435693310832029204ac819005a01c401a80810fd60e142018717012a1bea02cc3d3032e049402c815d098a1364805415da30e1374804405981da0f4c087807d02ba01648398fe7203a0e7c0c8415d839a407c1319022824b03b41e98197130e02f40eb90a082274d5c00b80190961025640c802d00e218f404087f7070a008c3d48197239e1a040de92d30a96024612783d2804702040958819005a01c4a3e8385091a4e94a8b82e70e32549421487370f3a1fd451384030046207c1438b10804711741098811004502060958291010205b440c802d00e2152c1e9812b28fa0e1431e8811032e028c08980950122179433a81250e521cfc39b804d037a058c050892b050e01a438a809b0f3a003c3fe84f50f15049604080a30226025401a8772812b206401680710c7a00d43b7870b0e2e4cc420a82e0812302040b68819005a01c41c2812b0a9600d404a8b2901210256040816d103200b4038854b100a1e9c40192ef0146044c1c2819707a604aca3e87370e2a28444ad86f71e1e028409281ed012a0574242817482db206401680710f5217ac791876f1009058e0b281d104a5044e40c802d00e202042a583d302560e1431e8035020e473c26680ab037a065c08992d301cd044e0b2825316a606841e88ca481cf065c9fb84c1021e2d4c8a490e90a524502040c035165a039a011c47b022602047cc82cd0045044e9e4880e81cf039c016881900e206b40de812b02c602842f5947d070a18f4148867f032e14341e980ed02ca044c23440e7903200b403881630bd606b4095947d070a508ca41829107a606f407681970226353c68e8d491a96039c694416b832e03b41e981bd23a6261c05e909682c72064016868100e104ae40c802d00e215443408819005a01c42a8863d006a04ac41587f30ef104ae40c802d00e2154401a8779103200b403884170e161fcc3f690f30e2a1e44307897a822704940898c6b034231d2089c56b228500b6077873f0e6e1c6c089863d005a51ec09581630e161fcc3fc871510560d2c20a83bf078201cc1cb4163805a044c2a880350ef104ae01693e7022500b6077802d0e7e1cdc08987190e1605b4148402d82e203bc39f87370226058c0b687450e8e134c38d8983142e00d40b5802d07ce4fdc095402da1ea00b20b8c0ef0e7e1cdc0b1871b006a0fac18a88030f3a1c5414586fb10920f0a0b5c0ef0e7e1cdc089816302da1c6c01a89a102d505b62f8828082d743d40414163822618f4077876f0e161c54420860f0cfd04e6076915d213204e4800412b832e043c0768b0922c6457c8b09099106e0752016c3d3032e0284095810f02ba079c80a900f005a404a0aec0ed2136400c8b5813989ba02f2095c0a101da0f4c0cb812b024a426c801807d017904ae095822f181504ae1e88d331a6a127c69b4113a1ea006c08987190e16134400e86ab0155044e00d879a81df4e9428a80350ee61c2c388863d21e64cc43ce87f308321ab4052c727007f184433e4035807e006c01a870b0e321f6a01ec15707a2091a01ac03d103200fc03890f51306006c35580ab006a1f6a01ec819007e01c487a801b052200f2042c085052e0b740b8833a810b0f6c0b68240807f0214340803f0ed21fcc879403f810a06b44c0840f007e17c404281ad053a118401f85f10bd6057413390f3010a0e14a3e932913b21cdc39f9517032e0f4c0d681ef0226207405285010e3611942cc843506c614d4655403f8c7a05744158419082a17ac13390f30e6e1cfc2f883852a2e065c1e98051010a06b4a3e8315007e1cbc4ad840f037a029407780ab01da068409581cb0fe211942cc9173219a0644087412b86aa07840b5811389aa12fc8bb40ef92b6029414e85f10bd6065c1e9847301de14d40e540ef81261fc41528f6717ae0c82052c495035100fe0ae90f3070a02140d6947d007e0294053c29d081d0296a2c9373056e0034906403f82ba43cc39f8737062a103c2f8803f0536029404281ad130205742f5826721e60144a8b947d070a2224688892b0fe21a1c58586d10156065c1e9812b0a02058c0878257014e427a01fc0a5010a06b44c0815d0bd6099c879873f0be20e14a8b819707a651f40898093037a344413a892b13b21fc4343803f16161b4428085490d7a1abc35b898926d209641d383f4814b02140d689810bd6057413385f1070a545c0cb83d300a251f431e80ed02720434089889f01de103c0de8d1128ce2c2c05286d102c6207426484fd091233320b1c4650a02152412b81630353471426191b482c716644e5921082bb02140d6879d0f4e26043fb87e90a2217c4a3e8385102224bc3bd86ad0dc61ca43a288291256289c026840f053a02840ae83c302c6027c00b8019059a1e2421980a308f5058e0078a97058203ba0aec51d0959021640c876b0eda0e4479193a50a3214440ae80710a961544a3e8603005602f40b185e50be21fdc4c083d3032e) (ReplayFast.packedGroup 6 0xd441e682d6874b21141bd87c9147d0e7e01b80c7009d0d5e0868c1e86070f4c0f7c23b18d907b60f681ef03da34941e68d18813b043405093bb06ae043404e812f023a04a49a6839f06063f64099933b110e3fa21cfd30b0996423c0a9908a8727221c83c423d935210549a141b3875a0b0c11e41339fc6054c7f3409d818e4eec0d9810d013a2364063854b018e0d5c340409d818e4eec0d98357021a04cc020809d124a03a209ac135223a1cd4895413582a6221c88f4133823a031c9dd81b306ae043409a81330726152c07482650b4a3b6c895936322390e4e1329126826b0d5c7fa80c7277606cc08681351fe6152c9a680e903720e460a98ff0871f0e3c86d815321a10e3e4438735219d031e9dd80c6870b1cbc52b4357a7760d5a1b9c01d14c50d5e2f880c686ab069482c42e3a5063b6c83340af815e0b8a1a5d057034a419219ac2b90653516405340c78dfe031c8f18174862f054c39a92b6862310040454303825e04a47f342f782a64372173d05902a641ca171c50709e90b861e2810a85bf4b4c4188148859b199496a930503a70c14252829682d326340b4925b0b3249aa0b4c593095104c60f481d32045047e0cd90cc800300040b48131023e3fb2162c63f003a4f5c53142c185820ab623e829715fe0d0411a823b17fa06cc5c74297855a32241a0943517fa0a5c160c2c119950ab61608ccb055a33841a0863b0aa251ec5c7823113ce2ff2160d40518e50ab6156829717f90ab61568cf1004633bc4278cd7137627245b68c9d0682154443a8ceb12b6066c5d29284855b0d0494c847d28f612e45c7429d833646d214bc23515fe0d04118947b171d030e061897f02b10a4e182826b00ea0562148cb6d066d0a2e198884f067109d60c6934283f7066c12c911c81170ffc045415182a24f5a0b9d3d70c0e05444828030811709d40b9808b03f62fb414084a504db09b457f428195fa08d466442018cb616dc303867c83f705e410081fb09ed00fe304803e84eb51ec0bc426d846a332a133d23b02a6491a0b9c201124a05e2045c179036610e40fd863f259e105c8f98201027e032c0b9808a84b7108420a825a84cb136c20742638a86103a12cc5cd081d095e267840e84a7131c20742518bd613da127c6d90955017623a805c83e311640f8424d8d8e013a123c0fb11f1090e01a89e0848311543d8416b838a05aa0d9c10d0365031e08680c684731a942314233801a0eca02bc38500ad083623c89968413110c56640f78c5e03da102c19d0f1507be1e883cf1a2d07b659e8ba083c718fc8f9804313690736055942306fd062e136840e806b00d43a085e50fa2473c0c592ff02a100d601a869b039a013a0f0c37703af08c418341b7852a0d02073c23301cd05c60db80ff051a078a01ac035156e037c0b840358d36009413581cd006a006c6b181d503ae00d434d8ab7065210540f681e1009107b636383d283c30d04317816f07e21b1c396830483af0e4c17c41d5803603620e6c179080227ba01ac65f0d3600d4a8180ce83970f5c12141ada8ba15643c741a98ba6103a0c9c0ab29be0dfa0c8c3ed0802248a0c5c65b06ad01f603e840e830714f42074175831605c62078305093e0d020b6c45905f905ae1098163a7ee130457c415d83ba07448a3413980ce1382095cbd70649042e106825107a5024610280908167142427a80b3028100460088019013d033606682f681df03bc207401f803e00640854125a5a60fa205ec40f017a3c1c42f40578036015a089c6170ac20b1401440fb838a0ab2077d529047100f601e824c81cf0a641e582dc80af039c611805681cf206403894f921ea1e6a069c6850682034c8f184a50609034e0128c230192121c0ac832d08fe0ebc0de817907ee4682067c025019e034c073826b028a05e2073c01b01b2276c1bb8977060a115453c80e7019211fc4fc86dd0eb21ab4388826502f1039e0ac897f19ae01d405b89bb079e08ac4e482f90c0a3a2c13940d3804a033c00d80d9087a0f7c0ac8665071e039c069826b057e0cb4181822d04e619643ab89d113aa2ecc46b8917062e4ed413b83110e0e0be2073c3030191034e50d8178819f056401b81070f36013c069818323c60c143f0826b148e299c22040a5a80a05e204aca2b02f1015658f8802806b1794512402d8bca2ac4011c819005a01c431e80230be200d402a870b0fde1fd4879882b0ede1c541da867880b312d434f869d02250156011803508020ffc40c802d00e218f42f8947b070a13348e780ab003a033c40c807128fa103c60f8054806b206401680710c7a008c2f8947b28fa0e1401a865d099a473c04a92ef10064b0c52980ef277624ac055801d081e0dcc02c936b064a47ec5634095903200b403880230be218f433e86110d0200d4388870b0ede18f487993310f3a1064551408197c213a457e405984122c2402a4023903200b4038863d0102025402887f70256008ca3e94830fd61fd4a028481070a473c05081bd02d601644d88372812b008c0408819005a01c41c2863d006a100c38b809510562274052859b0bd624042c0855b0aba294c2c386bf0326010c15b40a5903200b40388023070a04ac05293f7021d029640c802d00e20e140118197006a025413383d30102100c38b812b28fa02942f280ab0dae06f407d92d31526))) (q (ReplayFast.packedGroup 6 0x81ca0285510036153c04480850ee61ca43a1873b016601fc038834501ee10dc19f80c5260a0a2a062c62f0f2a1d5410489c104aa23aca5e836902de0f4a03fc71700fd02ce38b80850ee61cec3a18089280a00842a8801b0a9e02cc03fc3eb062a01fc3cf82e9029a213c0c340b38e2e056c183820700e20d1407b83b907a652f42f782f305da4ac414540858e2e081c010815b0a9e1544010940501660214332930505d102161e98717003608c418380db08b24c1434482250be6181c3028623020a0fac3f887f700e21dcc2df84c3087a1ca485e8825151e26ec16d89c9010a1e5410140b38e2e1004059815a81131c5ca0280210aa2153c1e4815b011202ce2f7810505d102261e481210572039c1448665020a11641a882e88043517c0108f850042517c1fe87171f122b5c1f58773056e2c8412f811b011200d427940898ee61ca402680050e7615442a783d328be006c0449317064a256c095841f01660e1c358869f039601c43dc80c50ff6539c2d081610c46012410882ad0671084610884a506a50226394804d023605041c3869f0111084621b83f084072db416a40f785aa213c16b408988f6007c1a740218a9e154409e813f0042113434180a280430704044869d0d3e4b4c48284cb291e025ca2f801b15ae083415583eb00e221dc10883d30036080c3fd85c10bc219942ed82bd01ee008410cc0c9004903de19b840701ee0d72101c01b0405083615a87b31f761ff2101c7b903974c143324187846e0daa0a6c331094a0862092c13f04490116a7d804481af074482240c79ae61aea05cc5f302b502161488330809f2734139401d803a021401b8035018e17cc0278037018e0ddc03e940509de02841d781bd2039007600e8819006a02141bf89e30681021600e8819006a20d406b808501a6153c05c83610466061c2e0818115960f340a680250406072c38b81248397072c10687610596297a101c5c103ff130424384c6830f00d400e881901ae034c2a78233010a02e41b081ff004a088410180d30a9e025c0c3823e83ff034c2a7808501720d841748035003a206406b80d30a9e08cc05c81fe846712d44c09461178507fe0ff819b06be129418642218906121c1f44203810a034c2a780b906c200d423f85f3075e06f48d291c9235612141744181835209641af414d840610a2092c097024a056a069c08501ae034c05c83470eee1dec3ae822081a7034c04283dd0852080c23f40d38172021406b80d329d60d1c0718181083e3b240a683130eba12ba0c0c08501a653ac05c80d7068e038c1bd843f029a536497987030c0a546c416882f0f5e281a0a6c1870815034e05c808501ae0d1c07184a101a5038e38b880b0ef224bc202885881a70e3406940b9810a0f241fc83f301a502160429253004a00d405c80d7003a206413583190092066c0a682f90796060407181ffa4c21224181414d806a0c640cd801d10320fb4a5f80e302b20cb418140b981ae00740429253011e00d405c847706ee1f4ca5f94290ea6009414b83df101218bc13583190092056419685c707a205bc2228795057e05e44a4890907d6102205cc08524a6039c0694085806a05e40a68ba9010a065c1fe80b8829b00d402d8664817305341d781bd017244fa069c1790cca00d438b85f301a6202ca81895b0c0a056c09f813d167608aa069c0350cca0ddc06b801d0a6e00940ff826b01a60a4a0ffc2c104d60c64182891d0091035e06b94210599035e06b93bb035700d402d4187894a0d0206bd3bb063600d422c80db097a1a2406b818704660894302814b028220c444a81ab03fe096c4168833031a1f243e7873284b71db4456856f02af04140ab41ab829606ac0ad825b0eda20b218dce8b10ba1814344842885df066c18c401d80e2075400e802309de0bba00ec071006a11f421480ab003a0c6c06c4303a45a121c921417595de05d4a7d830282eb13540ba84d3006d135601b91e309a747649fd44d18e360f1a25bcb0d161d10de21b844305dd12c625884b6899f066c82044cd899a1294589823b1a69133669b823b16290d4632293fd15010d161a8884f068906fe31c809b037e177c49444c9a0063b6c8b24495892a418a25fc4bf205d131e9218153249d131691e81532491130e8418edb253d13069168153246112fe76d921084db09b45fe44b9a0723b6c91b44b7a4fa3b6c83044b1834a045482a44ada96a27ac52544ab999a08c45ff44a9895204540b390468953410c2d29262893f04548e244959db6045493f4027887a213c013448f8ff229821f0c3e118d5123676d91b487374b0c4c0839b21fd12068dc8edb203d11960d2811520b50d2e1a592811db64192231d2a9022a41da230c1670b4a418222ec5a520b1112e83f8edb25351106220906d110e41da220c5a504ca4aca21cc43920aa054c836443984ca3b6c944434b822a0d2a21ac1e720c50156302860700a9033e31f8455029608940468223019d0ba619c84a505d110a601a866500b61e6a207c01b006d0cf619e856e874f2e9428240f3a80a03ca178d2630e6a4962073c0e7074e0bc21fac6a511622c621f4d2431db640fa1edd0691db64a121ebc2c308ea238459c43cd972e0ddc97a83d2878b48fc91e881b2485099e1338735110e48e21dfc41529650ed6a0280a0876708ec1e943a781ce) (q (ReplayFast.packedGroup 6 0x514183400b804a05e40528717045a1964089805b01b200dc00582f9087608c41e78319060e48bc24580271222244c0ac89c9137a20fc3a985230eea442c394806f01fa2094410862f0f26004c160400b82f21c5c116805b01b20f4c08d8911122627244de883f107a1d4c3dd800b0eea1ca441288210c5e1e4c19d85e11001046e02d80a5006e122c43280e6822704141e4802502f2016c06c843d0916244411689c90cb20cbc41f4105804a0326052840f01910406052840f006e0be406481e100920a5498282c081b3029420780d881ef006c16f40d7834a4062052c0a501ad03ce351838481af04341cf40d587a20122065c0d7203903160f4820e80e3113c40c849308de01c422780a30c9620ac3fb810d058a28a4a7a954526361a04a7993c908a5030e25280b985022fea059d30126a9027e23283da8113501457740879da24df203ac5e702e50136872832508320a949f2403d80ce06fa010c6390bda51b200ec16307a5006e2a88075007a006c10c855100ea00942a7802107a6154400e81d68043007403a85510355007603a8551004a154400d803d0192154400e8021007a153c00d8035046612240268087120e50a43b587590f4a0bbc1e240878a9e1544010803d0912006c01a823300f200842a78551003600d4119801d04520614a8485ef082a04fc08582b30eda056a03cc1bd075e0bbc8d140758aa20292026c55103a900f62a8801b01b21544010826b0aa20224012804d0aa20564026808900f215440438cd700ea25fc4dd80c3079202dc4e483072a121a1401e80e70e2e215c139404d8aa20224010804d00e201e400d854f0a66025604782f9004a0c14059826b0c660c1c3968cd709ce1a144e089c3138e01244758939122e0f2c19f850509da02dc16c8f7713490226043855101120e24038863300f200842998095294602dc135872d093a335a04ac0870aa202241c48071004214cc079809f0c66025204fd3bb076d02260438551004214cc04480f309de027a059c63501b20254135409f8c6a01c4137809589ce21ea044c551012a0be2043c5510a9e0c1203cc5510a9e074a026c5510a9e13bc0268025060a1294156404d88ea01e404f8079010e132c23a87cd09ca06bc34a80b30099021e0268089010e1d7c3ad80b38bde0fb40fc40898eda021e026847502f601e4192828d051e021a026c04d09de022204fc76d064a0c9c1478427083210b43e6871109c501e602684ef011203f407f813d07da0622026c645009a04ec60d8226809b01e423a82d306420c9c1f2875b013e01342ac814101aa032c55587010de9027e322813f2a12089c0c7809e809b154402686610c8a084c1a88141083a02bca53850a80f31914109804d0a9e154420c842f05920b2c27a80b3027e04ec06a92cf06a2125c146876d00f20e6c330857b02b502ce20c921a80f305c455585af00f1013602687170a9e11e43b0817b01660b2c20c889b009a1544010801b0ec211e400e882d108a1dcc307860527461d443f885ef0fd21b2c1e984fb135a0ee2059c04d280a013423c876106460a1ca27817b0aa20074a7689f5077604f4332808783220622026c04d17c61d842a8801d0832226c04384290c8a125c9674087917a153c23c876102f60b2c27a8419113610b42a8801d01660f4c1c680b9018a1a1432292cf031e05fc60d8351080604ac5e087ab28be0bfc1d78086818b106444d8664817304f439840b38aa20b2c361801c809b1d8423c8551003a008400d854f02022b64416860f0c0a02cc16586a30d921624361804c816711e43b0817b0aa200741dd944f14a204ec4fa80b2809b154400d854f004204043b08479003a013420c83bb14a2306c059c4ef085101362a784790ec220b4302860f0042154400d91eb046621143b7801d113601341928c1b0cc90136394804d02021d8423c881301660ec452840b39136040400e82cb27461fc4a5f8d4302ad02168208735208d0086010855102f101fe161821d0641016e1d1802480435014010876d0ed6154403f80970ade517c379815b0bde17a400e808502821ae402d82c702d9021606d805a80ff154404280210eda1dac2a880b328be02e410380c500fe1992062c0210eda1dac05980b9040e517c2a8801b01ee098414f815b0bc203140a088ad063e1f642d38f6281ef00843b5855105f6031606d8664817304fc3a640b380421dac3b6855100362b5c05980b9027a04fc0d981c105f6169c15580c5058e0bf422c8664818b284410640b981662b5c010876d0ed60ae415b8b2107d6097c044821301b611649828689044a07c4544818d07ea181485e88a7154102ce56b854f07a600843b6876b0aa2260403f83b881131544332407f8036036c98281c105f617cc05c82ab03e500862a8854f00fe025c09e813f07a602240629305004202cc2f98181220e0562062c551280a01fc04b8664816701fc09f82a50382025c38b85510036051498280210be607ca044c325054208f2010c07f012604f4046813f0226025c38b802108b205149828689024a181485e85bf0f461dca042c1cb003901fe38b940500421544103807f003a00d4a1483a506fa1dcc20f84210e861cec0fe815b1dee17bc39980e7075e1bec02482f904ee006c21b833f074223d447480850bb61992042c255053e3c0c1b3407f8e2e) (ReplayFast.packedGroup 6 0x7b403740259c861cd4727400b8d22000a003c0030c7e11649678003286a009422c8045001635e4018800728060b0c109803908064dd4125828f000a067401b85eb0fee1fe47cc8078806f000c22c82c30426092ca1a8045281e02ac01b80e507a6516402e81cf03d23baa02eca771c62164c7214039800600c4a1a80450016009422c8d79000e500c161803903da11d4147807700ba0674388945902b501de0018007280650d40228025007207b414784750062002ca0784590bd63e6403b842b000a06741e087110fd201e60da86ce80ef000ca1a8459008a084c1eb80e1006d00e60019435004a0114a0180390bd64b5426683d280df3d8476d8e3e80bb22e452d80368073000c0189435008a002ca07802508b2500c05580070586084ca2c81690dee248c1d88f611ed2164c76f400ba5aa000ca1a804507a6000ca1a804500722914a018025000e0a34201806900e617ac00540318006116431f92cf0006001ca1a804500ba003403b8073148a115c2ef803080bb000c3928025000e00642b0815500ba248c3ec80030cb617942dc405d8006196c37b86f90b7d009622c802500ba1c5c3d187cb011d01760018025000e0a141418a8f286a011422c863f00ba4b3c001865b269201e202ec0030bca009600188430006001c02e8283286a01140de861f07a60a1c1428a8f08b2296c037809300160a9c012409380060a0c187828701320aa44d9406f850a0b0c0498563069a01bc9be815e81270a1c39988830546023e4ac872a80df158c1a687911ebe0c7459487170fee3f4a02ec003061e0a1c1428283151e50d40228459058618fc10987e514661c5c35288150f1a5164219831d165a026c0ad8675045602bc102401fa8a2000a003c00310ea4b540018007286a01140de9403015601bc02e801f07a6023c0019435008a0f4c0039403009302ac0248920811f031412c901c80df000ca1a80452806001c201805d003e01ba03cc4570b7101be00188750e2e256c0ad405d8006007c0039403286a011422c863f25aa08ac96780e10bd6066402e84030fe21fdc3fc8b21056e3d9c17a872a80bb000c2f583d31f0a1332024c23b16a5007e0019435008a02840018a8f003e50d402284590c7e026c02492ce809f46d439a91c48093000c00c8a8f286a01142de401f80061164a1a82c30c7e08ac2be832108f2000ca1a84590c7e08ac2be8049009e220c155801e809f000c1d68680803f000c02484590c7e08ac0709435008a007c003809b00ca1c5c40f89b28093000ca1a80450141007e0018007003e50d4022865b0072010c22b85b7120a16e201cc00308b2514200fc003286a011422c863f117e35da009d47d0005001e00184590c7e4b3c001801f000611d4a1a804508b2084c00380130006001c2f5821308b2249c05480368017002c06280ca801707ac00540379086000a003c003286a084c0228459006e0f5c2f5863f0456524c06887ad000d00de0018475286a01143098c4f102e10ac1f58039148a42f426883c70d261c443f887d9004b4cfc0ad401f81c2210a009c3d7217a10ac1de400b818a535a001c179014a00dc38b805d00160fac00982390506000c4ad82b509ca1b2c07940138092002c02e80a5006e004c3a483d3004a11f400f80d9045a213c1f5801b0cca0c140a280db01aa21fa024c0a5006e004c1bb8025003e029401b801300160fac02e8729009211f406c822d109e1994241826b02b2035415f83430d0a1154156862f05ca013a024c02508fa007c06c80a5006e004c116884f00ba1ca4332826b02b20a4c196897701f2012200fc00b07d61c5c05280370036215c069400b814a00dc009802508fa002c00d8717003e01bc02e8733006a1de4405898104d60564196807880df029401b801b00ba004c012847d00161c5c49780d3003e1e9403780350ef21f2477b8f671302105c04780a7011a024c15580cc811f11f4052840f049a2b62037c71701c61f243fe4025a80a009202ec0a5006e006c72f40038fb20fac02e828300060d244968bd680b715d44c28f1a804f066c8db401f8e1a10c2009c097003e17a4009401f8036025c38b83290add004e00d87170679002e00584890026029401b801b01b2002c02d822d0cb21994013817905f2007c135832d02b21f0c04780dd00dd023e0528037028e03f412089f5036e012200fc0a5006e006c22c80db260a126c24c8a9117b6089400f819880df0c1466b89bb13921c5c36a402787a6029401b801b0cca037400986491b760a6406c89770752220450280e705ba058460d802709f22e9a009c665001612240098376804f0f4c14c80d9014a00dc07382dd004e0cec4f984f8804f029401b83d3016a037400d808e8027004c005802704d601bc196815880df0be403780a5006e02d40bc80dd0036036402481b7011f1f0c4fa406f814a25dc01b4027845a004c39480d9004e26ec4e48b6d02b205e403780d9004e26ec4e489c312720c14052803700360be427380d90c66029401b80ad06321f0c44280cf016e0e9a037c0a5081e036418282f9009206dc5d2809480271ca406c874900260324116802707160562013c43d299a0c12009c3d3014a00dc00d80d9014a00dc06d845902021a240a3822501fe088a005c0a5006e006c082817901b2029401b800b087a110c047844905ae)))) (q (q (ReplayFast.packedGroup 6 0x1da40798065044205dc093802f086a065441b8c49023d05e60538717014e027c3f9834b0012206c28b80ef0146121c69e416f822e1214668415d8e2e11a413184b6822b403c8c081a322f1035e06b848d2035035e08a80d6806312a409183c300620e646354153831e470a0a1c167034a46e2098c1e703364012093c1b3013e03cc24a86db106e0d944eb8109293609243e284bf0712268c08c8d3e824b149c1e1410598da08ec5bf40a9815216941328faa815339344438e488067170404d803f024a09640d4814301520dfa017c02f0065003e09381f7288a04c40208045001e0044a228041027a020a007c00f020a281201ec03d02f104c69ee81279092029a091c17f0b4a127a069c0d305e1045e00d806580ca12e207ac0f502f904360c083d281eb06940b3923a80cf01ac03340d3834a059c92e409780360cd2033c01b23c24dcc3bc4065834a045481b4033830a410a017c1db03ce459a004c009096200240328009087201dc0048439089600bc05283d300fa006c2b987f90e2e2f24587402f801210e404a801b00124154056819b0325002601780670882025c06280950012394c05280ad01a20162004c8490b4a006c0048117024644d4a0d90de801316948e5803328be19ac91281270011025e033846108c5019e033810d28c21bac1c39363048a0354049807901d1019ea3080c901a6019c00d810f012e01e407a410f815a5182033d461015a026a032c1ab0b4a1cd482a406387a6079c0e88ffd03d645140319141034a450c00d809500ca2c5c4dc8fc080cb0f4c0e88063228206948a1801b07920334051816280c70f4c0f381d11ffa07ac8a283c900d612ec8a580632286006c45d86a7018a45240669097229a20cc41b848701463122031c3d303a2079c7fe8167291e0572029c1d100a613aa01ec167034a45da01dc03d0076059c0b7403b80c600f40e2801b01421cd435a92a100ca497c15282ab2482485c8f784890e12448c096804100764352032c1d103ba069a01dc129007622aa031c03d0e6a117201ed295007a3b6c83c403da52a00f400d8130807b4a5403192b7038a02840d2816f018a4b1403291cd00ce1a846b9918b019a43840ee821b24de4944244812915c20fbc1f1803d021d019603192b7258a07140e381d1231649bc9be8043035e01949289227226e0474184848915e62be41df91028263069495640638b82018c0988887062e4a52047c37f011e064a098c1e900c60e4c03185c1007207140358aa903be221c8c5406380c6054c09840638b82054c031826520b2094c052906682a717040318039038a028415881ad291e054a0d6c5c100720964033806b0b760dfca4180aa82a7170401c81c51552054c92f81e522f9018e031948f036e07a40d68115254906b601c807d15fa018c99d946101921db4a2f81ad220e0c942528b2a836f018c8398131a62204c2031c03900c606dc0df825705cd06fe1329058836f071405082b102a6497c0ec81e5034f4704350917c80c7071401c928d036e41cc05082a9055e49349109205034a018c37292a5034e22bc08485d904fa44c4180829a834f0b440d382f7059e3b2c35341b79db64a320dac423083612440b541b385c604541aa417d803605f4922402784b2009a0d7c06912bd06ae9488edb20ed06763548489031501fea2f807e8153032405485590323188404b8025883a00920c7c1a5238d06260a684aa830f129c1e9418583ba401a0bdc17b02ce0694949417982f245fa0c0cba5096505fe80d8167203d05f639a923682f74aac39a928082df4a0c39a92ac82d305bc0b4406f80de491c132903c82c32fb40b08c6c82f31cd48b9417783062e9457e4173a3c226740a4416382c615fa0b8c3fb011505be39a815324cd05a60b4925c82db041c09a40c3818609b20b4c88724b5058611a8aee82bf1ad41274159910e4a5a0abc73502a64ae20a8c26d06f2129414040758912120c28190ca800701d400140218042000a01ec03d000505362568002828f05dc001414593d6000a0a0c201000504fe0a88002827b078c001402d805a000a09dc51f000504ae4788002807f00fc00141258576000a090c1cd0005046e51d800282270944001410584f6000a080c243000503fe22f800281fb21d400140f98b52000a079c6990005039e94c800281cb0c3c00140e38a42000a015c02b000503867e8800280a3014400140db90fa000a06cc39d000503568e7800281a726fc00140d1989e000a067d435000503368f9800281974e5c00140c98cb6000a062c675000502d62f38002815b179400140a98c72000a052c54b0005026e3408002813319fc00140978cfa000a04ac6770005024e31f8002811f18f400140798c76000a03bc5f1000501be44385a520750176375945f070e0c92023c19b172101162f5800280734f9c00140318062419c0b390788063169408a92ac804b000c01285f1084a152c2a8849300390096001842f084a182c11592cf006253ec0be85e5006e531c2a5836d0aa205d401c8ecb1f824d5ca07802480730fdc2068aa4806f00dc0014031800617ac001860b259e006c1628a450bca4d5c001860b04561094967804700360b1485e8a4526fa124c0018031004a00de2a583d2804b00940e7807d06b23b8c1b884808063205c212842b0c321fb43fc86ef0782) (q (ReplayFast.packedGroup 6 0x3e056800f031200640048025001a1fdc3fc92d302f6010c01481a100220fdc1f04011808a0b040048077148a25741f5801e801f009400680090ff202b403b804507e60ff4008800f07aa0664070400f801e065c017d2d30053010c0e3803c804b003400487f9014e02b44c08778803f330c3ca8ca48033003400487f9015a01dc5e2800e802f05ec1b1803c801b02b403b8045018a0254012801725a602949ab800d00b2085c1098215030e3b440144017812a006c0048077002e028400583fd02c626e406680a51f81005e00d802f0062025406280090fee1fc43fc80ad00ee011400c80e100e626e4066801f006e105c01d80170a3a4e3c0c888ff072e0294765401980ee00dc00d807702c600243f887f90076006c01787f7015a01dc1f3805106fe06f400bc01709e200640e390048063002405680770426058c17583e7037a3ada017c0090fe21fe403b80ad0fee015c01b803b00360dfc0188017005e0062018c009015a01dc0228915148a503a017c077015a00243fb80570ff22eec01b8045005e0f9c16080a5006100be01780ad008a31cc05284a508e500be00487f900ee2eec00d80ad0fee015c1bf87f1008a0fdc1f583fd148a00dca46803b002e00640e781a120ae02943c1823b16862cfc597881b082500668dc85a52031005e2cc87350901002e0048077008a02841fb802e8013002c0528008802b0aa45498324801300543f687f3014602b403b804528c200241e680190156005c5e68ac90336060c9429281250615dc41b917324fe015c3b48bd3103649f200bc0ad003201dc00483cd002a518400b884f06de027a00bc009002a01dc011871717590026056801528c21fb43f9800b014601dc022801700b605140de851d01c603c4024813901de0d2c0d9809f010a008c38880df02de09c440d8383001234dc07d876900da20dc08a405b802a1c5c00b80ad002a518405e809f01de028c02d848500c9016e0f78b0e80931c5c00a402f948a4df200bc015002e01dc1b78019801600540a280a300ee1c5c0414017815a0054a3080d703a203ba00ac015014e21240918019015a005405394590572028c00b8077020a2b0a00bc0ad002a01dc04b800f16fe0064091401580ee02b496980d3002a010c00b8991005d005e03b80ad25a60f340518017179e195c0228bcd0aae00542e0819b0b3a255c4de807701460114056800b25a6005c5e680150086003c011811b17a62ebc0de862f088e21ba00bc0150086034c05680770906147407a827e802b067c00b806b0016034c034801500f2028c03b809901fe2cd4287812500922b045c48487170e060c553404981ba0234041401780ee005405180ad002e35cc07b80f501a6120c5c44017801603fc0954015815a4b4c0e880d2801702b403b83d3002a021c00b800b012a018c969801983a212a2005c019018a006c005801500ee0f4c05180ad008a05ac02c4031894a012200cc019010e005c056801500ee0f4c05192c30061012602d8cc8806351641e1804900ce025c018400b804a002a043c8490029018e056801528b21fb41e18f0723c201dc1e980a3008a024c04a8ed102e605940ae81c8802f02b400b9461002900660878014802f005403b83d3015a011400b81230036031404a8025036a016200bc015015a4b4a00ac019002e00540318153019e121c04387ed0fe6028c022829d034a46fc8e0802319a2206c8dd876901e646f441b8380810f005400b8063019e00643f6807707a6028c056804500e6039c04383cf078637542528dd081cf37942528dec819f46a40d291a6810f028c05680ab010a01dc022872105521b04247881d146a047a042c0ef013e121408b4063810a018c03b83d3008a0b04252823117f5021603180190fda1fcc00b801500ee0f4c05180ad008a545c03982c1094a11cc673805b07860dd404f846b0d8251cc6554073829a02aa031c0a3008a0caa02dc47319ce038c4278ce8809f2c144278b068087050c0274019802e034c00a807707a6074402781770146005c069801500ee0f4c0e8804f014e00643bc877b125e04340118043015a01dc02280cf01ce1d441ad92cd1466016c4ae88c5148900661e981dd00c5005e0398015010e006400b87352359005e00c808700e601dc1e981c7039e03ac00b808481d71cd48b54017803601dc0508045002d006604380730036005403b83d3008a49748d385a5038e410400c9164810f01dc00a801b014602b405583d3008a079c0e881dd00c6066c80c80198142005e9be80870086005c00c8069148a03ac09e40738036028c03b83d3008a1c5c26640158146005400d807707a6049c04a8045099a05540568077037601dc0228017001a01cc7688a45136e03ae56b80ea824f005409380a3015a006c055807707a605240ee813082930054093807707a6006c05184c9015a02ac0ed84ce824f006c05ec0ad00ee147413f402f83ba00f200ac015015a087c00a807707a6028c02280bd01a62e64017848f019a047c123841110fe122427f411fa2ce06948b240bd802a01dc1e980ad03ba00f438b813880db36cc2098df6805f010438b9446802b01dc1e980ad01de00bc0a58149002a01b40ee80bc805f00bc0bc405780ee011402b9517032d00be05180ad0156029c3f681b30fe60d2c3bf809f01de01dc1e980450e2e) (ReplayFast.packedGroup 5 0x6c05280110006007a008c011000602941e9801b045e0182008c0210036041c00180a507a608bc00e8bf117f6006400b8757002214bc0098f351282300c0c689350c661ca43b589af0252444a012c2591fe9008605280030036007e044801c8033006c00180a5162e0f4c03e810701d200647138e2926aa4d5c9b1869d1fee02bc44380db1fe90066000801e802f000c05283d300fa00843b680171fb2424445d8018802f029400b800300360094a1081628043000c05283d300fa006c01080250196058a012cce9017e3012010c00300363f6484a80a121120c2c84382a928be424400cc7352115005e052800300360204076802b02c6032c509908880232fbc5f88e8317f5003e011804e801b332464187e1192d000e00080090036000c006876f011e00349dd8717001e005c0018009001a1db43b7801b06e6029400c8010801f003c00b8003001200343b6876f00360dcc052814f011600841ab930b04e9008657e8af900ea116a007c00300120034a30801b06e602940c5800f0e2e053c0124017801a1c5c0108011001e005c04e80258006002400694610ede1314001800928c2006c1b980a5033642ec28180b8802f0084008800f0006022c004800d28c2006c57c81ff001e002400d934e8023005c0018009001a518400d818b0266067409480108043000c004800d28c2006c1b980a5029e062c9dd934e803f0e447fa40198a2603b4161826909462ba200bc0090036000c006946100f6062c0ce812f00234eec57c400f82e2028a006c003001a003c40192c302b5003e001800900360dcc1ff840102c10036188800325a605a4006848702ae0564947400d8012000c96980a302d24bbc401801b00460dfc1b980a50a66071405c84e70caa066c00681510042044c0e186a1001e053c985838f022204d2007c7bb25a6003c0088019002e221c90a4019910e46e200bc05f072a014c1ec86df11f647b4084846d04f100468db928702be484a007d2d314a6099c141811d02d9003600d8af8800703240688003016a035400680b50022000c0ad81b1001d000e06480f9027602d401c800303ea028c0614011a7761c5c05a80c901f200e40b0400fa6aa4e2434f869300aa0fe4016400d84160fe406480f9016a03440a0813f028e1f54059400b814a020401540098136000600680090fee1fe40568077004a003c00580a1017a0fdc155802f01fe0f4c969812b00822b040968001002e2e12007c025001a00243fc80ad00ee003c17592d301ea011c0088489171100469428167252d003e00487f70022545c00740118032009400680090ff202b403b8045005e065c76883f712b9))) (q (ReplayFast.packedGroup 4 0x28438b8001001a2a4c2658011001e099a008c0030036058a007c0030036003405283d3001e0044578823b1905004600d800301421c5c0118001001a2a4c07280a500222bf45838af9160a013c233865919ae26ec4e4883f107a1d4c3dd8325054a200a008c01b014a000c7e080a10e2e00040068a9309960ccc66480c1071d003e049800301420b0c003845907ee097455284fb018d0036001801b020e0044049800d002e006498e934f08b2003c063806b0025003e00d800d00324d3c00b8003014a0f4c007807d020e000438b8ff5110e3fda00cc017000602941e9800f00fa004400d8107000203f4a028a630142009200bc00f023a003600780110036041c00180a507a60034038801700660004a0280a10175005e0068003014a0f4c007807d0036041c1da8fee801b000c05283d3001e01f4008801b020e14cc00e867b1992325c011801919a2334c006852f08b225144498017026d00760078003014a0eca00cc001006a04040fd8120802f02dc06c400f80360294008800307a62bcc0078017160d003e00d80a515fa139c29988350eae196400e8af9001e2db44e8886d0a56066c00c401d80060f4c8ec844f0146124c57a83c908de2bdc19f8ea1003303f45804017800200d408080e3024206f449080268027000438b81348023) (q (ReplayFast.packedGroup 3 0x1400d8088801f3fa44438fe6800f0004002800d0232029400d876f0eda003c044800307a601f402e8011000d003e46c940701d9001e99180810265001600d800d001e004c00a80070002000c38b815b0152058ca2f895b01260ae415b80c907ee00140258450800f0004007800d000e01bc3b6805d0315001e00b800d014a000c00d816302ea001a00bc01b183d0056000803e80270004006800f0026005400180a500362f0400b8103272639ac058847506460eac08540178026003400780151782029419281b905c2056a00ac76d0ebe27940ad4013801e029404840118006006c050800d0eda0052007c0030036) (ReplayFast.packedGroup 1 0x9000602941e9801b001a001408c80070002004403e800f01422a4c58b804d0ed64c8c005400f88e2003c03f815a801f03b4040800e8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40348 : (runProg 6 (evenMask 217) (s40348,get4 s40348 0) p40348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6277 := (m.poolC false [10, 54] [12] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h34 h39 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3102 124),(R Z6752 u88 88),(R u1 Z3 1)⟩,⟨Z611,Z4050,Z7546,Z611⟩,⟨(R u124 Z1459 124),(R (R Z5068 u15 15) u79 79),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2310 45),(R Z5774 u100 100),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z163,Z3368,(R Z6880 u128 128),Z163⟩,⟨Z962,(R Z4382 u100 100),Z7773,Z962⟩,⟨(R u16 Z1614 16),(R (R Z5210 u15 15) u79 79),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6080,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z347 u79 79),Z3586,Z7092,(R Z347 u79 79)⟩,⟨Z1148,(R (R Z4778 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1940,(R Z5314 u20 20),Z1940,Z1940⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6369,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z496,Z3767,Z7268,Z496⟩,⟨Z1356,(R (R Z4922 u15 15) u79 79),Z1356,Z1356⟩,⟨(R Z2183 u98 98),Z5479,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u49 Z2907 49),Z6578,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3180,Z6775,(R u65 Z29 65)⟩,⟨Z696,Z4138,Z7616,Z696⟩,⟨(R u93 Z1490 93),(R Z5092 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z5935,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z192 u100 100),Z3451,Z6910,(R Z192 u100 100)⟩,⟨Z1018,Z4548,(R Z7796 u128 128),Z1018⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z5230 u15 15) u79 79),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2513 113),Z6134,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z363,Z3637,Z7142,Z363⟩,⟨(R Z1195 u88 88),Z4804,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1985 39),(R Z5346 u20 20),(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u113 Z2714 113),Z6420,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z522,Z3839,(R Z7332 u88 88),Z522⟩,⟨Z1381,(R Z4941 u20 20),Z1381,Z1381⟩,⟨Z2217,(R Z5550 u100 100),Z2217,Z2217⟩,⟨(R u124 Z2976 124),Z6610,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3237,Z6830,(R u65 Z62 65)⟩,⟨(R u16 Z797 16),(R (R Z4220 u15 15) u79 79),(R Z7658 u88 88),(R u16 Z797 16)⟩,⟨(R u29 Z1506 29),Z5139,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z5994,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3503,(R Z6976 u88 88),Z263⟩,⟨(R u29 Z1062 29),(R (R Z4734 u15 15) u79 79),(R Z7831 u128 128),(R u29 Z1062 29)⟩,⟨(R u34 Z1820 34),(R (R Z5253 u15 15) u79 79),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6198,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3682,Z7179,(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1267 29),Z4844,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,(R (R Z5373 u20 20) u100 100),Z2041,Z2041⟩,⟨(R u120 Z2772 120),(R Z6462 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z563 u79 79),Z3876,Z7368,(R Z563 u79 79)⟩,⟨Z1409,Z4989,Z1409,Z1409⟩,⟨Z2242,Z5633,Z2242,Z2242⟩,⟨Z3018,Z6666,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3321,Z6858,(R u1 Z103 1)⟩,⟨Z922,(R (R Z4276 u20 20) u100 100),(R Z7704 u128 128),Z922⟩,⟨Z1553,Z5185,Z1553,Z1553⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6028 u128 128),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z290,Z3547,Z7025,Z290⟩,⟨Z1114,Z4757,Z1114,Z1114⟩,⟨Z1836,(R (R Z5278 u15 15) u79 79),Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6258,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3729,(R Z7236 u88 88),Z459⟩,⟨Z1323,Z4884,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5438,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2822 120),Z6500,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z579,Z3978,Z7514,Z579⟩,⟨(R u124 Z1443 124),Z5042,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2271 124),(R Z5716 u100 100),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3043,(R Z6719 u88 88),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 (R u29 Z3115 29) 45),Z6757,(R u1 Z12 1)⟩,⟨Z615,Z4070,Z7559,Z615⟩,⟨(R u29 Z1473 29),(R Z5074 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z5801,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3378,(R Z6889 u88 88),(R Z167 u20 20)⟩,⟨Z970,Z4416,Z7777,Z970⟩,⟨(R u16 Z1626 16),(R (R Z5215 u15 15) u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2494 49),Z6094,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3594,(R Z7106 u128 128),(R (R Z351 u79 79) u103 103)⟩,⟨Z1154,(R Z4784 u20 20),Z1154,Z1154⟩,⟨Z1960,(R Z5322 u20 20),Z1960,Z1960⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6374,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z500,Z3794,(R Z7277 u128 128),Z500⟩,⟨Z1360,(R (R Z4926 u15 15) u79 79),Z1360,Z1360⟩,⟨(R Z2187 u98 98),Z5502,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2928 113),Z6586,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3202,Z6798,(R u65 Z34 65)⟩,⟨(R Z720 u80 80),(R (R (R Z4190 u15 15) u20 20) u79 79),Z7625,(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z5097,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z5960,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z218,Z3458,Z6926,Z218⟩,⟨Z1025,(R Z4568 u100 100),Z7803,Z1025⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R (R Z5237 u15 15) u79 79) u100 100),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2517 113),Z6144,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3644,Z7150,(R u16 Z367 16)⟩,⟨(R Z1199 u88 88),Z4817,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1996 39),(R Z5354 u20 20),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2734,Z6428,Z2734,Z2734⟩⟩,⟨⟨(R Z537 u15 15),Z3848,Z7345,(R Z537 u15 15)⟩,⟨Z1391,(R Z4946 u20 20),Z1391,Z1391⟩,⟨Z2223,Z5589,Z2223,Z2223⟩,⟨(R u124 Z2984 124),(R Z6626 u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3261 u128 128),Z6834,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4234 u15 15) u79 79),(R Z7668 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),Z5147,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6002,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z270,Z3528,Z6986,Z270⟩,⟨(R u93 Z1082 93),Z4740,Z7846,(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z5259 u15 15) u79 79),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6206,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3707,Z7184,(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z4852,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u56 56),(R Z5383 u20 20),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2776 120),(R Z6470 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z567,Z3880,(R Z7382 u128 128),Z567⟩,⟨Z1413,(R Z5002 u100 100),Z1413,Z1413⟩,⟨Z2247,Z5654,Z2247,Z2247⟩,⟨(R u124 Z3026 124),Z6678,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,(R Z6862 u128 128),(R u65 Z117 65)⟩,⟨Z926,(R Z4296 u20 20),Z7715,Z926⟩,⟨(R u29 Z1564 29),(R (R (R Z5195 u15 15) u20 20) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2451 16),Z6046,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z295,Z3564,Z7037,Z295⟩,⟨Z1120,Z4763,Z1120,Z1120⟩,⟨(R u45 Z1879 45),(R (R Z5284 u15 15) u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2603 113),Z6266,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z469,Z3737,Z7241,Z469⟩,⟨Z1330,Z4903,Z1330,Z1330⟩,⟨Z2139,Z5449,Z2139,Z2139⟩,⟨(R u120 Z2867 120),Z6508,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z583 16),Z3994,Z7532,(R u16 Z583 16)⟩,⟨Z1447,Z5050,Z1447,Z1447⟩,⟨(R u124 Z2278 124),Z5723,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3081 124),Z6725,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3141 93) 109),Z6761,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4098,Z7597,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1480 29),(R Z5079 u20 20),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),Z5816,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z178,Z3397,Z6895,Z178⟩,⟨Z981,Z4508,Z7782,Z981⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5221 u15 15) u79 79),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6114,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3614,(R Z7111 u88 88),(R u16 Z355 16)⟩,⟨Z1160,(R (R Z4789 u20 20) u100 100),Z1160,Z1160⟩,⟨(R Z1973 u98 98),(R Z5331 u20 20),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6390,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z504,Z3800,(R Z7292 u128 128),Z504⟩,⟨Z1366,(R (R Z4931 u15 15) u79 79),Z1366,Z1366⟩,⟨Z2197,Z5521,Z2197,Z2197⟩,⟨Z2942,Z6594,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3208 u128 128),Z6811,(R u1 Z38 1)⟩,⟨(R u16 Z789 16),(R (R Z4198 u15 15) u79 79),(R Z7636 u88 88),(R u16 Z789 16)⟩,⟨(R u93 Z1498 93),Z5116,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z5968,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,(R Z6959 u88 88),(R u65 Z232 65)⟩,⟨Z1035,Z4656,Z7810,Z1035⟩,⟨(R Z1789 u33 33),(R (R Z5242 u15 15) u79 79),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2523 49),Z6154,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3651,Z7156,(R u16 Z371 16)⟩,⟨Z1209,(R Z4828 u100 100),Z1209,Z1209⟩,⟨(R u39 Z2002 39),(R Z5361 u20 20),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2756 u56 56),Z6442,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z547,Z3856,Z7351,Z547⟩,⟨Z1401,(R Z4956 u100 100),Z1401,Z1401⟩,⟨Z2232,Z5603,Z2232,Z2232⟩,⟨(R u124 Z2988 124),Z6640,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3274,Z6849,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4254 u20 20),(R Z7676 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5152 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6010,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z281,Z3534,Z7003,Z281⟩,⟨Z1096,Z4749,Z1096,Z1096⟩,⟨Z1828,(R (R Z5266 u15 15) u79 79),Z1828,Z1828⟩,⟨Z2575,Z6218,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z420 1),Z3713,Z7206,(R u1 Z420 1)⟩,⟨Z1307,(R Z4859 u100 100),Z1307,Z1307⟩,⟨(R u120 Z2076 120),(R Z5398 u20 20),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2785,(R Z6480 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z571 16),Z3884,(R Z7396 u128 128),(R u16 Z571 16)⟩,⟨Z1425,Z5007,Z1425,Z1425⟩,⟨Z2255,Z5674,Z2255,Z2255⟩,⟨(R u124 Z3031 124),Z6683,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,Z6866,(R u65 Z127 65)⟩,⟨Z932,Z4314,Z7725,Z932⟩,⟨(R u93 Z1581 93),(R (R (R Z5199 u15 15) u20 20) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2455 16),Z6058,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z299,Z3570,Z7060,Z299⟩,⟨Z1138,(R (R Z4769 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u109 Z1905 109),(R (R Z5297 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),Z6274,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3756,(R Z7247 u128 128),Z478⟩,⟨Z1344,Z4910,Z1344,Z1344⟩,⟨(R u34 Z2151 34),Z5459,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6520,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z594,Z4008,(R Z7538 u128 128),Z594⟩,⟨Z1451,(R (R Z5059 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u124 Z2287 124),Z5737,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3088 124),Z6739,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,Z6770,(R u65 Z25 65)⟩,⟨Z671,(R (R Z4122 u15 15) u79 79),(R Z7604 u128 128),Z671⟩,⟨(R u93 Z1486 93),Z5088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5862,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z188,Z3422,(R Z6905 u88 88),Z188⟩,⟨Z985,Z4526,Z7789,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6124 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z359,Z3620,(R Z7127 u128 128),Z359⟩,⟨Z1172,Z4799,Z1172,Z1172⟩,⟨(R u39 Z1978 39),(R Z5341 u20 20),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2682 49),Z6408,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,Z3816,Z7311,Z509⟩,⟨Z1370,(R Z4937 u20 20),Z1370,Z1370⟩,⟨Z2209,(R Z5532 u100 100),Z2209,Z2209⟩,⟨(R Z2968 u60 60),Z6602,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3232,(R Z6821 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u16 Z793 16),(R (R Z4212 u15 15) u79 79),(R Z7653 u88 88),(R u16 Z793 16)⟩,⟨(R u29 Z1502 29),Z5122,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z5982 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3496,(R Z6971 u88 88),Z255⟩,⟨(R Z1040 u88 88),Z4688,(R Z7822 u128 128),(R Z1040 u88 88)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5248 u15 15) u79 79) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6178,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z380,Z3675,Z7165,Z380⟩,⟨(R (R Z1226 u20 20) u56 56),Z4836,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u39 Z2034 39),(R Z5367 u20 20),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2763 120),(R Z6451 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z559 u79 79),Z3868,Z7364,(R Z559 u79 79)⟩,⟨Z1405,Z4974,Z1405,Z1405⟩,⟨Z2238,(R Z5611 u100 100),Z2238,Z2238⟩,⟨Z2997,Z6654,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,Z6854,(R u1 Z99 1)⟩,⟨(R Z907 u20 20),(R Z4261 u20 20),Z7697,(R Z907 u20 20)⟩,⟨(R u93 Z1534 93),Z5172,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6020,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z286,Z3542,Z7013,Z286⟩,⟨Z1107,Z4753,Z1107,Z1107⟩,⟨(R u34 Z1832 34),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2579 49),Z6242,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R Z7230 u88 88),(R u65 Z441 65)⟩,⟨Z1316,(R Z4866 u100 100),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z5422,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2815 120),(R (R Z6489 u88 88) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z575,Z3889,(R Z7503 u88 88),Z575⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5015 u100 100),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),Z5701,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3035 124),Z6713,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z139,Z3355,Z6872,Z139⟩,⟨(R Z957 u20 20),Z4334,Z7769,(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),(R (R (R Z5206 u15 15) u20 20) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u128 128),Z6070,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u39 Z319 39),Z3578,Z7086,(R u39 Z319 39)⟩,⟨(R Z1143 u88 88),(R (R Z4773 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u34 Z1925 34),(R (R Z5305 u15 15) u79 79),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2617 113),(R Z6354 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z488,Z3762,Z7261,Z488⟩,⟨Z1350,Z4916,Z1350,Z1350⟩,⟨Z2159,(R Z5466 u100 100),Z2159,Z2159⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6570,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z601,Z4022,Z7542,Z601⟩,⟨(R u124 Z1455 124),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2302 45),Z5745,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3098 124),Z6743,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u124 Z3103 124) u128 128),Z6753,(R u1 Z5 1)⟩,⟨(R Z612 u80 80),(R (R Z4054 u15 15) u79 79),Z7548,(R Z612 u80 80)⟩,⟨Z1460,(R (R Z5071 u15 15) u79 79),Z1460,Z1460⟩,⟨(R u45 Z2312 45),(R Z5781 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3372,(R Z6882 u128 128),(R Z164 u20 20)⟩,⟨Z967,(R Z4384 u100 100),Z7774,Z967⟩,⟨(R u16 Z1623 16),(R (R Z5211 u15 15) u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6082,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3589,Z7093,(R (R Z348 u79 79) u103 103)⟩,⟨Z1149,(R (R Z4779 u15 15) u79 79),Z1149,Z1149⟩,⟨(R u34 Z1943 34),(R Z5316 u20 20),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6370,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z497,Z3773,Z7269,Z497⟩,⟨Z1357,(R (R Z4923 u15 15) u79 79),Z1357,Z1357⟩,⟨(R Z2184 u98 98),Z5480,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2916,Z6580,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3181,Z6777,(R u65 Z30 65)⟩,⟨Z715,(R Z4150 u100 100),(R Z7617 u128 128),Z715⟩,⟨(R u93 Z1491 93),Z5093,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z5942,Z2329,Z2329⟩⟩,⟨⟨(R Z193 u100 100),Z3452,Z6911,(R Z193 u100 100)⟩,⟨Z1019,Z4552,Z7797,Z1019⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5233 u15 15) u79 79),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2514 113),Z6136,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3639,Z7143,(R u16 Z364 16)⟩,⟨(R Z1196 u88 88),Z4812,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1987 39),(R Z5347 u20 20),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2719 113),Z6422,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z528,Z3842,(R Z7334 u88 88),Z528⟩,⟨Z1382,(R (R Z4942 u20 20) u100 100),Z1382,Z1382⟩,⟨Z2219,Z5567,Z2219,Z2219⟩,⟨Z2978,Z6614,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3258 u128 128),Z6831,(R u65 Z63 65)⟩,⟨(R u16 (R Z802 u15 15) 16),(R (R Z4226 u15 15) u79 79),(R (R Z7659 u88 88) u128 128),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1507 29),Z5141,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z5996,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z267,Z3505,(R Z6977 u88 88),Z267⟩,⟨(R u93 Z1070 93),(R Z4735 u20 20),Z7835,(R u93 Z1070 93)⟩,⟨(R u34 Z1821 34),(R (R Z5256 u15 15) u79 79),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3684,Z7180,(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),Z4847,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R (R Z5375 u20 20) u100 100),Z2043,Z2043⟩,⟨(R u120 Z2773 120),(R Z6464 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z564 u79 79),Z3877,(R Z7369 u128 128),(R Z564 u79 79)⟩,⟨Z1410,Z4990,Z1410,Z1410⟩,⟨Z2243,Z5637,Z2243,Z2243⟩,⟨(R Z3020 u60 60),Z6668,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3323,Z6859,(R u1 Z104 1)⟩,⟨Z923,(R Z4286 u20 20),Z7706,Z923⟩,⟨(R u29 Z1554 29),Z5192,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6030,Z2435,Z2435⟩⟩,⟨⟨Z291,Z3550,(R Z7026 u128 128),Z291⟩,⟨Z1116,(R Z4758 u100 100),Z1116,Z1116⟩,⟨Z1837,(R (R Z5279 u15 15) u79 79),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6260,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z462,Z3732,(R (R Z7237 u88 88) u128 128),Z462⟩,⟨Z1327,Z4887,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5441,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,Z6502,Z2828,Z2828⟩⟩,⟨⟨Z580,(R (R Z3982 u15 15) u79 79),Z7516,Z580⟩,⟨Z1444,Z5045,Z1444,Z1444⟩,⟨Z2272,Z5718,Z2272,Z2272⟩,⟨Z3044,Z6722,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u45 (R u29 Z3121 29) 45),Z6758,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z616 u80 80),Z4080,(R Z7571 u88 88),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5075 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z5802,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z172,Z3382,Z6892,Z172⟩,⟨Z971,Z4418,Z7778,Z971⟩,⟨Z1628,(R (R Z5216 u15 15) u79 79),Z1628,Z1628⟩,⟨(R u49 Z2498 49),(R Z6098 u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3595,(R Z7107 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1155,(R Z4785 u20 20),Z1155,Z1155⟩,⟨Z1966,(R Z5328 u20 20),Z1966,Z1966⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6378,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z501,Z3795,Z7281,Z501⟩,⟨Z1362,(R (R (R Z4927 u15 15) u79 79) u100 100),Z1362,Z1362⟩,⟨(R Z2188 u98 98),Z5510,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z35,(R Z3205 u128 128),Z6799,Z35⟩,⟨(R Z721 u80 80),(R (R (R Z4192 u15 15) u20 20) u79 79),(R Z7629 u128 128),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),Z5100,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z5962,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3470,Z6950,(R u65 Z221 65)⟩,⟨Z1029,Z4598,Z7805,Z1029⟩,⟨Z1765,(R (R Z5238 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6146,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3645,Z7152,(R u16 Z368 16)⟩,⟨Z1200,Z4819,Z1200,Z1200⟩,⟨(R u39 Z1998 39),(R Z5356 u20 20),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2742,Z6430,Z2742,Z2742⟩⟩,⟨⟨Z541,Z3850,Z7346,Z541⟩,⟨Z1394,(R Z4947 u20 20),Z1394,Z1394⟩,⟨Z2224,Z5593,Z2224,Z2224⟩,⟨(R u124 Z2985 124),Z6630,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3263,Z6835,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4236 u15 15) u79 79),(R Z7669 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5148 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6004,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z275,Z3530,(R Z6991 u128 128),Z275⟩,⟨(R u93 Z1083 93),(R Z4741 u100 100),(R Z7848 u128 128),(R u93 Z1083 93)⟩,⟨Z1825,(R (R Z5261 u15 15) u79 79),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6210,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3708,Z7186,(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),Z4854,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2070 120),(R Z5384 u20 20),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2777,(R Z6472 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z568,Z3881,Z7383,Z568⟩,⟨Z1414,Z5003,Z1414,Z1414⟩,⟨Z2249,Z5656,Z2249,Z2249⟩,⟨(R u124 Z3028 124),Z6680,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z6863,(R u65 Z118 65)⟩,⟨Z927,(R Z4306 u20 20),Z7716,Z927⟩,⟨(R u29 Z1566 29),(R (R (R Z5196 u15 15) u20 20) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2452,Z6050,Z2452,Z2452⟩⟩,⟨⟨Z296,Z3566,Z7039,Z296⟩,⟨Z1127,Z4766,Z1127,Z1127⟩,⟨(R u45 Z1880 45),(R (R Z5292 u15 15) u79 79),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2604 113),Z6268,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3738,Z7242,Z471⟩,⟨Z1335,(R (R Z4904 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u34 Z2144 34),(R Z5454 u100 100),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u120 Z2869 120),Z6510,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z584 16),Z3996,Z7533,(R u16 Z584 16)⟩,⟨(R u124 Z1448 124),Z5056,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2280 124),Z5724,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3082 124),Z6726,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3147 93) 109),Z6762,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4100,Z7598,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5081 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z5838,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z179,Z3399,Z6896,Z179⟩,⟨Z982,(R Z4514 u100 100),Z7784,Z982⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5222 u15 15) u79 79),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2506 113),Z6118,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3615,(R Z7114 u88 88),Z356⟩,⟨Z1164,(R Z4790 u20 20),Z1164,Z1164⟩,⟨Z1974,(R Z5335 u20 20),Z1974,Z1974⟩,⟨(R u120 Z2667 120),(R Z6398 u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z506,Z3808,Z7307,Z506⟩,⟨Z1367,(R (R Z4932 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2198,Z5526,Z2198,Z2198⟩,⟨Z2946,Z6596,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3209,(R Z6817 u128 128),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u16 Z790 16),(R (R Z4202 u15 15) u79 79),(R Z7638 u88 88),(R u16 Z790 16)⟩,⟨(R u93 Z1499 93),(R Z5117 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3491,Z6962,(R u65 Z233 65)⟩,⟨(R Z1036 u88 88),Z4668,Z7818,(R Z1036 u88 88)⟩,⟨Z1811,(R (R Z5245 u15 15) u79 79),Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z6156,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z372,Z3671,(R Z7157 u128 128),Z372⟩,⟨Z1215,Z4829,Z1215,Z1215⟩,⟨Z2030,(R (R Z5363 u20 20) u100 100),Z2030,Z2030⟩,⟨(R Z2757 u56 56),Z6444,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z548,Z3857,(R Z7352 u128 128),Z548⟩,⟨Z1402,Z4957,Z1402,Z1402⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨Z2989,Z6648,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3280,Z6850,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4256 u20 20),(R Z7680 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5158,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z6012,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z282,Z3536,Z7004,Z282⟩,⟨Z1098,Z4750,Z1098,Z1098⟩,⟨(R u34 Z1829 34),(R (R Z5267 u15 15) u79 79),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2576 49),Z6222,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3715,Z7207,(R u1 Z421 1)⟩,⟨Z1309,(R Z4861 u100 100),Z1309,Z1309⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5403 u20 20),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2787,(R Z6482 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z572 16),Z3885,Z7492,(R u16 Z572 16)⟩,⟨(R Z1434 u20 20),Z5010,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2257,Z5675,Z2257,Z2257⟩,⟨(R u124 Z3032 124),Z6684,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,Z6867,(R u65 Z128 65)⟩,⟨Z933,Z4316,(R Z7726 u128 128),Z933⟩,⟨(R u93 Z1583 93),(R (R (R Z5201 u15 15) u20 20) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2456,Z6060,Z2456,Z2456⟩⟩,⟨⟨Z300,Z3572,Z7082,Z300⟩,⟨Z1139,(R (R Z4770 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R (R Z5298 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z6277,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z481,Z3758,Z7257,Z481⟩,⟨Z1347,(R Z4911 u100 100),Z1347,Z1347⟩,⟨Z2152,Z5462,Z2152,Z2152⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6524,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z595,(R Z4010 u100 100),Z7539,Z595⟩,⟨(R u124 Z1452 124),(R (R Z5060 u15 15) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2290 u100 100),Z5738,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3092 124),Z6740,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3169,Z6771,(R u65 Z26 65)⟩,⟨(R u16 Z682 16),(R (R Z4124 u15 15) u79 79),(R Z7611 u128 128),(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),Z5089,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5868,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z189 u100 100),Z3427,Z6906,(R Z189 u100 100)⟩,⟨Z986,Z4528,(R Z7790 u128 128),Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5226 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6126,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z360,Z3632,Z7137,Z360⟩,⟨Z1187,Z4800,Z1187,Z1187⟩,⟨(R u39 Z1980 39),(R (R Z5342 u20 20) u100 100),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2705,Z6414,Z2705,Z2705⟩⟩,⟨⟨Z510,Z3817,Z7312,Z510⟩,⟨Z1374,(R Z4938 u20 20),Z1374,Z1374⟩,⟨Z2210,Z5537,Z2210,Z2210⟩,⟨(R Z2970 u60 60),Z6604,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3233,(R Z6822 u88 88),(R u1 Z43 1)⟩,⟨(R u16 Z794 16),(R (R (R Z4214 u15 15) u79 79) u100 100),(R Z7654 u88 88),(R u16 Z794 16)⟩,⟨(R u29 Z1503 29),Z5129,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z5984 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z256,Z3498,(R Z6973 u88 88),Z256⟩,⟨(R Z1041 u88 88),Z4692,Z7825,(R Z1041 u88 88)⟩,⟨(R Z1815 u100 100),(R (R Z5249 u15 15) u79 79),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),Z6182,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z383,Z3677,(R Z7169 u128 128),Z383⟩,⟨(R (R Z1227 u20 20) u56 56),Z4837,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u39 Z2035 39),(R Z5368 u20 20),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2764 120),(R Z6452 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z560 u79 79),Z3873,Z7365,(R Z560 u79 79)⟩,⟨Z1406,Z4980,Z1406,Z1406⟩,⟨Z2239,(R Z5612 u100 100),Z2239,Z2239⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R Z6855 u128 128),(R u1 Z100 1)⟩,⟨Z908,(R Z4262 u20 20),Z7698,Z908⟩,⟨(R u93 Z1535 93),Z5173,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6022,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z287,Z3543,Z7016,Z287⟩,⟨Z1108,Z4754,Z1108,Z1108⟩,⟨(R u34 Z1833 34),(R (R (R Z5272 u15 15) u79 79) u100 100),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2586 49),(R Z6246 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R Z7231 u88 88),(R u65 Z446 65)⟩,⟨Z1319,Z4869,Z1319,Z1319⟩,⟨(R u109 Z2115 109),Z5432,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2817 120),(R (R Z6490 u88 88) u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3892,(R Z7504 u88 88),(R u16 Z576 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5016 u100 100),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),(R Z5710 u100 100),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3037,Z6714,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z141,Z3357,(R Z6873 u128 128),Z141⟩,⟨(R Z958 u20 20),Z4336,Z7770,(R Z958 u20 20)⟩,⟨(R Z1604 u79 79),(R (R (R Z5207 u15 15) u20 20) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2483 u80 80),Z6074,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z321 u15 15),Z3581,Z7087,(R Z321 u15 15)⟩,⟨(R Z1144 u88 88),(R (R (R Z4774 u15 15) u79 79) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u34 Z1931 34),(R (R Z5306 u15 15) u79 79),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2626,Z6358,Z2626,Z2626⟩⟩,⟨⟨Z489,Z3763,Z7262,Z489⟩,⟨Z1353,Z4919,Z1353,Z1353⟩,⟨Z2166,(R Z5468 u100 100),Z2166,Z2166⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6572,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z605,Z4024,Z7543,Z605⟩,⟨Z1456,(R (R Z5064 u15 15) u79 79),Z1456,Z1456⟩,⟨(R u45 Z2305 45),Z5746,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6747 u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u124 Z3104 124) u128 128),Z6755,(R u1 Z6 1)⟩,⟨(R Z613 u80 80),(R (R Z4056 u15 15) u79 79),Z7550,(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5072 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R Z5782 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3373,Z6887,(R Z165 u20 20)⟩,⟨Z968,Z4386,(R Z7775 u128 128),Z968⟩,⟨Z1624,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1624,Z1624⟩,⟨(R u49 Z2490 49),Z6086,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3591,(R Z7094 u128 128),(R Z349 u103 103)⟩,⟨Z1151,(R (R Z4782 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1948,(R (R Z5317 u20 20) u100 100),Z1948,Z1948⟩,⟨(R (R Z2652 u20 20) u60 60),Z6371,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z498,Z3774,(R Z7271 u128 128),Z498⟩,⟨Z1358,(R (R Z4924 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2185,Z5489,Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6582,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3182,(R Z6778 u128 128),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),Z4162,Z7618,(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z5095,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z5954,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3455,(R Z6920 u88 88),Z194⟩,⟨Z1023,(R Z4553 u100 100),Z7801,Z1023⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5235 u15 15) u79 79),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2515 113),Z6138,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z365,Z3641,(R Z7144 u128 128),Z365⟩,⟨(R Z1197 u88 88),Z4815,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1989 39),(R Z5352 u20 20),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2720 113),Z6424,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z534 u15 15),Z3843,(R Z7336 u88 88),(R Z534 u15 15)⟩,⟨Z1383,(R Z4943 u20 20),Z1383,Z1383⟩,⟨Z2220,Z5579,Z2220,Z2220⟩,⟨Z2979,Z6616,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3259 u128 128),Z6832,(R u65 Z64 65)⟩,⟨(R u16 Z803 16),(R (R Z4228 u15 15) u79 79),(R Z7661 u88 88),(R u16 Z803 16)⟩,⟨(R u29 Z1508 29),Z5143,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z5998,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z268,Z3506,(R (R Z6981 u88 88) u128 128),Z268⟩,⟨(R u93 Z1076 93),Z4736,(R Z7842 u128 128),(R u93 Z1076 93)⟩,⟨(R u34 Z1822 34),(R (R Z5257 u15 15) u79 79),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2550 113),Z6202,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3688,Z7181,(R Z402 u88 88)⟩,⟨(R u93 Z1286 93),(R Z4849 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R (R Z5376 u20 20) u100 100),Z2045,Z2045⟩,⟨(R u120 Z2774 120),(R Z6466 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z565,Z3878,Z7371,Z565⟩,⟨Z1411,(R Z4992 u100 100),Z1411,Z1411⟩,⟨Z2244,Z5646,Z2244,Z2244⟩,⟨(R Z3021 u60 60),(R Z6672 u128 128),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,Z6860,(R u65 Z115 65)⟩,⟨Z924,(R Z4288 u20 20),(R Z7711 u128 128),Z924⟩,⟨(R u29 Z1555 29),(R (R (R Z5193 u15 15) u20 20) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2442 16),Z6034,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z293,Z3551,Z7029,Z293⟩,⟨Z1117,Z4759,Z1117,Z1117⟩,⟨Z1838,(R (R Z5280 u15 15) u79 79),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6262,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,Z3733,Z7239,Z465⟩,⟨Z1328,Z4896,Z1328,Z1328⟩,⟨Z2133,Z5443,Z2133,Z2133⟩,⟨Z2831,Z6504,Z2831,Z2831⟩⟩,⟨⟨Z581,(R (R Z3984 u15 15) u79 79),(R Z7521 u128 128),Z581⟩,⟨Z1445,Z5046,Z1445,Z1445⟩,⟨(R u124 Z2274 124),Z5719,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3051,Z6723,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3124 29) 45),Z6759,(R u65 Z19 65)⟩,⟨(R Z617 u80 80),(R Z4082 u100 100),(R (R Z7577 u88 88) u128 128),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5077 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5809,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z173,Z3385,Z6893,Z173⟩,⟨Z979,Z4426,Z7780,Z979⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5217 u15 15) u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2499 49),Z6106,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z353,Z3596,(R Z7109 u88 88),Z353⟩,⟨Z1156,(R Z4787 u20 20),Z1156,Z1156⟩,⟨(R Z1971 u98 98),(R Z5329 u20 20),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2661 120),Z6382,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z502,Z3797,(R Z7282 u128 128),Z502⟩,⟨Z1363,(R (R Z4928 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2189,(R Z5511 u100 100),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6590,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3206 u128 128),Z6809,(R u1 Z36 1)⟩,⟨Z722,(R (R Z4194 u15 15) u79 79),(R Z7634 u88 88),Z722⟩,⟨(R u93 Z1496 93),Z5101,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z5964,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3471,Z6951,(R u65 Z226 65)⟩,⟨Z1030,Z4618,Z7806,Z1030⟩,⟨(R u39 Z1770 39),(R (R Z5240 u15 15) u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2521 113),Z6148,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z369,Z3647,Z7154,Z369⟩,⟨Z1203,Z4820,Z1203,Z1203⟩,⟨(R u39 Z1999 39),(R Z5357 u20 20),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2754,Z6434,Z2754,Z2754⟩⟩,⟨⟨Z542,Z3854,Z7347,Z542⟩,⟨Z1395,(R Z4950 u20 20),Z1395,Z1395⟩,⟨Z2225,Z5599,Z2225,Z2225⟩,⟨(R u124 Z2986 124),Z6632,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3267,(R Z6838 u128 128),(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4246 u15 15) u79 79),(R Z7671 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5150 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6006,Z2382,Z2382⟩⟩,⟨⟨Z276,Z3531,Z7001,Z276⟩,⟨Z1091,Z4744,Z1091,Z1091⟩,⟨Z1826,(R (R Z5262 u15 15) u79 79),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6212,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z3710,(R Z7187 u128 128),Z406⟩,⟨(R u93 Z1299 93),Z4857,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2071,(R Z5385 u20 20),Z2071,Z2071⟩,⟨Z2778,(R Z6474 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z569,Z3882,Z7386,Z569⟩,⟨Z1416,Z5005,Z1416,Z1416⟩,⟨Z2251,Z5658,Z2251,Z2251⟩,⟨(R u124 Z3029 124),Z6681,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3335,Z6864,(R u65 Z125 65)⟩,⟨Z930,(R Z4308 u20 20),(R Z7717 u128 128),Z930⟩,⟨(R u29 Z1568 29),(R (R (R Z5197 u15 15) u20 20) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2453 16),(R Z6054 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z297,Z3568,Z7054,Z297⟩,⟨Z1128,Z4767,Z1128,Z1128⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5293 u15 15) u79 79),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2605 113),Z6270,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3739,Z7243,Z472⟩,⟨Z1341,Z4906,Z1341,Z1341⟩,⟨(R u34 Z2145 34),Z5457,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u120 Z2872 120),Z6512,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z585,Z3998,Z7536,Z585⟩,⟨(R u124 Z1449 124),(R (R (R Z5057 u15 15) u20 20) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2281,Z5732,Z2281,Z2281⟩,⟨(R u124 Z3086 124),Z6734,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3150 93) 109),(R Z6763 u128 128),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4116,Z7599,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5083 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z5845,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z181,Z3413,Z6897,Z181⟩,⟨Z983,(R Z4516 u100 100),Z7785,Z983⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5223 u15 15) u79 79),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2507 113),Z6120,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3617,(R (R Z7117 u88 88) u128 128),Z357⟩,⟨Z1167,(R Z4792 u20 20),Z1167,Z1167⟩,⟨(R Z1975 u98 98),(R Z5339 u20 20),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u124 Z2669 124),(R Z6402 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z507,Z3811,(R Z7308 u88 88),Z507⟩,⟨Z1368,(R (R Z4935 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2199,Z5527,Z2199,Z2199⟩,⟨Z2965,(R Z6598 u128 128),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3211,(R Z6818 u88 88),(R u1 Z40 1)⟩,⟨(R u16 Z791 16),(R (R Z4206 u15 15) u79 79),(R (R Z7642 u88 88) u128 128),(R u16 Z791 16)⟩,⟨Z1500,Z5118,Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z5978,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3493,Z6965,Z244⟩,⟨(R Z1037 u88 88),Z4672,Z7819,(R Z1037 u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5246 u15 15) u79 79),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6164,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3672,Z7158,(R u16 Z373 16)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4831,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u39 Z2031 39),(R Z5364 u20 20),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2760 u56 56),(R Z6446 u128 128),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z554,Z3861,Z7362,Z554⟩,⟨Z1403,Z4968,Z1403,Z1403⟩,⟨Z2236,(R Z5608 u100 100),Z2236,Z2236⟩,⟨Z2990,(R Z6650 u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3289 u56 56) u60 60),Z6851,(R u1 Z91 1)⟩,⟨Z883,(R Z4258 u20 20),(R (R Z7681 u88 88) u128 128),Z883⟩,⟨(R u93 Z1532 93),Z5160,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6014,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z284,Z3538,Z7007,Z284⟩,⟨Z1102,(R (R Z4751 u15 15) u79 79),Z1102,Z1102⟩,⟨(R u34 Z1830 34),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2577 49),Z6238,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R Z7227 u88 88),(R u65 Z434 65)⟩,⟨Z1310,(R Z4862 u100 100),Z1310,Z1310⟩,⟨Z2083,(R Z5411 u20 20),Z2083,Z2083⟩,⟨(R u39 Z2801 39),(R Z6484 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z573,Z3886,Z7493,Z573⟩,⟨(R (R Z1435 u20 20) u60 60),Z5011,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2260,Z5687,Z2260,Z2260⟩,⟨(R u124 Z3033 124),Z6690,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3352,(R Z6868 u128 128),(R u65 Z129 65)⟩,⟨Z934,Z4328,(R Z7729 u128 128),Z934⟩,⟨(R u93 Z1590 93),(R (R (R Z5202 u15 15) u20 20) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2466,Z6066,Z2466,Z2466⟩⟩,⟨⟨(R u39 Z310 39),Z3574,(R Z7083 u88 88),(R u39 Z310 39)⟩,⟨Z1140,(R (R Z4771 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R (R Z5301 u15 15) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z6280,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z483,Z3759,Z7258,Z483⟩,⟨Z1348,Z4912,Z1348,Z1348⟩,⟨(R u34 Z2154 34),Z5463,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6529 u128 128),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z599,(R Z4012 u100 100),Z7540,Z599⟩,⟨Z1453,(R (R Z5061 u15 15) u79 79),Z1453,Z1453⟩,⟨(R u45 Z2299 45),Z5741,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),Z6741,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3173,Z6772,(R u65 Z27 65)⟩,⟨(R u16 Z685 16),Z4134,Z7612,(R u16 Z685 16)⟩,⟨(R u93 Z1488 93),Z5090,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5886,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z190 u100 100),Z3428,Z6908,(R Z190 u100 100)⟩,⟨Z988,Z4532,(R Z7793 u128 128),Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5228 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6128,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3633,Z7138,(R u16 Z361 16)⟩,⟨Z1192,Z4802,Z1192,Z1192⟩,⟨(R u39 Z1983 39),(R Z5343 u20 20),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z511,Z3823,Z7314,Z511⟩,⟨Z1377,(R Z4939 u20 20),Z1377,Z1377⟩,⟨Z2211,Z5541,Z2211,Z2211⟩,⟨(R u124 Z2973 124),Z6606,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3234,(R Z6823 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u16 Z795 16),(R (R (R Z4216 u15 15) u79 79) u100 100),(R Z7655 u88 88),(R u16 Z795 16)⟩,⟨(R u29 Z1504 29),Z5133,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z5986,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z261,Z3500,(R Z6974 u88 88),Z261⟩,⟨Z1042,Z4732,(R Z7826 u128 128),Z1042⟩,⟨(R Z1817 u103 103),(R (R Z5251 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6186 u88 88),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z386,Z3679,(R Z7176 u88 88),Z386⟩,⟨Z1254,Z4840,Z1254,Z1254⟩,⟨(R u39 Z2037 39),(R Z5371 u20 20),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2769,(R Z6458 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z561 u79 79),Z3874,Z7366,(R Z561 u79 79)⟩,⟨Z1407,(R Z4981 u100 100),Z1407,Z1407⟩,⟨Z2240,Z5618,Z2240,Z2240⟩,⟨Z3011,Z6660,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,Z6856,(R u1 Z101 1)⟩,⟨Z920,(R Z4272 u20 20),Z7699,Z920⟩,⟨(R u93 Z1536 93),Z5181,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2411 109),Z6024,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z288,Z3545,Z7020,Z288⟩,⟨Z1109,Z4755,Z1109,Z1109⟩,⟨(R u34 Z1834 34),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2587 49),(R Z6248 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3725,(R Z7232 u88 88),(R u65 Z447 65)⟩,⟨Z1321,Z4874,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z5434,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2818 120),(R (R Z6492 u88 88) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z577 16),Z3974,(R Z7506 u88 88),(R u16 Z577 16)⟩,⟨Z1440,Z5022,Z1440,Z1440⟩,⟨(R Z2268 u60 60),(R Z5711 u100 100),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3038,Z6715,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z159,Z3359,Z6876,Z159⟩,⟨(R Z959 u20 20),Z4378,Z7771,(R Z959 u20 20)⟩,⟨Z1606,(R (R Z5208 u15 15) u79 79),Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u128 128),Z6076,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z329,Z3582,Z7088,Z329⟩,⟨(R Z1145 u88 88),(R (R Z4775 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u34 Z1936 34),(R (R Z5312 u15 15) u79 79),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2628,Z6366,Z2628,Z2628⟩⟩,⟨⟨Z491,Z3764,Z7263,Z491⟩,⟨Z1354,Z4920,Z1354,Z1354⟩,⟨Z2175,Z5474,Z2175,Z2175⟩,⟨Z2893,Z6574,Z2893,Z2893⟩⟩,⟨⟨Z606,Z4025,Z7544,Z606⟩,⟨(R u124 Z1457 124),(R (R Z5066 u15 15) u79 79),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),Z5752,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6748,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,Z6756,(R u1 Z8 1)⟩,⟨(R Z614 u80 80),(R Z4058 u20 20),(R Z7551 u128 128),(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5073 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z5800,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3375,Z6888,(R Z166 u20 20)⟩,⟨Z969,Z4388,Z7776,Z969⟩,⟨(R u16 Z1625 16),(R (R Z5213 u15 15) u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2492 49),Z6090,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3593,Z7100,(R (R Z350 u79 79) u103 103)⟩,⟨Z1153,(R (R Z4783 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1954,(R Z5318 u20 20),Z1954,Z1954⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6372,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z499,Z3793,Z7272,Z499⟩,⟨Z1359,(R (R Z4925 u15 15) u79 79),Z1359,Z1359⟩,⟨(R Z2186 u98 98),Z5494,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2927 113),Z6584,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3183,Z6797,(R u65 Z32 65)⟩,⟨(R Z719 u80 80),Z4182,Z7621,(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5096,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5958,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3456,Z6923,(R u1 Z195 1)⟩,⟨Z1024,(R Z4556 u100 100),(R Z7802 u128 128),Z1024⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5236 u15 15) u79 79),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2516 113),Z6142,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3642,Z7145,Z366⟩,⟨(R Z1198 u88 88),(R Z4816 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1994 39),(R (R Z5353 u20 20) u100 100),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2731,Z6426,Z2731,Z2731⟩⟩,⟨⟨Z536,Z3847,Z7344,Z536⟩,⟨Z1388,(R Z4945 u20 20),Z1388,Z1388⟩,⟨Z2222,Z5580,Z2222,Z2222⟩,⟨(R u124 Z2983 124),(R Z6625 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3260 u128 128),Z6833,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4230 u15 15) u79 79),(R Z7667 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5146,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6000,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z269,Z3527,Z6983,Z269⟩,⟨(R u93 Z1077 93),Z4738,Z7844,(R u93 Z1077 93)⟩,⟨Z1823,(R (R (R Z5258 u15 15) u79 79) u100 100),Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6204,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3691,Z7182,(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z4850,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R (R Z5377 u20 20) u100 100),Z2048,Z2048⟩,⟨(R u120 Z2775 120),(R Z6468 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z566 16),Z3879,(R Z7376 u128 128),(R u16 Z566 16)⟩,⟨Z1412,Z4997,Z1412,Z1412⟩,⟨Z2246,(R Z5653 u100 100),Z2246,Z2246⟩,⟨(R Z3023 u60 60),Z6674,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,Z6861,(R u65 Z116 65)⟩,⟨Z925,(R Z4292 u20 20),Z7712,Z925⟩,⟨(R u29 Z1557 29),(R (R (R Z5194 u15 15) u20 20) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2444 16),Z6038,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z294,Z3563,(R Z7030 u128 128),Z294⟩,⟨Z1119,Z4761,Z1119,Z1119⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5283 u15 15) u79 79),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2602 113),Z6264,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z466,Z3735,Z7240,Z466⟩,⟨Z1329,Z4897,Z1329,Z1329⟩,⟨Z2136,Z5445,Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z6506,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z582 16),(R Z3986 u20 20),Z7531,(R u16 Z582 16)⟩,⟨(R u124 Z1446 124),Z5049,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2275,Z5720,Z2275,Z2275⟩,⟨(R u124 Z3080 124),Z6724,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3125 29) 45),Z6760,(R u65 Z20 65)⟩,⟨Z618,Z4086,(R Z7587 u128 128),Z618⟩,⟨(R u29 Z1478 29),(R (R Z5078 u20 20) u100 100),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2318 109),Z5810,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z175,Z3392,Z6894,Z175⟩,⟨Z980,Z4464,(R Z7781 u128 128),Z980⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5220 u15 15) u79 79),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2503 49),Z6108,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z354,Z3613,(R Z7110 u88 88),Z354⟩,⟨Z1158,(R Z4788 u20 20),Z1158,Z1158⟩,⟨(R Z1972 u98 98),(R (R Z5330 u20 20) u100 100),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u124 Z2663 124),Z6386,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z503,Z3799,Z7285,Z503⟩,⟨Z1364,(R (R Z4930 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2191,Z5516,Z2191,Z2191⟩,⟨(R u113 Z2939 113),Z6592,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3207 u128 128),Z6810,(R u1 Z37 1)⟩,⟨(R u16 Z788 16),(R (R Z4196 u15 15) u79 79),(R Z7635 u88 88),(R u16 Z788 16)⟩,⟨(R u93 Z1497 93),Z5104,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z5966,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3488,Z6953,(R u65 Z227 65)⟩,⟨Z1031,Z4652,(R Z7807 u128 128),Z1031⟩,⟨(R u39 Z1772 39),(R (R Z5241 u15 15) u79 79),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨Z2522,Z6150,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z370 16),Z3649,Z7155,(R u16 Z370 16)⟩,⟨Z1204,Z4826,Z1204,Z1204⟩,⟨(R u39 Z2001 39),(R Z5358 u20 20),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2755 u56 56),Z6436,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z546,Z3855,Z7349,Z546⟩,⟨Z1396,Z4955,Z1396,Z1396⟩,⟨Z2229,Z5601,Z2229,Z2229⟩,⟨(R u124 Z2987 124),Z6634,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z88,Z3268,Z6848,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4250 u15 15) u79 79),(R (R Z7672 u88 88) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5151 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z6008,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z277,Z3533,Z7002,Z277⟩,⟨Z1095,Z4746,Z1095,Z1095⟩,⟨Z1827,(R (R Z5263 u15 15) u79 79),Z1827,Z1827⟩,⟨(R Z2574 u98 98),Z6214,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u1 Z408 1),Z3712,Z7204,(R u1 Z408 1)⟩,⟨Z1304,Z4858,Z1304,Z1304⟩,⟨(R u120 Z2072 120),(R Z5389 u20 20),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2780,(R Z6478 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z570 16),Z3883,Z7390,(R u16 Z570 16)⟩,⟨Z1419,Z5006,Z1419,Z1419⟩,⟨Z2253,Z5661,Z2253,Z2253⟩,⟨(R u124 Z3030 124),Z6682,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,Z6865,(R u65 Z126 65)⟩,⟨Z931,(R Z4312 u20 20),Z7721,Z931⟩,⟨(R u93 Z1580 93),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2454 16),(R Z6056 u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z298,Z3569,Z7057,Z298⟩,⟨Z1131,(R (R (R Z4768 u15 15) u20 20) u79 79),Z1131,Z1131⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5296 u15 15) u79 79),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2612 113),Z6272,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3741,Z7246,Z475⟩,⟨Z1343,Z4907,Z1343,Z1343⟩,⟨(R u34 Z2150 34),Z5458,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u120 Z2878 120),Z6514,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z593,Z4006,Z7537,Z593⟩,⟨Z1450,(R (R Z5058 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u124 Z2284 124),Z5733,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3087 124),(R Z6736 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3151 93) 109),Z6768,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4120,Z7603,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5087 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5846,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z184,Z3417,Z6901,Z184⟩,⟨Z984,Z4520,(R Z7786 u128 128),Z984⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5224 u15 15) u79 79),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6122 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3619,Z7119,(R u16 Z358 16)⟩,⟨Z1170,(R Z4798 u20 20),Z1170,Z1170⟩,⟨(R Z1976 u98 98),(R Z5340 u20 20),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6406,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z508,Z3813,Z7309,Z508⟩,⟨Z1369,(R (R Z4936 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2206,Z5531,Z2206,Z2206⟩,⟨(R Z2967 u60 60),(R Z6600 u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3216,(R Z6820 u88 88),(R u1 Z41 1)⟩,⟨(R u16 Z792 16),(R (R Z4210 u15 15) u79 79),(R Z7652 u88 88),(R u16 Z792 16)⟩,⟨(R u29 Z1501 29),Z5121,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z5980,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z247,Z3495,Z6966,Z247⟩,⟨(R Z1038 u88 88),Z4676,Z7821,(R Z1038 u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5247 u15 15) u79 79),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),Z6170,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z376,Z3674,Z7161,Z376⟩,⟨(R (R Z1224 u20 20) u56 56),Z4833,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z2032 39),(R Z5366 u20 20),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2762 120),(R Z6450 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z558,Z3866,Z7363,Z558⟩,⟨Z1404,(R Z4969 u100 100),Z1404,Z1404⟩,⟨Z2237,(R Z5610 u100 100),Z2237,Z2237⟩,⟨Z2991,(R Z6652 u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3290 u56 56) u60 60),Z6853,(R u1 Z92 1)⟩,⟨(R Z906 u20 20),(R Z4260 u20 20),(R (R Z7684 u88 88) u128 128),(R Z906 u20 20)⟩,⟨(R u93 Z1533 93),Z5163,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z6016,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z285,Z3540,(R Z7008 u128 128),Z285⟩,⟨Z1106,(R Z4752 u20 20),Z1106,Z1106⟩,⟨(R u34 Z1831 34),(R (R (R Z5270 u15 15) u79 79) u100 100),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2578 49),Z6240,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R Z7229 u88 88),(R u65 Z440 65)⟩,⟨Z1315,(R Z4863 u100 100),Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R Z5421 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2807 39),(R Z6486 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z574,Z3887,Z7495,Z574⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5014 u100 100),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2263 u60 60),Z5688,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3034 124),Z6696,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z6869,(R u65 Z130 65)⟩,⟨Z936,(R Z4332 u100 100),(R Z7731 u128 128),Z936⟩,⟨(R u93 Z1592 93),(R (R (R Z5203 u15 15) u20 20) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2472,Z6068,Z2472,Z2472⟩⟩,⟨⟨(R u39 Z316 39),Z3575,Z7084,(R u39 Z316 39)⟩,⟨(R Z1142 u88 88),(R (R Z4772 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,(R (R Z5302 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z486,Z3761,Z7259,Z486⟩,⟨Z1349,Z4915,Z1349,Z1349⟩,⟨(R u34 Z2156 34),(R Z5464 u100 100),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6530 u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z600,Z4016,Z7541,Z600⟩,⟨(R u124 Z1454 124),(R (R Z5062 u15 15) u79 79),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2301 45),Z5742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3094 124),Z6742,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3179,Z6773,(R u65 Z28 65)⟩,⟨(R u16 Z686 16),Z4136,Z7614,(R u16 Z686 16)⟩,⟨(R u93 Z1489 93),Z5091,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z5931,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z191 u100 100),Z3430,Z6909,(R Z191 u100 100)⟩,⟨Z1017,Z4546,(R Z7795 u128 128),Z1017⟩,⟨(R u34 Z1723 34),(R (R Z5229 u15 15) u79 79),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2512 113),Z6133,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3635,Z7139,(R u16 Z362 16)⟩,⟨Z1193,(R Z4803 u100 100),Z1193,Z1193⟩,⟨(R u39 Z1984 39),(R Z5345 u20 20),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2713 113),Z6418,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3830,(R Z7319 u128 128),Z512⟩,⟨Z1380,(R Z4940 u20 20),Z1380,Z1380⟩,⟨Z2212,(R Z5549 u100 100),Z2212,Z2212⟩,⟨(R u124 Z2975 124),Z6608,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3235,(R (R Z6828 u88 88) u128 128),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u16 Z796 16),(R (R Z4218 u15 15) u79 79),(R Z7657 u88 88),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),(R Z5138 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z5988,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z262,Z3501,(R Z6975 u88 88),Z262⟩,⟨(R u29 Z1044 29),Z4733,(R Z7829 u128 128),(R u29 Z1044 29)⟩,⟨(R u34 Z1819 34),(R (R Z5252 u15 15) u79 79),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2531 49),(R Z6188 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z392,Z3680,Z7177,Z392⟩,⟨(R u29 Z1255 29),Z4842,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2039 39),(R Z5372 u20 20),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2771 120),(R Z6460 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z562,Z3875,Z7367,Z562⟩,⟨Z1408,Z4986,Z1408,Z1408⟩,⟨Z2241,Z5632,Z2241,Z2241⟩,⟨Z3015,Z6664,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3320,Z6857,(R u1 Z102 1)⟩,⟨Z921,(R (R Z4274 u20 20) u100 100),Z7703,Z921⟩,⟨Z1552,Z5182,Z1552,Z1552⟩,⟨(R u109 Z2420 109),(R Z6026 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z289,Z3546,Z7022,Z289⟩,⟨Z1111,Z4756,Z1111,Z1111⟩,⟨Z1835,(R (R (R Z5276 u15 15) u79 79) u100 100),Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z6252,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3726,(R Z7234 u88 88),Z455⟩,⟨Z1322,Z4875,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z5436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2820 120),Z6498,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z578 16),Z3976,Z7513,(R u16 Z578 16)⟩,⟨Z1442,Z5037,Z1442,Z1442⟩,⟨Z2269,(R Z5712 u100 100),Z2269,Z2269⟩,⟨Z3042,Z6718,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3366,(R Z6877 u128 128),(R Z162 u20 20)⟩,⟨(R Z960 u20 20),Z4380,Z7772,(R Z960 u20 20)⟩,⟨(R u16 Z1612 16),(R (R Z5209 u15 15) u79 79),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6078,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z332,Z3585,Z7089,Z332⟩,⟨(R Z1147 u88 88),(R (R Z4777 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u34 Z1937 34),(R Z5313 u20 20),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6368,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z492,Z3765,Z7266,Z492⟩,⟨Z1355,(R (R (R Z4921 u15 15) u20 20) u79 79),Z1355,Z1355⟩,⟨Z2178,Z5476,Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z6576,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z607,Z4028,(R Z7545 u128 128),Z607⟩,⟨(R u124 Z1458 124),(R (R Z5067 u15 15) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),(R Z5769 u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6750,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40348 ok40348)
