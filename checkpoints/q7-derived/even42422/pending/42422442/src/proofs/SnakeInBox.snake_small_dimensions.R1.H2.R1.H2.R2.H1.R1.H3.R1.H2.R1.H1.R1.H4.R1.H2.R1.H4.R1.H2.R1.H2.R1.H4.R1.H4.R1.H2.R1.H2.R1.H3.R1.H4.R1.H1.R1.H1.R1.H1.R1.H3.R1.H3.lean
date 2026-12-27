import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s25498 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080976068271767587) (lf 90117) (lf 90117)) (node (lf 12282405043) (lf 918829986730311726) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1062934734277804054) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 972867685371740196) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9597722763) (lf 963870381587218456) (lf 9597722763) (lf 9597722763)) (node (lf 1548467) (lf 9298122883533751631926) (lf 1548467) (lf 1548467)) (node (lf 6510338137) (lf 138005219033156) (lf 6510338137) (lf 6510338137)) (lf 3375385)) (node (node (lf 118209782145159) (lf 12214255644) (lf 118209782145159) (lf 118209782145159)) (node (lf 127007083520135) (lf 139652204838996) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789388489) (lf 9002758780282980319240) (lf 132506789388489) (lf 132506789388489)) (lf 3342675)) (node (node (lf 466983) (lf 639006) (lf 466983) (lf 466983)) (node (lf 100949364644900102929465414) (lf 137998105182220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 9076536755975767752724) (lf 1974385) (lf 1974385)) (lf 107214061027352))) (node (node (node (lf 1597579) (lf 14228676692) (lf 1597579) (lf 1597579)) (node (lf 101716973740181) (lf 8855401021365870575662) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564376788) (lf 1107975678689460260) (lf 14564376788) (lf 14564376788)) (node (lf 68727329366077) (lf 972868784883367974) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 131948912164888) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 13422411848) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 127553751547984) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 10330573028832560988168) (lf 14227767324) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729259986953) (lf 139654889193596) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 6051207673089068548108) (lf 68727060930637) (lf 68727060930637)) (lf 3490139)) (node (node (lf 11611234443) (lf 783720898397323308) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 747682759824424974) (lf 1728595) (lf 1728595)) (node (lf 7584161873) (lf 8781388851895389683734) (lf 7584161873) (lf 7584161873)) (lf 1597468))) (node (node (node (lf 10000375941) (lf 17046986878) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855638) (lf 98962489589812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1130534359494672422) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 1108015258624950340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9530605704) (lf 17046683672) (lf 9530605704) (lf 9530605704)) (node (lf 8523341871) (lf 9298113888429124780108) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 1130533264412213352) (lf 7315693637) (lf 7315693637)) (lf 3506485)) (node (node (lf 352291) (lf 94563234840606) (lf 352291) (lf 352291)) (node (lf 127556839325832) (lf 891797947497889800) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057823917) (lf 9076861010750892507148) (lf 132507057823917) (lf 132507057823917)) (lf 3178861)) (node (node (lf 846771849111306380) (lf 918828888426643500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 1130534357884059662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 11544059948))) (node (node (node (lf 11208302727) (lf 94564442800152) (lf 11208302727) (lf 11208302727)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1130534360702631992) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 116558232961156) (lf 11543085084) (lf 116558232961156) (lf 116558232961156)) (node (lf 1663171) (lf 117654187327566) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 666607516205088776) (lf 7986864231) (lf 7986864231)) (lf 3162439)) (node (node (lf 1026919682161262724) (lf 900819985864507422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344237589254090412032012) (lf 698136016963354636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324303) (lf 9002749776382260445198) (lf 69826438324303) (lf 69826438324303)) (lf 3309943)) (node (node (lf 131403384938639) (lf 131952938975276) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 1130534358286712852) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 9002839860469435924516) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 12080144436)))) (node (node (node (node (lf 286727) (lf 13691805772) (lf 286727) (lf 286727)) (node (lf 16308953267) (lf 112161863598126) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 747687708499165220) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1098968476817162276) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7453250302387237781643) (lf 1135007169977434136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564851) (lf 131953610063926) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 1130522267014070342) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 963870385950048390) (lf 954875276826345500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 9298239994716249522262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 74772159954952) (lf 128108541542600) (lf 128108541542600)) (lf 3539285)) (node (node (lf 7046897703) (lf 117654187327518) (lf 7046897703) (lf 7046897703)) (node (lf 44535523156041) (lf 1130531059214909452) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211053) (lf 891794094777991188) (lf 7584211053) (lf 7584211053)) (lf 1335320))) (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 1144009971320225838) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 137999849914406) (lf 761939) (lf 761939)) (node (lf 1139548161054572732) (lf 1062950674377506872) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 43433863667727) (lf 116554675683352) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 117661166649416) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 130852286480464) (lf 1892547) (lf 1892547)) (lf 3326247)) (node (node (lf 1269907) (lf 14362001436) (lf 1269907) (lf 1269907)) (node (lf 57730333745221) (lf 698136016694919176) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016824881924623630630988) (lf 6789140486433576091660) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408225)) (node (node (lf 8633859947400709554314) (lf 7527082324569524437036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 85221681168398) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990184) (lf 8707610882799672016918) (lf 132507124990184) (lf 132507124990184)) (lf 548894))) (node (node (node (lf 1105927) (lf 117653515763736) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 954862083492184116) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 101165472186424) (lf 1663131) (lf 1663131)) (node (lf 8389533793) (lf 9076861042636729712710) (lf 8389533793) (lf 8389533793))) (node (node (lf 14161207443) (lf 100059182252060) (lf 14161207443) (lf 14161207443)) (node (lf 2089151) (lf 13690994764) (lf 2089151) (lf 2089151)) (node (lf 15906709733) (lf 1108013062084804712) (lf 15906709733) (lf 15906709733)) (lf 3506487)) (node (node (lf 1400995) (lf 11543085086) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 972862740790706184) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 675618014800035854) (lf 139104127590605) (lf 139104127590605)) (lf 3342701)) (node (node (lf 8707709974640019669132) (lf 9371864818334892130348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400518164) (lf 747682760227078164) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724936101522781798484) (lf 7969741127546529169444) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1144008871808360492))) (node (node (node (lf 13355835527) (lf 900815587817930776) (lf 13355835527) (lf 13355835527)) (node (lf 3825655833) (lf 7896125297933001785398) (lf 3825655833) (lf 3825655833)) (node (lf 138553297895628) (lf 10402529348) (lf 138553297895628) (lf 138553297895628)) (lf 3178765)) (node (node (lf 1237015) (lf 95662746484764) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 786510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463)) (lf 3293511)) (node (node (lf 88859811120685952352403462) (lf 963870381587218462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027404) (lf 698140415009931276) (lf 120960038027404) (lf 120960038027404)) (node (lf 140203907735787) (lf 7969885230639977381902) (lf 140203907735787) (lf 140203907735787)) (lf 3219847)) (node (node (lf 1071961176664260750) (lf 810743595673223214) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 747682760361295894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 972867685371641892) (lf 69826975031351) (lf 69826975031351)) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 131948912164899) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 1080959575597367342) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332425) (lf 891802896575283236) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 9002983975657512042532) (lf 1040507) (lf 1040507))) (node (node (lf 9887797121270128132100) (lf 13422362648) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466539) (lf 918844280381472840) (lf 1466539) (lf 1466539)) (node (lf 942183) (lf 1130533262130511942) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 48929945346069) (lf 1135019264605519900) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964805) (lf 16107044960) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235)) (lf 3539287)) (node (node (lf 3825508361) (lf 131948912312350) (lf 3825508361) (lf 3825508361)) (node (lf 62128917192783) (lf 1130534357749841932) (lf 62128917192783) (lf 62128917192783)) (node (lf 925807) (lf 9002983966861419020308) (lf 925807) (lf 925807)) (lf 94568939094044))) (node (node (node (lf 4630585349) (lf 1597536) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 819754094670823476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 137999850012710) (lf 1810643) (lf 1810643)) (node (lf 8523800687) (lf 9002983986652628320312) (lf 8523800687) (lf 8523800687))) (node (node (lf 9961593105864873598982) (lf 14362001432) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2072765) (lf 139651399532616) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 135250333057104) (lf 1990851) (lf 1990851)) (lf 3178801)) (node (node (lf 10478164998020038606860) (lf 786460) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933703852041) (lf 1130485978969063432) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091627) (lf 7969732107153134878732) (lf 139104396091627) (lf 139104396091627)) (lf 3162467)) (node (node (lf 7315234853) (lf 98967589650476) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 85221681266702) (lf 14430134419) (lf 14430134419)) (node (lf 16175169768) (lf 972859988790247446) (lf 16175169768) (lf 16175169768)) (lf 878300894926897196))) (node (node (node (lf 4764803079) (lf 139646432673816) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 8855401024664405458996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 101165472284728) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 1071986461069115472) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509587) (lf 245788) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564857) (lf 9298239989218691383372) (lf 1564857) (lf 1564857)) (node (lf 15906676901) (lf 1108015261108060268) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 3557072901) (lf 963865983540641822) (lf 3557072901) (lf 3557072901)) (node (lf 59928551710789) (lf 1062934733338279944) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 6789140487533087719438) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309935)) (node (node (lf 7449468967) (lf 963864884700430380) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 891797948303196180) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706483601589) (lf 9002758795676143108132) (lf 134706483601589) (lf 134706483601589)) (lf 954870335063883822))) (node (node (node (lf 7305658333200028598407) (lf 11677319192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516157) (lf 100062001217590) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 127553751547972) (lf 8523620447) (lf 8523620447)) (lf 3211535)) (node (node (lf 47830836387863) (lf 1144009971319816220) (lf 47830836387863) (lf 47830836387863)) (node (lf 1630279) (lf 16912449614) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7969732104954111623176) (lf 16577847527) (lf 16577847527)) (lf 3440973)) (node (node (lf 819750800901554310) (lf 963880277192015902) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129757137707148) (lf 1130494775330652172) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735727) (lf 6125057704176870785044) (lf 140203907735727) (lf 140203907735727)) (lf 3506557)) (node (node (lf 7583686701) (lf 7822239238048180518958) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038389123694614) (lf 891797948437413910) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086115580952630) (lf 1107975676206022692) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 109964249645128)))) (node (node (node (node (lf 1335431) (lf 1597518) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 954858784957300782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691760790363645214744) (lf 972867689868099620) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056427) (lf 9076861023945032040484) (lf 2056427) (lf 2056427))) (node (node (lf 11610988677) (lf 963882476215304216) (lf 11610988677) (lf 11610988677)) (node (lf 2056363) (lf 112163608428616) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1107994370387132486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 48929945329673) (lf 131948912164892) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874311) (lf 17046683744) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 8560262102494514708488) (lf 16040943787) (lf 16040943787)) (lf 3342681)) (node (node (lf 7046897673) (lf 17046683678) (lf 7046897673) (lf 7046897673)) (node (lf 12396644407632502292552) (lf 698140415144149006) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7584194665) (lf 7305649325995941199894) (lf 7584194665) (lf 7584194665)) (lf 112163272884252))) (node (node (node (lf 4630814725) (lf 1144046259834699888) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 7896125296833490157620) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 1130531060959739942) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678942) (lf 1044943972181000260) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 9597722761) (lf 138546787385368) (lf 9597722761) (lf 9597722761)) (node (lf 4228309039) (lf 7896161338824648720460) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 1130533263338471512) (lf 7315726437) (lf 7315726437)) (lf 3326259)) (node (node (lf 10551960982613777399822) (lf 16912449564) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 828747552714588168) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 8560117989505461846028) (lf 139104127639725) (lf 139104127639725)) (lf 3211625)) (node (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610181) (lf 1130531059349127182) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 8781623039076013375510) (lf 16577896691) (lf 16577896691)) (lf 918841537910636588))) (node (node (node (lf 4764917767) (lf 139646432690200) (lf 4764917767) (lf 4764917767)) (node (lf 135801968320663) (lf 12080382004) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1130531062167699512) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 9076870070726705397868) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 94563234840604) (lf 46732801187861) (lf 46732801187861)) (node (lf 581699) (lf 1080980466318344270) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 6051171642093026263048) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 125905692565637) (lf 98961281417246) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162573) (lf 1098963530357309448) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 7969732108252646506510) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309941)) (node (node (lf 96218744414351) (lf 1080958476085887020) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070630109332) (lf 1130531059751780372) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 134705544077493) (lf 7969822192339821985828) (lf 134705544077493) (lf 134705544077493)) (lf 1135002771931029550))) (node (node (node (lf 13490004103) (lf 98962489376792) (lf 13490004103) (lf 13490004103)) (node (lf 1007679) (lf 116560447045686) (lf 1007679) (lf 1007679)) (node (lf 6375989279) (lf 130852286480452) (lf 6375989279) (lf 6375989279)) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 12080021532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821732469624815622) (lf 9298122900026426048596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 747672310303211528) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 8486322024707295297670) (lf 112156629106718) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523106831) (lf 137998105083916) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 738671708118220820) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3506559)) (node (node (lf 1466419) (lf 9371765740242601426990) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 972862741730230294) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 8707755005684329529380) (lf 135805995245751) (lf 135805995245751)) (lf 13423370312))))) (node (node (node (node (node (lf 155653) (lf 1080976068271767619) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 7822338317239982850094) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1071941933532561430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365782) (lf 1044925280483409956) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11476770955) (lf 100062001020952) (lf 11476770955) (lf 11476770955)) (node (lf 1548459) (lf 9371909859828724056118) (lf 1548459) (lf 1548459)) (node (lf 6510321745) (lf 108862053679174) (lf 6510321745) (lf 6510321745)) (lf 3408153)) (node (node (lf 100065692762246) (lf 918844280247222300) (lf 100065692762246) (lf 100065692762246)) (node (lf 127008023044231) (lf 1080981565830070358) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461640) (lf 8560117987306438590472) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375445)) (node (node (lf 319497) (lf 1080980466318344222) (lf 319497) (lf 319497)) (node (lf 100948774286038799349235726) (lf 972862741059141644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 6789149498030877360148) (lf 62129856946281) (lf 62129856946281)) (lf 109955994902552))) (node (node (node (lf 1335443) (lf 1135023667417153620) (lf 1335443) (lf 1335443)) (node (lf 134702591025331) (lf 117659421818926) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311374647496) (lf 828753601303609382) (lf 119311374647496) (lf 119311374647496)) (node (lf 114852565098911132447113276) (lf 8560262118987189125158) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 25840603750411) (lf 639000) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074909) (lf 1144024264971239496) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 138004279394384) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 10330573028832560971784) (lf 1135023662652096540) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 48933703852101) (lf 16844980251) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930605) (lf 6789077436038792790028) (lf 68727060930605) (lf 68727060930605)) (lf 3539291)) (node (node (lf 15772000427) (lf 783720899605282860) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 1130494775464869902) (lf 5839167571) (lf 5839167571)) (node (lf 925777) (lf 6789149499130388987926) (lf 925777) (lf 925777)) (lf 112163272884254))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (node (lf 93696104703966975552176150) (lf 1080962874132250676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 8523849841) (lf 972886377069412422) (lf 8523849841) (lf 8523849841))) (node (node (lf 1204243) (lf 94560953024540) (lf 1204243) (lf 1204243)) (node (lf 8523341855) (lf 9371900864724097204300) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 1071984265065775208) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 417827) (lf 954857684640038942) (lf 417827) (lf 417827)) (node (lf 127557845983368) (lf 1130512367248523272) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104396091597) (lf 6051198666989325418510) (lf 139104396091597) (lf 139104396091597)) (lf 3195245)) (node (node (lf 1062952877763674276) (lf 8855355984270085161004) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632852) (lf 1130537656418992142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 747687702660694052) (lf 2007157) (lf 2007157)) (lf 11543273516))) (node (node (node (lf 13355786375) (lf 11543085080) (lf 13355786375) (lf 13355786375)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 1107986673805738040) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 116560313360530) (lf 810743593928343580) (lf 116560313360530) (lf 116560313360530)) (node (lf 1728707) (lf 1080981565829988430) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 7305577260705321746440) (lf 7449927751) (lf 7449927751)) (lf 3211591)) (node (node (lf 8412526040113556504708) (lf 918834384642424862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947084) (lf 1130481581190922252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 9076536752677232869390) (lf 69826438094895) (lf 69826438094895)) (lf 3342711)) (node (node (lf 855780147877691534) (lf 138550008840236) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 1098963531162615828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 9076626836764408348708) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 13087703092)))) (node (node (node (node (lf 155659) (lf 1144026463994478659) (lf 155659) (lf 155659)) (node (lf 16308920467) (lf 954858784151945262) (lf 16308920467) (lf 16308920467)) (node (lf 48934106603545) (lf 828752501791981604) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050110474928310) (lf 1107975676206120996) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1155085) (lf 109956397858840) (lf 1155085) (lf 1155085)) (node (lf 1564843) (lf 138550679928886) (lf 1564843) (lf 1564843)) (node (lf 876645) (lf 1044943975603830854) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 117659959222406) (lf 112156629106716) (lf 117659959222406) (lf 117659959222406)) (node (lf 1035945575395639430) (lf 138552827412566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582792) (lf 972852292208853000) (lf 131957033582792) (lf 131957033582792)) (lf 3359063)) (node (node (lf 466981) (lf 1080981565829988382) (lf 466981) (lf 466981)) (node (lf 53331750412365) (lf 1062934733606715404) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211049) (lf 81369229721620) (lf 7584211049) (lf 7584211049)) (lf 548888))) (node (node (node (lf 872488965) (lf 1135024762163740739) (lf 872488965) (lf 872488965)) (node (lf 134702591025317) (lf 131953073193006) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007699) (lf 891803996086911014) (lf 1007699) (lf 1007699)) (node (lf 1139548160517701820) (lf 8560181064089500958776) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 9961448981879698046982) (lf 14227767320) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8389107741) (lf 13422559304) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 138004682096720) (lf 1892515) (lf 1892515)) (lf 3457325)) (node (node (lf 1269899) (lf 1135024762163740700) (lf 1269899) (lf 1269899)) (node (lf 48933166948361) (lf 1130481580922486792) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016824881924623630630956) (lf 738667309266403340) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440993)) (node (node (lf 1417261) (lf 810742496161595436) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 137998239301646) (lf 16309199059) (lf 16309199059)) (node (lf 132507124990184) (lf 8781397859094644441110) (lf 132507124990184) (lf 132507124990184)) (lf 1597470))) (node (node (node (lf 1006706695) (lf 6442680344) (lf 1006706695) (lf 1006706695)) (node (lf 105015777091751) (lf 116560312827956) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 138001057873976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 1098997064119550032) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 5234737180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 1135019264605683788) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1130534364192292972) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 1466531) (lf 1135001672419213342) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 1130522262853320712) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 7969669057857863204878) (lf 139104127590573) (lf 139104127590573)) (lf 3162479)) (node (node (lf 1062952877763625100) (lf 94564443078700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704738771155) (lf 1130494775867523092) (lf 134704738771155) (lf 134704738771155)) (node (lf 13724904574675183108148) (lf 8560036937906308562980) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 878300895061114926))) (node (node (node (lf 11208417415) (lf 918829986595848216) (lf 11208417415) (lf 11208417415)) (node (lf 3825639449) (lf 112162400469046) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 16844980292) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 17044108140563) (lf 954858784151683100) (lf 17044108140563) (lf 17044108140563)) (node (lf 97926681079912863791333380) (lf 139646433230926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 100617059360903) (lf 100062001020958) (lf 100617059360903) (lf 100617059360903)) (node (lf 129756131049612) (lf 738675560435449868) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507192090799) (lf 972855590743834638) (lf 132507192090799) (lf 132507192090799)) (lf 3375485)) (node (node (lf 1071961176664227982) (lf 8855247898978539700270) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 828747553654112278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386390070) (lf 1044925280483311652) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 1135007169977540662)))) (node (node (node (node (lf 1335429) (lf 131948912164931) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 11677581358) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332377) (lf 1130512369127571492) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072827) (lf 9076770951952484466724) (lf 2072827) (lf 2072827))) (node (node (lf 9887797121271134789636) (lf 1144024264971190296) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1466523) (lf 7822338331533634011208) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1130534361642156102) (lf 843811) (lf 843811)) (lf 3359007)) (node (node (lf 31337759301641) (lf 1144026463994478620) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729259987013) (lf 1135039055815114848) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8560181037701221892104) (lf 15906726091) (lf 15906726091)) (lf 3178841)) (node (node (lf 466953) (lf 786462) (lf 466953) (lf 466953)) (node (lf 53331750395977) (lf 1130537656284774412) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211025) (lf 9076861015148939018260) (lf 7584211025) (lf 7584211025)) (lf 107213926793244))) (node (node (node (lf 1409392645) (lf 16107044931) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 972868789379727398) (lf 1810635) (lf 1810635)) (node (lf 69826975227999) (lf 9076861034940148318264) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11745222795) (lf 1135024762163740696) (lf 11745222795) (lf 11745222795)) (node (lf 12685058221) (lf 963882476215320652) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 138005219033168) (lf 1990819) (lf 1990819)) (lf 3244337)) (node (node (lf 10551816850382935736334) (lf 138546787385372) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874249) (lf 738675560167014408) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 8560027917512914272268) (lf 132507057873101) (lf 132507057873101)) (lf 3195235)) (node (node (lf 7315234829) (lf 9371756731943835041836) (lf 7315234829) (lf 7315234829)) (node (lf 16309182611) (lf 137998239399950) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 972859988790345750) (lf 1990771) (lf 1990771)) (lf 900827139401121836))) (node (node (node (lf 1543626759) (lf 5234737176) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669463) (lf 117659824472116) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 138001057972280) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 1108015258624950352) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 138546786844700) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548473) (lf 138552156323916) (lf 1548473) (lf 1548473)) (node (lf 16443547813) (lf 1130538762238869612) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 95663954444318) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 1130533257969762312) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167084) (lf 738668408778031118) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342703)) (node (node (lf 7449468943) (lf 8855401020266358947884) (lf 7449468943) (lf 7449468943)) (node (lf 134704738771093) (lf 85222083919892) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 828752495953510436) (lf 139104664461525) (lf 139104664461525)) (lf 11678277678))) (node (node (node (lf 1122313) (lf 1135002771930857496) (lf 1122313) (lf 1122313)) (node (lf 499763) (lf 1080963973643878454) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 138004279394372) (lf 6510338079) (lf 6510338079)) (lf 3244303)) (node (node (lf 47832447000599) (lf 98961281417244) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217821735768226848834) (lf 17046683726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 8707601867903835865096) (lf 16040911047) (lf 16040911047)) (lf 3457357)) (node (node (lf 1035927981531652258) (lf 13422362654) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523139655) (lf 828747552983023628) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231)) (lf 3539325)) (node (node (lf 925743) (lf 7896026214343152943150) (lf 925743) (lf 925743)) (node (lf 135804250415315) (lf 1130512368188047382) (lf 135804250415315) (lf 135804250415315)) (node (lf 113039213249465437307715638) (lf 891802891542118436) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 963880277192015907)))) (node (node (node (node (lf 1597575) (lf 138551552344142) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 8855392014166615818286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210304249880) (lf 1044925283906158628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072701) (lf 8560118003799113007142) (lf 2072701) (lf 2072701))) (node (node (lf 13758472325) (lf 1080976068271767576) (lf 13758472325) (lf 13758472325)) (node (lf 2056347) (lf 9371864833728054919240) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 48932092846101) (lf 639004) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535120453641) (lf 1144052852273938528) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 9076861008551869251592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067)) (node (node (lf 1400875) (lf 6641611587432091074604) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220488) (lf 1130485979371716622) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 925805) (lf 738672807629848598) (lf 925805) (lf 925805)) (lf 116561319460892))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508503) (lf 918833286473154612) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 1062940781927301158) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678910) (lf 118753162035268) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1171597) (lf 139646433230872) (lf 1171597) (lf 1171597)) (node (lf 4228309023) (lf 954875277631717452) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 1130534362850115672) (lf 7852597349) (lf 7852597349)) (lf 3375413)) (node (node (lf 86441664369572064459407374) (lf 17046683676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668906121) (lf 1130504670667014152) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307900154029) (lf 8707691942095406694412) (lf 130307900154029) (lf 130307900154029)) (lf 3228009)) (node (node (lf 130303739125901) (lf 918828887218683948) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1062934733740933134) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 9002983967960930648086) (lf 16443662515) (lf 16443662515)) (lf 1080958476085649452))) (node (node (node (lf 4765048839) (lf 900814488306286616) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 1135006070466150452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 1062950677531951160) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9076897092324469669996) (lf 3449251) (lf 3449251))) (node (node (lf 83418980840614172431630340) (lf 963864884028997660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 614467) (lf 14227767374) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 6124958618387998687240) (lf 7986815079) (lf 7986815079)) (lf 3260741)) (node (node (lf 810742502000967812) (lf 98962489376798) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59929625468997) (lf 1130537656016338952) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007367613317292) (lf 8560027918612425900046) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162487)) (node (node (lf 131403384971431) (lf 11543511084) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 1062934734143586324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980628) (lf 8560118002699601379364) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 918841538447507508))) (node (node (node (lf 13490004101) (lf 12080021528) (lf 13490004101) (lf 13490004101)) (node (lf 417835) (lf 9298113876334496874550) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 138004682096708) (lf 8523603999) (lf 8523603999)) (lf 3227927)) (node (node (lf 84023517546404981246148614) (lf 1144013269854748700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98531217821735768159698950) (lf 14227865684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 7969741112153366380552) (lf 15503777959) (lf 15503777959)) (lf 3178833)) (node (node (lf 319525) (lf 13690830878) (lf 319525) (lf 319525)) (node (lf 61028331806735) (lf 891797947766325260) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788374702) (lf 7969732111551181389844) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 13086474264)) (node (node (lf 3691421747) (lf 7527172397661583638574) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 972859991139221526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 8781541981979301953572) (lf 140204310323415) (lf 140204310323415)) (lf 112161125417036))))) (node (node (node (node (node (lf 286725) (lf 1080976073842098252) (lf 286725) (lf 286725)) (node (lf 16308936883) (lf 7896125293534955274286) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 1130534358420930582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365750) (lf 1062939679261327396) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 13624254603) (lf 1080963973643681816) (lf 13624254603) (lf 13624254603)) (node (lf 1548443) (lf 12214599734) (lf 1548443) (lf 1548443)) (node (lf 6510288977) (lf 138001997496390) (lf 6510288977) (lf 6510288977)) (lf 3424537)) (node (node (lf 117657878806662) (lf 109956397858844) (lf 117657878806662) (lf 117657878806662)) (node (lf 963880284776317062) (lf 14362083414) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131957033582820) (lf 8707691939896383438856) (lf 131957033582820) (lf 131957033582820)) (lf 3391829)) (node (node (lf 860199) (lf 14227767326) (lf 860199) (lf 860199)) (node (lf 100949364644900102929465358) (lf 1130522263121756172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211053) (lf 7305739396888977145876) (lf 7584211053) (lf 7584211053)) (lf 112163272884248))) (node (node (node (lf 1597587) (lf 1144030862041055299) (lf 1597587) (lf 1597587)) (node (lf 103916265447589) (lf 9371909855430677545006) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564376776) (lf 1130504672680280102) (lf 14564376776) (lf 14564376776)) (node (lf 1139548161054703836) (lf 9076861025044543668262) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 43432789794827) (lf 139646433083416) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107765) (lf 7896161336625625464904) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 129752774836304) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 237595) (lf 1144030862041055260) (lf 237595) (lf 237595)) (node (lf 57729796874309) (lf 698134917183275016) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 7969669056758351577100) (lf 62129722466349) (lf 62129722466349)) (lf 3318163)) (node (node (lf 11745452171) (lf 8855220876281263800364) (lf 11745452171) (lf 11745452171)) (node (lf 7718215763) (lf 828747553117241358) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107241) (lf 747680006884605974) (lf 132507192107241) (lf 132507192107241)) (lf 13086867486))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407757334) (lf 12080234548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 1107976778201088038) (lf 1728667) (lf 1728667)) (node (lf 8523849825) (lf 1044943972181082182) (lf 8523849825) (lf 8523849825))) (node (node (lf 1543675923) (lf 95660598870044) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 117661435084876) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (lf 3408183)) (node (node (lf 1351843) (lf 963864884028997662) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 85221278613512) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 6051207674188580175886) (lf 139104396091565) (lf 139104396091565)) (lf 3244397)) (node (node (lf 1062944631225090188) (lf 112161729380396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974708232082422267924) (lf 1130538755930636302) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329415253) (lf 7305658340891777351716) (lf 68727329415253) (lf 68727329415253)) (lf 13087637548))) (node (node (node (lf 10134610055) (lf 1135001672419213336) (lf 10134610055) (lf 10134610055)) (node (lf 3825655861) (lf 9372080995515052818484) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 108862053597252) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 954862087049461892) (lf 819750793317302300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734143692805) (lf 14362001486) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798663) (lf 666607517010395144) (lf 7986798663) (lf 7986798663)) (lf 3227975)) (node (node (lf 1368103) (lf 100060793061406) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 698139315498287116) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361578709332567834670) (lf 6789149494732342476814) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3449251)) (node (node (lf 1071961176664260774) (lf 139649520484396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 1130537656821645332) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 891802890871013412) (lf 2023543) (lf 2023543)) (lf 107214598160438)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929043885775664726162) (lf 963865983540903982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 90170355908644) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 8560262117887677497380) (lf 2056315) (lf 2056315))) (node (node (lf 24740957888523) (lf 963880277192015896) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564827) (lf 139650191573046) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 1130531063107223622) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 13745439023113) (lf 1080976068271767580) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 139652339056726) (lf 1646665) (lf 1646665)) (node (lf 131957033566408) (lf 1044909887320522760) (lf 131957033566408) (lf 131957033566408)) (lf 3408215)) (node (node (lf 303113) (lf 14362001438) (lf 303113) (lf 303113)) (node (lf 62127843434573) (lf 1130533258238197772) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 891794095449096212) (lf 62129856913489) (lf 62129856913489)) (lf 1597464))) (node (node (node (lf 1409359877) (lf 1335392) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025301) (lf 138550143057966) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 1130512369261789222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 1044936275599687736) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9961593097067773902854) (lf 117654187327512) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1548469) (lf 131954818023496) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 134150821412944) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 10478164980977407000588) (lf 1144031961552699420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 698139315229851656) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 7305649320498383061004) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473761)) (node (node (lf 3020251149) (lf 810742497369554988) (lf 3020251149) (lf 3020251149)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 16175186156) (lf 9002758787979561713686) (lf 16175186156) (lf 16175186156)) (lf 138546787147806))) (node (node (node (lf 1543577607) (lf 229400) (lf 1543577607) (lf 1543577607)) (node (lf 105015777091735) (lf 9371900851529957670964) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 891813891691561016) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 1062977062656868432) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 6442696732) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 1144026463994642508) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 1099008061853302892) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 1351717) (lf 918829986595848222) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 1044920334828765192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 8781325797102559870990) (lf 130307497500845) (lf 130307497500845)) (lf 3244399)) (node (node (lf 1433647) (lf 11543363628) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 828747553519894548) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576213) (lf 8707610890496253411364) (lf 139104664576213) (lf 139104664576213)) (lf 918841538044854318))) (node (node (node (lf 13355901063) (lf 95662746484760) (lf 13355901063) (lf 13355901063)) (node (lf 12416639157) (lf 954863182198456374) (lf 12416639157) (lf 12416639157)) (node (lf 6510338135) (lf 118757658394692) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 17044108140551) (lf 1080959575597105180) (lf 17044108140551) (lf 17044108140551)) (node (lf 97926681115941660810297348) (lf 16107044942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 738665110243147784) (lf 15638257863) (lf 15638257863)) (lf 3375437)) (node (node (lf 127005875364007) (lf 12214255646) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464460) (lf 1130493675819008012) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735783) (lf 8781623034677966864398) (lf 140203907735783) (lf 140203907735783)) (lf 3391869)) (node (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 85222218039318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386258998) (lf 1071946878650187812) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 918844280247222307)))) (node (node (node (node (lf 1597573) (lf 131954482479182) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 1135002771931119662) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972287513) (lf 90170356006948) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089211) (lf 8781695104366632828964) (lf 2089211) (lf 2089211))) (node (node (lf 11610988683) (lf 112155421147160) (lf 11610988683) (lf 11610988683)) (node (lf 2056371) (lf 918844281589432392) (lf 2056371) (lf 2056371)) (node (lf 942187) (lf 1098987171132375110) (lf 942187) (lf 942187)) (lf 3408159)) (node (node (lf 48929945346057) (lf 117653516173340) (lf 48929945346057) (lf 48929945346057)) (node (lf 40136939708425) (lf 1144046255204073568) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 972852292208951304) (lf 15906726059) (lf 15906726059)) (lf 3211609)) (node (node (lf 860217) (lf 16107044894) (lf 860217) (lf 860217)) (node (lf 62128917192781) (lf 1130538755796418572) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 6125057705276382412822) (lf 7584194665) (lf 7584194665)) (lf 107214061027356))) (node (node (node (lf 4630618117) (lf 16107724912) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 7527172400960118521908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1130522264866586662) (lf 2056413) (lf 2056413)) (node (lf 69826975227967) (lf 108857020432452) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11745222791) (lf 131948912312344) (lf 11745222791) (lf 11745222791)) (node (lf 16980091061) (lf 1080976068271784012) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 1044953871208480856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326257)) (node (node (lf 10551960965571011592206) (lf 139646433230876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107668906183) (lf 747682759421771784) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 8781388846397831544844) (lf 132507057873069) (lf 132507057873069)) (lf 3342691)) (node (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1130522263255973902) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 8560262110191096102934) (lf 7986913395) (lf 7986913395)) (lf 918828887084204067))) (node (node (node (lf 2617368583) (lf 6442696728) (lf 2617368583) (lf 2617368583)) (node (lf 135801968418983) (lf 9371909858729212428340) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 972878684984377400) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 9076861052532334362712) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 783720896249823260) (lf 46731190542357) (lf 46731190542357)) (node (lf 12752224440) (lf 139651667968076) (lf 12752224440) (lf 12752224440)) (node (lf 1099008067021611172) (lf 1099009161364930670) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178821)) (node (node (lf 99517413499013) (lf 11677319198) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 1071941932593037320) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 7305649321597894688782) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3482023)) (node (node (lf 61026049777679) (lf 117659287601196) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716114) (lf 137998642053140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664461493) (lf 7305739405685070168100) (lf 139104664461493) (lf 139104664461493)) (lf 11677491246))) (node (node (node (lf 4899151881) (lf 1144009971319816216) (lf 4899151881) (lf 4899151881)) (node (lf 1007677) (lf 12214452278) (lf 1007677) (lf 1007677)) (node (lf 8523604055) (lf 129752774836292) (lf 8523604055) (lf 8523604055)) (lf 3326223)) (node (node (lf 30238650327059) (lf 98962489376796) (lf 30238650327059) (lf 30238650327059)) (node (lf 98530627489893313900199942) (lf 8855401042256591503444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 9002749773083725561864) (lf 16040911015) (lf 16040911015)) (lf 3539277)) (node (node (lf 1035923583015338118) (lf 112155421147166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523139599) (lf 1130504670935449612) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203773452463) (lf 738671707312914452) (lf 140203773452463) (lf 140203773452463)) (lf 3359103)) (node (node (lf 925741) (lf 819750796135940142) (lf 925741) (lf 925741)) (node (lf 135804250415303) (lf 85222218137622) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 7969885242734605287460) (lf 140204310421719) (lf 140204310421719)) (lf 1080973874818842696)))) (node (node (node (node (lf 1204363) (lf 139651063988302) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593222676) (lf 116559910174766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441764553) (lf 1062939682415673380) (lf 119311441764553) (lf 119311441764553)) (node (lf 8389566573) (lf 8707691956389057855526) (lf 8389566573) (lf 8389566573))) (node (node (lf 13758734477) (lf 13690830872) (lf 13758734477) (lf 13758734477)) (node (lf 9224227824150015983770) (lf 963880277192065096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 118757658394704) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 10330428896601853558792) (lf 116554675683356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57730333745223) (lf 138554572243056) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613)) (lf 3391835)) (node (node (lf 3154485291) (lf 6715398563727063498796) (lf 3154485291) (lf 3154485291)) (node (lf 12396716473473078771784) (lf 738675560569667598) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194641) (lf 7969732112650693017622) (lf 7584194641) (lf 7584194641)) (lf 131954482479132))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (node (lf 65424633159703) (lf 8855355988668131672116) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 127550328799300) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1171593) (lf 16107044888) (lf 1171593) (lf 1171593)) (node (lf 8523341879) (lf 8855392030659290234956) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1108004265991782488) (lf 7047258181) (lf 7047258181)) (lf 3391797)) (node (node (lf 303139) (lf 810742494416699422) (lf 303139) (lf 303139)) (node (lf 127557845983430) (lf 85221278515208) (lf 127557845983430) (lf 127557845983430)) (node (lf 139104396091621) (lf 972854491232206860) (lf 139104396091621) (lf 139104396091621)) (lf 3260777)) (node (node (lf 103915460010125) (lf 7822338316140471222316) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 1130533258372415502) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9076770944255903072278) (lf 16577880275) (lf 16577880275)) (lf 1080971124496269356))) (node (node (node (lf 9597689991) (lf 918828887084204056) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 1144013269855109172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 1130533261190987832) (lf 8389369933) (lf 8389369933)) (lf 3482023)) (node (node (lf 117110136283283) (lf 94564442800156) (lf 117110136283283) (lf 117110136283283)) (node (lf 680003) (lf 1135023662652096590) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 6051198663690790535176) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 1026919682631049378) (lf 1080962874132037662) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928551661581) (lf 1107970729612066824) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8707601871202370748430) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 131403384971407) (lf 1135001672419639340) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854716052) (lf 1130533258775068692) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1135041812513980596) (lf 8707691955289546227748) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 954870335466537012))) (node (node (node (lf 109960357789828) (lf 918834384642424856) (lf 109960357789828) (lf 109960357789828)) (node (lf 94905178124558540946620442) (lf 963870382258569270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 138005084799044) (lf 17114587351) (lf 17114587351)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 100060793061404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127008023060679) (lf 131955623329876) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 8560036922513145774088) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211601)) (node (node (lf 3825524773) (lf 117653516173342) (lf 3825524773) (lf 3825524773)) (node (lf 43435743043599) (lf 1130512367516958732) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788341934) (lf 8560027921910960783380) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 94568939094040)) (node (node (lf 7717953587) (lf 900815588220796974) (lf 7717953587) (lf 7717953587)) (node (lf 8191327264458147414166) (lf 1044920335768289302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323383) (lf 9002902910864219226148) (lf 140204310323383) (lf 140204310323383)) (lf 112163272900684))))) (node (node (node (node (node (lf 90119) (lf 13690830915) (lf 90119) (lf 90119)) (node (lf 12282388627) (lf 8855355985369596788782) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1098963531296833558) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 1071946878650286116) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11476787339) (lf 12214255640) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 1144014369366736950) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 972886381565771846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389)) (node (node (lf 117659959222418) (lf 109957605818396) (lf 117659959222418) (lf 117659959222418)) (node (lf 1035937878814244998) (lf 131955757547606) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461640) (lf 891787497708224520) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424597)) (node (node (lf 3825524745) (lf 1135023662652096542) (lf 3825524745) (lf 3825524745)) (node (lf 100949364644899552838074382) (lf 1044920335097200652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946257) (lf 9076626827968315326484) (lf 62129856946257) (lf 62129856946257)) (lf 13086867480))) (node (node (node (lf 7158066364012550996100) (lf 14362001475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447573) (lf 11677728814) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564360392) (lf 91269867536422) (lf 14564360392) (lf 14564360392)) (node (lf 1139548161054703804) (lf 1044936275599589432) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 25840603750407) (lf 963886874261880856) (lf 25840603750407) (lf 25840603750407)) (node (lf 4094009373) (lf 116561655005256) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 138004547862608) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 253979) (lf 1080981565829988380) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 1130480481410842632) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 6125057699778824273932) (lf 68726792233005) (lf 68726792233005)) (lf 3375457)) (node (node (lf 15772016811) (lf 95669054717996) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 1130504671069667342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 7969741119849947774998) (lf 132507124990184) (lf 132507124990184)) (lf 116561319460894))) (node (node (node (lf 738671712145571973) (lf 112155286536216) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 101717107957927) (lf 1135006070466002996) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 8523751521) (lf 8781623065464292442182) (lf 8523751521) (lf 8523751521))) (node (node (lf 10134659219) (lf 98959536406556) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 1080976068271931468) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1130537662458789992) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 1368227) (lf 94564442800158) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 137997836746760) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 6124994650483552600078) (lf 132507057627309) (lf 132507057627309)) (lf 3309933)) (node (node (lf 1062952877763674252) (lf 9298077842039919706156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726246480931749908) (lf 698140415546802196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 747687703466000420) (lf 68727329169461) (lf 68727329169461)) (lf 1135014320024813612))) (node (node (node (lf 11208351879) (lf 1144008871808172056) (lf 11208351879) (lf 11208351879)) (node (lf 31339772813337) (lf 7896107283534492270646) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 138001997414468) (lf 16980353229) (lf 16980353229)) (lf 3326217)) (node (node (lf 116560313360516) (lf 918829986595848220) (lf 116560313360516) (lf 116560313360516)) (node (lf 97926681115943860034904130) (lf 1144031961552699470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 7969669054559328321544) (lf 6912794663) (lf 6912794663)) (lf 3260743)) (node (node (lf 3691372583) (lf 954863182198259742) (lf 3691372583) (lf 3691372583)) (node (lf 129757137707210) (lf 1130484879725854732) (lf 129757137707210) (lf 129757137707210)) (node (lf 110620845065368920025317422) (lf 8560117990604973473806) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3187075)) (node (node (lf 1071952929991475342) (lf 7527082325669036064814) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 738675561106538518) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 90165322743844) (lf 69826975260759) (lf 69826975260759)) (lf 12214362166)))) (node (node (node (node (lf 1106053) (lf 117660831105102) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 95663954706478) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 137999715696676) (lf 53332287348761) (lf 53332287348761)) (node (lf 1024123) (lf 8781623046772594769956) (lf 1024123) (lf 1024123))) (node (node (lf 42334217805837) (lf 1080973869248479256) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056383) (lf 9372080996614564446262) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 1062958374113345606) (lf 827427) (lf 827427)) (lf 3490077)) (node (node (lf 31337759301653) (lf 13690830876) (lf 31337759301653) (lf 31337759301653)) (node (lf 44535120453701) (lf 9372081014206750490710) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 891787498379329544) (lf 7449976939) (lf 7449976939)) (lf 3424599)) (node (node (lf 860197) (lf 1144031961552699422) (lf 860197) (lf 860197)) (node (lf 53331750412361) (lf 1071941932861472780) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211049) (lf 972858889278717972) (lf 7584211049) (lf 7584211049)) (lf 13086474268))) (node (node (node (lf 2483101701) (lf 786499) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 139649654702126) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 91269867634726) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1062950674377605176) (lf 2089087) (lf 2089087))) (node (node (lf 9961593105863866925062) (lf 1080981565829988376) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548461) (lf 138551887888456) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 138005084799056) (lf 1925315) (lf 1925315)) (lf 3506479)) (node (node (lf 10478164998020038606868) (lf 131948912312348) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333810761) (lf 698140414741495816) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824881924623227781164) (lf 738667310071709708) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3514795)) (node (node (lf 3020201997) (lf 8855247897879028072492) (lf 3020201997) (lf 3020201997)) (node (lf 16309215443) (lf 1130512367651176462) (lf 16309215443) (lf 16309215443)) (node (lf 16175186152) (lf 7969822184643240591382) (lf 16175186152) (lf 16175186152)) (lf 810742501865848876))) (node (node (node (lf 2617319431) (lf 138546786828312) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 963869282746941492) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1130512370469748792) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 1071984262045827152) (lf 3195139) (lf 3195139))) (node (node (lf 15944596496403) (lf 131948911771676) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114325167) (lf 131955086458956) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 1130537662727225452) (lf 16443613413) (lf 16443613413)) (lf 3506491)) (node (node (lf 3557138469) (lf 95662746484766) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1130531058946473992) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 6125057700878335901710) (lf 139104127393965) (lf 139104127393965)) (lf 3285391)) (node (node (lf 3154436111) (lf 116559775957036) (lf 3154436111) (lf 3154436111)) (node (lf 134705007239381) (lf 85222083821588) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576181) (lf 8781397866791225835556) (lf 139104664576181) (lf 139104664576181)) (lf 107214061289518))) (node (node (node (lf 13356032135) (lf 963865983540641816) (lf 13356032135) (lf 13356032135)) (node (lf 12416630964) (lf 963870381587415094) (lf 12416630964) (lf 12416630964)) (node (lf 6510338127) (lf 138003205521476) (lf 6510338127) (lf 6510338127)) (lf 3162383)) (node (node (lf 30238650343447) (lf 11677319196) (lf 30238650343447) (lf 30238650343447)) (node (lf 97926681115943859833552900) (lf 1144046255204073550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 738665111048454152) (lf 15638257831) (lf 15638257831)) (lf 3391821)) (node (node (lf 127005338427527) (lf 1135007169977434142) (lf 127005338427527) (lf 127005338427527)) (node (lf 1062970472097464460) (lf 747682759690207244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 9076861011850404134926) (lf 132507192058031) (lf 132507192058031)) (lf 3416479)) (node (node (lf 385069) (lf 819750794927980590) (lf 385069) (lf 385069)) (node (lf 103367511432038939215052822) (lf 137998776172566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13798700558169410289718) (lf 1098968476817063972) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 918844288233209928)))) (node (node (node (node (lf 1204359) (lf 639043) (lf 1204359) (lf 1204359)) (node (lf 93089501971846011145191444) (lf 1144009971320078382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287234073) (lf 137999715794980) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 9076843009546522525732) (lf 2056435) (lf 2056435))) (node (node (lf 13758472331) (lf 954875276826345496) (lf 13758472331) (lf 13758472331)) (node (lf 1400987) (lf 8855355999663247949896) (lf 1400987) (lf 1400987)) (node (lf 942115) (lf 1130537660177088582) (lf 942115) (lf 942115)) (lf 3440927)) (node (node (lf 48932092846103) (lf 6443089948) (lf 48932092846103) (lf 48932092846103)) (node (lf 48933703852103) (lf 16912449632) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 1044909887320621064) (lf 16040943819) (lf 16040943819)) (lf 3293529)) (node (node (lf 860169) (lf 16912449566) (lf 860169) (lf 860169)) (node (lf 62128917192777) (lf 698139315632504846) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 738672806824542230) (lf 62129722695761) (lf 62129722695761)) (lf 107214463729692))) (node (node (node (lf 4630683653) (lf 1135039060579942512) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 900818887963639860) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1044926383417786406) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 972886377069330500) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 95667109314694) (lf 786456) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091053) (lf 13690847308) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 1130531064315183192) (lf 1876069) (lf 1876069)) (lf 3309875)) (node (node (lf 10551960982613777399830) (lf 16107044892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119310502125705) (lf 1130494775062216712) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 9002749775282748817420) (lf 139104127639757) (lf 139104127639757)) (lf 3178857)) (node (node (lf 90673421238057828838834188) (lf 9297978762848117375020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972369477) (lf 1044920335231418382) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679251) (lf 8707836062781040951318) (lf 7852679251) (lf 7852679251)) (lf 918828892922937388))) (node (node (node (lf 4764852231) (lf 245784) (lf 4764852231) (lf 4764852231)) (node (lf 135802505322663) (lf 1080962874132398132) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 1044936279022436408) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 9076861061328427384936) (lf 3326211) (lf 3326211))) (node (node (lf 46732801155093) (lf 918828887084204060) (lf 46732801155093) (lf 46732801155093)) (node (lf 565315) (lf 963886874261880910) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1130537662861443182) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 125906229502117) (lf 1135002771930857502) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 1130534357481406472) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 738668409583337486) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195253)) (node (node (lf 91277957943849737030778894) (lf 9298122878036193493036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990910679573217428) (lf 1044920335634071572) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104664330421) (lf 828752496758816804) (lf 139104664330421) (lf 139104664330421)) (lf 13087653934))) (node (node (node (lf 9740205143286557491204) (lf 963869282075574296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 516147) (lf 954863183003811894) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 138004547862596) (lf 6376054815) (lf 6376054815)) (lf 3195157)) (node (node (lf 47832447049751) (lf 1080962874132037660) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217785703672605851654) (lf 117661971955796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 6789149491433807593480) (lf 16577781959) (lf 16577781959)) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 963882476215304222) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806791) (lf 85221546950668) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374758) (lf 7305649324896429572116) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3383707)) (node (node (lf 167133283991596) (lf 100067235512366) (lf 167133283991596) (lf 167133283991596)) (node (lf 119311441649815) (lf 137998776270870) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421687) (lf 8560181053094384680996) (lf 140204310421687) (lf 140204310421687)) (lf 13422362691)))) (node (node (node (node (lf 1335435) (lf 14227767363) (lf 1335435) (lf 1335435)) (node (lf 101716973740197) (lf 9371900848231422787630) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374647496) (lf 1071946881670430756) (lf 119311374647496) (lf 119311374647496)) (node (lf 8389566525) (lf 8781478932684030279718) (lf 8389566525) (lf 8389566525))) (node (node (lf 918828891447050372) (lf 117653516173336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548349) (lf 1080973869248528456) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 138003205521488) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 10330573028832560988180) (lf 1080980466318344220) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 48933166964745) (lf 139654083887216) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797)) (lf 3473755)) (node (node (lf 11745468587) (lf 7527055302971760164908) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078755400) (lf 1130493675953225742) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 925801) (lf 8560027923010472411158) (lf 925801) (lf 925801)) (lf 548892))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (node (lf 93694038668630720082395158) (lf 112162266251316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826971) (lf 1071947981182058534) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 1044953867785797700) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1155209) (lf 16912449560) (lf 1155209) (lf 1155209)) (node (lf 4228243487) (lf 116561923440716) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1062977065811017832) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 319523) (lf 918828887084204062) (lf 319523) (lf 319523)) (node (lf 118760746303624) (lf 137997836648456) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057823949) (lf 1062926485121794060) (lf 132507057823949) (lf 132507057823949)) (lf 3309929)) (node (node (lf 130303739076749) (lf 7896125292435443646508) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 1071941932995690510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 9076861016248450646038) (lf 16577880243) (lf 16577880243)) (lf 11543085091))) (node (node (node (lf 10134560903) (lf 963864884028997656) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 131953475846196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 1071957876786708536) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 98966046916740) (lf 1080958476085461020) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630403) (lf 1144030862041055310) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 1026915284114751620) (lf 12080021534) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 1130538755527983112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856700463) (lf 8781388847497343172622) (lf 62129856700463) (lf 62129856700463)) (lf 3277175)) (node (node (lf 131404458746023) (lf 1144008871808598060) (lf 131404458746023) (lf 131404458746023)) (node (lf 1761367) (lf 1071941933398343700) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 8781478931584518651940) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 12080930868))) (node (node (node (lf 1006739467) (lf 954863182198259736) (lf 1006739467) (lf 1006739467)) (node (lf 1564861) (lf 117659958689846) (lf 1564861) (lf 1564861)) (node (lf 17047478486) (lf 135250333057092) (lf 17047478486) (lf 17047478486)) (lf 3326231)) (node (node (lf 118209782145171) (lf 100062001020956) (lf 118209782145171) (lf 118209782145171)) (node (lf 118210990497927) (lf 138552693194836) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 8707610875103090622472) (lf 132506789404873) (lf 132506789404873)) (lf 3244369)) (node (node (lf 2617548809) (lf 131948912164894) (lf 2617548809) (lf 2617548809)) (node (lf 61028197523471) (lf 85221547048972) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 9002749779680795328532) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 107213926793240)) (node (node (lf 92487031301390908245950482) (lf 7822320302841473335342) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 1130531059885998102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 9076689887159191650340) (lf 140204310192311) (lf 140204310192311)) (lf 954875276826345507))))))
set_option maxRecDepth 524288 in
private def p25498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37cc19d8e0107c613bc0a380e91c0234bc6f38035059602f4458878d080217e47ab84cb1c120ee474084029eaf141425a81a70ad607a2336cde7006a13bc16c8509099238141ae82eb0db21d7433681b3012201fc7aac0bd1aad3d4e01b83bb018a0bb407d86d51ea31d9c33c4f4d8dd23d342f74f4b87a63d2a1fcc3f904a6041a7a7c22704420a727a3c50f0a593ca625484ab004d17ce79486e88bdb0ef4704456585b21a8c35487690da21b5c37582ed05f20ed42f6401d9c06007433e84b70912122c0a384ef02ea141428481cd0b023d1c70581931bae3b0c6cd804d1bce13040188e050be616946f98e07066a18c47008565022a1d3403b875d0cc93d1e2778f4684af16ec14e425584aa095c14e4f4b9c121d8e2628de68bdb0f7c211401d803a380a001c11509ca000a00ec01d09923d2c7058f4f09da14142848de70b4a0cd40188e071c0218c40c981831bae371c761814702ee366c11b804d022a0f9403b85ed0cce1b443b14f4f803a37cc2f984ef0cf91cce3b4873309313d3639287608be73d2c70584e500a20b6426485050b02169470386310326060c6eb8dc71d86051c0bb81751b3608dc0e68f1907ce1ba439287510ec2159424a85f29e9713ac0c981831bae371c1288f328cab195436e4f3d8ece1d6a00ec67d003a3cf47a68e0b1bce38042768e05028e05dc0c982371bae3b0c6cd83e51e953d3633e84ed1e8f051c7a381769e97045402682d7006201dc33186610ed21d9c36b867908060bac17680fb1c120d741da83bb018634bc6bc804101c93d1e1288f469e9317c403b4f3d9e7a00727a3c1931bad00766f98e050326375c00e867d8306371a001c05105b20f8c17c86e10dce1d9c3a786610cfa000a00ec05105b2051c2778ec302ee05d46cd82510496382c78c86e30dc21da43b386d70cc20072001c077000603ea00ec05105b23c8403b810d1af23ce46f38c17182a0bac1a7835d1a5e010407380e11cd2007404f4f4583a2159a7a1c25102ed3d0616b803105d93cfe28885789deb1a2434a45f19dea1b5a2f6c5f1092217b279ec4ed05be0cd41834f3b89de3b0a79cc3b505da379a79bc42d0e3a3cd63b78729090d3cce0a381769e630b6427283e105f13cbe74486e29e5b1b443754f2b801e005c1e980e5845a0392794c7250d4d3c963748f2509f93c9e256857e9e4b1c9439f4f2386fe381a790c0311bcd100e16b84c507720bb2200c4010872100a78fc06f1d453c761dd82ec9e3712f46f34f1989ca0f9c17c4f1780be01f278ac4f700c60c22789c4cb0a113c46029807f00193c3e3528f0d8eba19ca785c011001e040a784c00f02093c1e3a7867c9d0f01a418345eb80de3a1a085c435085e0b3431e41078216005c08345e389b612ec2da84fd0e6e1d9c3ad85ea8bbf0514021815a818f031c06f455b8bc6127c2ef45578ab612742ab46ab8eaa1aaa782c5b90bb93c0e06381048c1710f414e46078c0e129c3054f01858e3a6a363c7650d8d0eae1d585c08eaf1da43ab4eff829206840134efd89ce0bde16c82f69df70b6402d82f89df3051c27a84b49def13d403081749deb1da433146b38eba1aca779ceeb0df53bc60cf81e28e0f1d9438345bd896a185c2de844a9ddf13a42824eed85ae0baa179c2d905e53bae3b386e09dd310dc22483689dcf10142114ee585ae12f419282ea9dc7067c14e4ee18bae18a276fc0c701c13b761a2845106c13b6e23183689db3185423e85ff0c793b5e31d825103d53b5609382bb01de04da769c127057e02a409c4ed18ba6173425a463f8c2a0b2431f43ed87da3b3e32d86969d9b190c58c462b88ce18aa765c6130c5218ac2dc84cf0969038e071801101cd3b260a2803f09a608ac0b04651801a19443274ec78a2e0d32342c7650d093b1616786409d87051c12781769d830b3431d4ebf84120a7275ec46306d9042606381088c8318543204ebb8752112a75cc19f03811d663b486768e971d9c3a546558caa1d625dfcbc1177e112a75bc7250db93ad62dc86088d3f13b475946598cb21a7a387c12b01111a4e3878692860b0b7c1824eb385be0c1a758c4f309f60792751c2df1d453abe14181e89d5b11cc23c89ca9d570b1c16a4e9d9d3a1a4a1c1c3831d53197434c4ea78c2a18fa752c5110aed3a8e27d83069d4313e40bb4179828e05e274fc0c702053a763bb87269d37067c0f44e9988c60f5a74bc26305a90c2e16f830a9d2b0b7c27d830a9d27051c27d81789d231b64747c75d0cd91bde3bb86f68e8b1d743a24e8d8b72176a745c6130c553a263b486d69d0f13ec0bb470b8eee1c2a37cc6890e51197632e86f88e1f1ddc3b5465b8cb61c3a742c46706dd3a0e1578e729d03106436b87690e2939fe35f87650d1518ee30a863a9cfb1b5c3b487389cf714442a9450d833e0792285c50b0936143273cc49b093a15da73bc51d1ce539d60a4814b053939ce0cf81c69ce30a0c0f246898ede1a2235ec76f0d7939be17082e3089539b61d183ec9cd7087c3984e6984021cc60cf82b305391a860928461025d15f63b386a08af715ec252857c8c9b193439884988d5b1d54356476d8ede1db2733c7770d251a6e397869a8eeb1ddc3ba4e658566070a347c46f08e6260232fc65f0d1d398e1a383669cc3397c567838b15d9397e1c88395156d397628d82970895) (q (ReplayFast.packedGroup 6 0xc3417d8dc6860f018c18342fb80de0c1a07cc4111155007607c80491be60b64701801d19de017c030805d1b36371c6ab813f09ce0bec27484eb1c0e382c0ea837f07ce08f42f942fb803a33bc33e8e03000637cc6f3830d0a1213247028f131c12127c25b850b0b0203e402e8d5700c2371c02f8d9b0092305c0e782fb1c0e1874211823704de0ab4313852f047a382a297c2370c0a15c443980ef12ad108e0e784e7027e05a435187690e86108c0d9835d0a5d0bee0e784e7027e0b641bf866f0e9a1d4c3ae86d10dca1a9433a82fb02d203dc058467d81f200743b08cee8cdf0dfc28785890acd007600e8df28cdb1da43a145f382d217cc17d45cb898a0ef42e540f981f237ca2f6c7670cdd0f763ae874c81f30b64001830d1c0617b4110807d1af200a401d8de71a5e03e426b84ef09d213ac6e38e071c16074433683dd1b3519de0d984c106ba3d1a1eec0bd1e16355c11b837f07b919b609f82d900b2031411e81690d461da43278f111ea903e6001830d1c06142c2c085091e2612dc2648e091c0a06cc1ae80f90dba1c943a3861d0a5d17b600e8cee844300f403e40f99bce12dc07c803705dd007600183151bcd005e3bb86cb04f9000e00e800300c633bc037867c800700747018df30e32000c0308dc700ba355c0e7804900be366c273813f05b2005c70083e305f21b8c37487690e4a1b5c33b86a702d208dc137820f1bce08846bc822d1c12100c01a8423817e34ba110c0c502220eec01b80da802f01846e3805d1aae073c024805f1b36139c09f800f002e305c19d80bf1a5e04546bc8f2b1c121d8c2118169046e08f41378e0b044e13ac07085091bce0f4477084c91c0a072c1b881b306ba18744e34115818a00cc33640039c06007467780030cf903e626585ed1bcd000e677806b1b3619fc70080671aae1c642778df3009200641f18115182e305474080f9000235e4001826f02e6088411382c7039a0a740ed8e0706fe3d7433c4003846e09440018e0a8cff019c6ab806b1b361c642778df30092006400780171e423c3c0868d791e563c8c33f8e0905b208dc1288e0b09ca3c642da8f4c8cff0b6460b8c1504de05cc1108227058e0a740ed8e070cf21b8c3b486d70cfe0382791c4ef07be03cc1f380f11c160944304860702e6127c28285711c0e0dfc4b24f0f8e323c840338d5700d6366c2778df300920064740c2d9182e305403b86670da21bac78c86791c16381c128826f02e60ab416381db053a08841028d790c120f7c07cc02d018a03e403b47198e321d860308f5a8e33375c0c98cee8e2f132428885a50aa919fe7a58f388cf3138c1bf82f681f319843b386790cce1b4437586630ed2193c16c82f901f20bd424980a500191066256857881130b5c08d8418803b00746778e030112159616f84ed06720c1a246c1470bd50f7609f80bf017a34bc6ab807f039e01540b48f0f015d0f661ec843107b910661dd803708321c5438b87690e4a1b5c3b082ed091a17ba175c0c50776093607d84190cfe1b4438c40899be600746778e03011209341758d9b1e76371c2b2833b1c02379c05f8d2f006a3cb22b2c2eb1b363cec6e3807d005200ec69785651e5a38022b2cf3b1b8e01f46f3802909ce016c09f8f0b017a08dc6ab81cf02d21aa42b286d1096e1bac2848efd09d23c8a175c2d900b23a0419d8e011bce0f8c05f8d2f006a02f46ab807f1ebe371c273866d039e0be407582eb0dc93d7e02c82d9182e30540a384ef02ee05d4128824b048e07347058f190dca1d7433980af06fe381c0ed82d305390936701801d19de37cc044824d1bce0cec70080bf1a5e00d47b18f3b1b8e3cb6273805b027e0b6405e8d5700fe073c7af8103020e030c1ef800d05f23cb432b4f639c0600746778df3011209346f380bf1a5e00d419d8e0105b2366c02c83e31ec6139c17c86e90dca1c943ae86a70ce6139c09f8059017a355c336807f039e02ac07a81689ec737cc7008d9b07c6380c6e3814709de05dc128840111613d7e273813f046e094c0b48e0b0d523cb479842eb8eba19cc055424d85d6371c2858e811b3601f401d8d2f017a355c0e788691e1609340f181eb033e169442d81b31c093a061758dc7017e34bc03e8029007a35e406280bd1aae19b6273805b027e0b6403f81cf1e22195c329864f0da21c943b486eb0d4e19c417c816901ee02aa175c2d9028e13bc76181771e26366c11b82511c12016470585b509ca0f9c7a68f18811337cc6eb80890cda0cec7008de7022e366c05f8d2f017a355c7af807f00ae00d416c814709de05dc0ba823704b2073470584e507c23cc437186e90dca1da4392875d0dae1d8433984030bde02bc704848d06fe132c1758e070a0a0d742d28e048cdb01f401d8d2f1ebe13bc33684b70a11108e273805b05b21a8c35487690da21b5c37582f907be108c79c80351bcd02266eb8089096e379c2608e051d023d7a7b0c2f71ebb02bc757cf0d0dc93a060a384ef02ee05d428282cb0b4a0b5405e8eae8113375c05f8e811b3637cc7ae80891ebd0fee275850481130cec7008df3182a051c277817702ea096470583e100f622c43c680ff004e02cc0d28089088210ec1fd4f5d9eba3d7e0c08dc69ebb19b46974e819d023d6e6e381811bad3d6614881e29d0337cc05f8d2f028e13bc0bb81750cda) (ReplayFast.packedGroup 6 0x14c42d8e931c16372c26e85a105ee1b9437087650735382e0298e0b00b621cc37580ef1d0d3a4e44683e31d2610946e44e93911a014c705805b10e61bac07b8e878d523a060e781689cd3043c08b8d7a865f1094197475f8ebe000a72ec5bf0469382e26f84e71bed0cbe19780029c1313a42844e0789d614226cfcd95030a367a702ca0d01ee27ba3a6c74d1bb606146e04e03877a2a4a700c4891dd937ce01a84dd0ece3cbc17c444188820da26f3cd211b3e36646cb84dd06f2015c01a87050ecd1c9637086d8865f1c94031871d065e37a41928e0c9baf34841f18d309b8f0dec1bc8dfa860b018c1824d9b80c61c72609cc111826112a056c05706f2349c6e1876500fe02b46bcc6711e1a3a243728d579dda34be24482f68a0f16942834cef9e2e004402f8104982f06546a84c159ab606146a7488f8db21b842d0839a8eab1d546ea487380ae016c3728f0d039e02c242dcdf7030a37123b2cd2706ae370a3afc7650ebd0cbe19783231bd51da63b4867a8eef137417b430989e60c223b7c4dd0b420bdc3b4cef307391d6e3ad85a50b46223a3b3c3571dc91d6e3ad8d2c8ecb0c641878dea8ebf37dc1928de48ebb0d5c6f2475b81fa37e40d9885a8eab06546fb474f86f20ddc6af474d832a06046e5473589ea05d2392c7251bea0c3c6f4472586460c5c6f247238b4237da390c237020d1c7e27d83088e3b13b4184471b80ba3aca166c2cd1dad1c6630c8e5c8cef162433b470185b23c62369c6131dc11b461c58edc825f04940974133824e04ca09cc1270271188e307862282a704f40a94131824a04c2096c12502590b9e16b82e685d30b5c17442ef85ae0bba09dc127027504de0938136826b049c09a4169827e05a217cc2d905f118de308863685eb0b6417a467d865219f234ec6d30d391a4636986908c971b4432546578da2195a35ac6d10d69199e36886668ca71c9432946e98e4a1ba2379c7550de51afe3b286be8d731dbc35c46b78ede1ada377c76f0ddd1b363bb86cc8d871ddc36146ff8e9e1d7a370c75d0dfd19ae3b4866a801b1d9c00644998e6a1262216c72308591b3e38f842c8d9b1c6c21646b98e3a10b21d3c701074d09f6367827c8d6f1b3413e41ff8d6e07fa325c6b903fd0036325800c8ca7194c00646578cae003236ec4ad0aa5016e273805b06f20bda33cc0570cf11b5e16f8e868d97051c77b43ab8c2e0eaa33dc05b1df919ce1708ec68c57184c315464f88f23b4a065c1290195170630b85c0835305240d446398c2a18e231ec6150c7905d60a3817482e7051c0b9434d85c20d320b1c14502c505860a2816082bb05140ae415f828a057a0b8c14702e1146e30c851a8c53184c31446278c26189a312c6130c490c2616f8308841b052c106415b828a056a316c6130c59181603586dc8bd701ac79d4497859a3b62176c06f1d25093602b805b1a9d072e148828b04b9000e0018df30dc2015c12640e5855a09ba001c0e500061c6429781ca85d717b436a424d8d96355a113c48b0acd072e0ca8dd6838b08dc24640e581ca1d3207ec1c50506072a072c6050e3201840728e01044e03f437042278c0a0394700871900c2366c02c8df301fb13ec19b8eb281cb18146cd80e500a63d52072c6050e3201846cd80fd022235e4110830d01c903f638c8605028e018437084fb02ea17ac1258247046e0b7c3b08e0b1b360f9400184db182a305c176830d1bce0b5c25e82eb1af200f41268d57017e089c6978177053a01fc01a8e07034a163c01384fd018603f2126c6e105be181438c8061028e366c00181e10166381c013858f018613f412680fa85f7160c27e41df885a09f40ef872085db1b84176860500c6000c1108d791bce0b5c25e83291ea50bb616f8cef0c0903960018de7097a0b5c37081470c0a1d342f5823710e638046cd87611c160f9426d80bf1a5e02f401a8d5700fe039407582fb01fb1ce439b87690ece193c3ad800d092e17ba072c8731c02366c30286e100c61d340888d79017e34bc01e80bd1aae01fc01a8003097a0b5c0a384fb02ea07342f582370ec2382c1f280ab0ce219cc3b4875d0dae19ec176840301fa0ed470480c301c933be1ef83e51e2a382a4e3c07f015d19f601b867c90e71814370800310e606146e3495789e63aca439c33700c63a8a3a1c5110aa11c1679782f68dc31c14370472f859639a2370c6e10e85077e39786ce82ef01840a38ef709ea076c0ef81768e87371c0018df309ba1d3443986e90e4a1cfc001874305f521ce30287611c16000c6f984dd05b20be478c83df1b361d8e12781068e9b1d346eb476180c20c1a354c6d10d510bee17d84fc82ef05dc3a9c24705391d360ca80028e873c6c00147199b8e1c160c280028dc3000c6f983131bcd1b760a382591d411b2e05e8604849b3d4439b4227844e039c06f83b501860932353c6e10ece198408680768d4b051c12884f902e5039e11380e68d471b843b3866100ed0c1e0a383068cff1dbc382467d85ae12f478e45f385b217ca33ac4f904a23ad2337c2d705d918166778197000514be0a3852e8be70f8c17c452f849e17aa25bcf350e090c1e27c8f4285f7167c001401d80de3a52001ce03003a13b416f8003061a0bec1838cee85f7060c17d44238d5212643688734879b0f3422542fb9c06007427682df0006))) (q (ReplayFast.packedGroup 6 0x3d72072c0ab0002018405f80ad06720c340018de51a5a0d5c07281bb10b5039619c8de5017e34b40018357061a03940ddc0f510e637e2073c5a30735039603080bf1a5a000c1ab807f09de05d40e68dfb01ca366402980af0bda1bec2c9839a81cb02fc696803506ae18146ff84e10b260e6c37e86fb1d121d2c3aa8eec806737a41f18d96800302ac056830d000603941bc805705de1d8405f80011c2e34cc272807f05ee1b9478680af039a1b2c0e98e148003000c072837900ae02b418684dd05ee1b941ee8f0d0dc63a2417780ab017e0bc43b181bb1bce16840198421076a039c36581cd138e02bc000866e81cf0de402b84dd05ee1b8c74480e71a5634d433780010e25039e1bc805709ba0bdc3718e8900fe0e643898dec8067137405f83790916123c25d84bd04a637bc6078c0d006637b40bb803d07a6039a0ddc2f10679020e0dd851501050bae03f835705d50bbe00180ad061a03943918deb00ae0de46778d2f05dd355e16282d49a5f00d41ab8d2787361bf437d8e891dd6355a677c5a300051c8e02b83790e451d5624582528e47137417b8eeb0e6e168427e84bd032a374a389c0570cf2074c7ae40e5815602b4186800319de101c19b871301ca12f43aa8761017e37fc69684db07323a2439c872309f91d560568cef066e1d52677c0ad02120cf239ec4fd0bde1bfc39e4aa584120eaa4e3cd971a56014c4e34971834e12d242dce951b8d1d9639c84fc8e0b015c33c82f507c63682182cf2505ed094e0e98566821302ac0308e948107020c0d440e581ca37dc19d8df481cb0cdc19c8e0c815702ac6a780ad01ca356419d8d9e81cb02ac6a78003015a0c146aa824d061a168c0c28d5b1aa61c143a7848509d2139c0c08d5101ca0be437286e1073e0d544398d5c81cb0f8c1f08d451ac6017c12980e504de182475a81091cb91c162428768860b0ce46cf40b1817e3472055c0ad061a000c055837900ae02c41828dc90676372c26e870505ed0c1600180b10156015c1bc80ad061a0c146ca83e305ea1c1637186e50cd63c3437080bf1b86349c3b2807f006a0e6c04881f1015d0c16186805f017e349c02b83791b861d9401a8f031ae20eec18282e909261c12390c485073902c60558057015a0c34001805b0dd61aa427381cf02d20de43728f0d01621c8407b80ef113d1c860558057015a0c34001805b0dd61aa427381cf06f21b9478680af00fe1c844b842ef817e34ca055c0ad061a000c0558dc50672018c1778dcb017e370c2d087651a4e0e6c087c725073103d6260807f006a06cc061c0911d223bb2055c003015a01e4087885b1bca0b5c19d8df5039e015409f830d017e34b403f803506ae030c6cc85a3090a0e7c37e86fb1d1219442f6857d1dda02ac24480f502d12a7645e840f160d030e6968357006a01fc16b8f031aee0eec0614a67839e0154533410f861a0ce405f8063030a073c02a810f1bd634cc533c07f006a0d5c05786710bda19ac37d809103ea0e6a390c72102d121ce27484c90b4a1412019ce8900ae0b646ba8d2b018a01fc01986508e2b0d5477247139bd20cdc6f2441b806e0eec20d87150e263a247758d2f0cdd1e0e1dd82e880670e640198d748ebb12e42cb8f248eb712e42cb84fc8e3f08b41ea430585ae01fc1ab80c381860c12197c6cd0d0d0c1636a82e881870034061810485df0dec18584f31b9d043e1bd830b09e63852056c00319de0cbc05680610e3e0c146a28d5500b201f4014803b007a354c68e8d4306ae1d6c6ad84ef10e6043c7898d511ac21d8426283bd1ac60bbc79787008eb701646f983e71ac60c1c60b4305815a018438f832f19de000c18284ef00fa05d4014803b007a07343f9875d06f2371c6bb875b022210946fa475d800633bc19780ad00c21c7c182807d005200ec2778175039a1fcc01e888b0eba10943c142eb815e0bac174478389de1e0c53387611e260f6454e8d7b1c2638441f383bd15492a761f18111154a0ee46bf4a679cd235cc0888dd88ebb014c6f28d2d1aee01fc3ae8f13015e37f433883bd098a3a2417747f39b32365c690837900ae01fc1ab87679af202ba182c0ad00c21c7c1978cef00060c14029807d005200ec01e876706f2222c21287830fe638340888d7c8fe713742d082f70dc61b9474486e1073a12f41cc866f082634c23c1cd75022237a23b3c0531bee37946968d7705ae0e641ab807f018a1b5436c85ed001a3a3c3c187f3012203c40f780aa81bb03740654399806a1d9a182c0610e3e01f401d8de6815b0cbc67783051b3602b46a28d5507320f8c5544873911a0f8c1ccc4251ab102b61978cef073221cc6ca80bf1a4e01fc02b800306f20b64056888a90e70e64001837919de0cbc02d86eb0d52299c4398a9d09ce015c07b8e80982b13143374a6780b61b94786805706f2073c057807f12e302fc6904399800633bc19783051b3636646e28053027e073c1cc8dc709d2109405f8df51a5a1d6c03f8f131bfa379416b803508061b542f6800d01d602aa1ccc3051b3637140e78cef1b32014c001832f084a02fc6fa8d2d00fe1d7405785ed0df612141cc40ad9b861d9401a85a3015a0e6c07580f10dfa1fcc328496192c225c40778a6692c303cc0788960860b0c1460a4d9f830a356a182c32f19de000c18280bf1b3e0de442d4d9f9b3e) (q (ReplayFast.packedGroup 6 0x1cd61d483fc8e5f0d141c2472380ce009a390c547013a071a386cea907091c16069812e8dff08d414881c28dcf0a2c0e146db858e07a21e5c3cb0895084610881b68d9713bc0b946a38de61a32341c4d302b919ce34486828cd339fc10e44e1899a057220cc4cd07d300fc0af41df8746077a061c06912ad016e1de8c1480a7030c02d808900a63892044c0670111014e02981831a350f3625384188187014c68d802f01850dae02284e0837b01ac7614113808a134c117816081b722841c588b481571c341f4404b810a19ca017cd6f037a395c729802f00960f3470c404b99a63344029836b00860302017c0ab1c6617ac6df802f00a6346c025800f00de392418d818d1c32044c26684e102c201dc6c9820f0456198c0628e5b0eb2036c1de8e408a3314640d44605895a12742f040fb81f60f7c185402f80a6346c014802f005a38646c984e1899a131e1148160827b131c77640ad868e146a02dce5900a6346c02d81bd1cae13840568d41008604f2056c1bd1cae00a400780531a36060c0c9818d1c4a38cc70c85eb008a36fc7208d93009a043403b86631d12394c0298d1b02ee02b472445f389da0cd428440ad8d3e394c19a8357015a3952270c3cd1c32133418680531a36060c71283d189de14221e6c053031a346a089c0531a36334c66884cd02c2044c6df80c300d60daa089c0531a36044c0868e330452364a0dec053032e346a0ddc4fb02e905de271805100560ddc35182f680b7014c68d805b027b063470c405b80a6346c0558e3300b6030e0c18e248157014c0c98d1a80b7396472980531a36334c66881971cae13341b585eb02c2012403780671b7e08a47248d6f1b260c6c016810d0d4619e2029c0bf1ca635040558dbf1c820b5c01a835700b602f46b7807f00a6030c03180611c923894187837914cd030e0558dbf1a82088403e8d93007e031470c813d035e0034334809080b7016c18683370676392472b80590b4206146938e2506ee0de40308e59011235ba055cd41018638cc02d805f1c8205dc1868337067639247298e5706ae0e642d086d90dc206141cd8e2506ee0de41278e59015635ba0bbcf17007e0f4470c40c38186060471240c38186065472b410989a60582061ccd319a213840c58e1880b706ec72b860500b6390472a80c31c3200fc669810919a20f34712848d00c613ec0ba872f02be134c72d83b9045214bc6c983d91b7e04444554109879a38940dd8e5700b6394c72080630186386401f8cd319a2056c0d585f30b5602246b781951c6605dc0de81091a8117ce0dd8e57079a38942f98605832a38ca1e6c1bb079917ce02d80630186386401f816109360c2c7208e5509a6396c1dc815b091606ec72b8e530b42334c668852f091a05d4123824b033e0a740de8d4106ae2af41d483d5085e0ffa2f6c49b1d65159601f807c891f0acc73941bb8376016a245c09d0161016e2458e5700b6030c70c803f091e0614712448f80c201f2245ce491caa122c18b8e528917122c72980c31c32133402d8e49017e123a270c03f00c20daa247c3791a8201fc3898e091cb10f4e266815e80b7394c72480790186386401f8cd319a20cf41b584cd1c4a058402d81811c65016e720830d0186386472a8ec90452396c6c984c5006e0f4c36a8eeb00b6122e05e8d6e88370de43b740c39c8200e42638e55017a02fc6b78e531a820c8c0d7835700fe030a1e9c3bb0cdd0f460c7817b0316395c71285eb1c650f360c28e5686e30f8c18b82f886d713bc26682ef9e6605d40b0872f02bd0bae14581c68377018c2b2411b807e056a084c03500fe0d5c1cc8e91012102c61b5843306e102b601b87828157078427a81788113078439a403387a20f32005c0590be5000600080ab015a0c3400181091aaa002c6a280590066356404487611ac61c0437286e10162357c3a785930e4102c65cf8b9d07a5022600081091aaa002c6a280331ab20f8c6a88117116100ce00180ad015600040848d550016351402c830d0676356c6a980331aa21d846b183e71be602c2019c001015a0cec0ca8d5a801700040848d5501560184056830d000618146b184e5001635641f0803309de17ac7998d531aa208dc04482ef1a8503962da84030bde1bfc36d4033800202ac3028d630212355400180ad001635641f080611ab61684019874f0b5e2b8a019c0331ab5002e030830d0676356c6a9800b0e9e00ce27a8f33049e305a005c0bf1a3a0d5c4478398800302ac0008061017e13bc0ba81cd015a0ce419d830d000603941bc8057023606ec019800b1a6201fc1ab80350ecd002e03084ef02ea073405f83790066015c799823705d6375c6908b6b16da0bd437286e71e1a3c1c057800b01f6045c69483d385a605da175c05706f201fc01a80af0fe63c341f186e505e900ce02b8033138e3abc17a41bb8236039402b800306f202ac0008061017e13bc0ba81cd015a0cec18681bb06f2015c38286e51e1a02bc03f8dd715c9046e072805700060de4055800100c202fc2778175039a02b419d830d0bd6181408d8d311c2601fc2728f6082370de41e98f0300ae0de41758d291a3e046c242841a85d7015c1bc807f006a02bc1758f0d07761b947988d8087a7015c6958df100fe3d7479841bb9c1e06ec69842ef80c23c0a129c03507760baa0ddc67900fe) (ReplayFast.packedGroup 6 0x30fc615859f17412a6e015803116ed2a4e0c68193181526f627785048e2713a42bb400b80161c4c5a2832516791c4e1968d808017065c005467d895a15622cfc07f06fe1c4a005cb25167a002c5a48b450b3e12f41cc8e890e7213f426b84db09ba2d745a083f50615002e00581971679163e02882f88017065c005440382520114070400b832a12f45928b39006a063c0c28b33166a002c33e8403165a044c5ac400b860e2d7426d8407087e111436a8e891dd61ce427e858f16aa13d40de8b2f07fe002c1858b4092af144477c471f825210dc22280e10e3e037a353c6a70e01235e0aa81c0912f10141f388288f7304a40958f288f6b18c454d4749852e0a3409584e909de1d1e0f280b68e37132421b8445152628d41ed85d71e2612942ac45b386d215521b7c1190776225a0a9c7b9050a0a5c0e38449086e054c5c5836f18ea16cc5a8803f1ac61c6c03d8c8f194a0d5c18789b88e37054c3dc85b316a21c6c03d89568e37054c3dc85b316a200fc60e8297051a05ec0c78c3b197e13bc0ba83390e3607a22d9c153050a0a5c0e387b9002600542d98719832e32fa2d9c18d183a13342248297051a060c0c98c3b18b613bc0ba85b3096a146c0448f568cb301fc0484153850a0a5c0e387b902a61c643a38029089210dc32c836d168a030459e81b306b2167409584c10e920c3477686d90d66364c05b47499372030c1878b408cb31d1c224843706de1ed432c803d179e06cc6b8818f00f61d2463847b5886e11241b78d988e9300fc01e874909d23c4a3a4c8d7050a10dc1498445046a0f6c4d480d913791d1e2248437164a00fc1b78d630e911c663da81531392065c5c384e9170e1ee40098015050a0a5c0e3828d030606340c98b6f16d61d1c0ba84cd0e31272609580b703c2060c5b7485d90ba320c1988c8690bb0c6c18f8c9c8f6b06cc1428297038e112421b836f0e9335c44e24719895a3d5a07ac35d01e91ad603980c08b670a4c22283071391054e3dc8013002a0a1414b81c7089210fc14684370526111438c815303ca1d240c6819703261d1c2d98c1f19861ad462f4747852611145b58b8716e61ad626684ef060e36522d9c43708921ee421f84450e320a5c146815303ca1d240c6819703260dbc2c480290026005414281c7036616cc3a3843f088a1ad46068c4918ca133429783071d2a17cc1ff46b58366162435a474798e20d742d589c28b6716cc63884c10cee0d7418a87418e8e3adc77645b389c60b640d9850f09de21746058c49099a130433b835d096a1d043da85b30c9921762778293088a17ac183885d099a365625a89c99ac2170242ec43f05e211142028c0d17ce30841ae83e7137d1d264e48b2503660a5c146815303d221742c48b3d0d6b19dc3a486b51b2707340fb49c9852e0a340a9899f817a07a242ec0bd16a9196659e803f1819130e1278f0a82a7364c0a984c3166635e40cb817509de306a261c1531b2635e40c6818f02ea13bc5a641539b26054c5b5818f02f62e1c6ca8b6e82a710dc22487b906de0a1414b81c71b26365c6b18153181a0d744cf81d1139230220a9c18f02f6054c1ae8c711b2a309a0a9c17b098600f42c4850f0052235c29687490cb227240a9885d01a62f226cbcc1f031e05ec6cb4bbf816e2efa6c9c285052e071c224843706de364c63c8b8f1b330d740d989c49b2f30fc6618d9589de05d26c9c43708920dbc3dc803f050a0a5c0e38d93164a060c5b7817509de065c5c34d93825606cc6c9835d133e272405b8d7e9393267c21f828d02ea13e432089c90ac626ea6c9cb3d0306309c0ba84ef032e31c26c0c33318d1358e6c08d63171536060d781b3183935fe6bf81d3039e30fa6bfc449087e10dc2228ba103a22efa6b7c129025635fa3dccd6f050a0a5c0e3812902561ee40d881b316d635fe0af81450942009a3dcc285052e071c6b7843708920dbc6b887b7825204ac3db87b9004d35e66bc817b031a2cd26bccc0903062cca6bacd75031e06146044d75983605ec61b4d6f825204ac6b7802718ea0a1414b81c7028a30745c581af089210dc1b78d750f6d35be1428297038e35bc61d8d7902f630726bcc4a102bd35be2248129086e04ac0a3802709420dbc6b78b8b1af2057c60e4d7998ea06bc3dc8d7586ae32926b7c43708920dbc6b7843708920dbc0d887b91ae335c45bb835516fd35be2508d6f03661ee46b8c35d06b231a26b7c15f16d5358e0d88b6a826b03c409a46d388ca0ad43694d61845605726afc08f026135762b78eb28a6714cc29f84b49ab70e2c228808f02621a8c6a145178c32145c2254d5988aa1c126aac4710c22049422a86b89aa7100420283a9084d351617083669a8711441b14d418a7a14c425a4d358b9e175425a4d33894e126c2f04d3186860cfc276830a9a5b13fc17e833c9a2f38f468b83151c8934ae1d1840b078507ae23e863c83cf07ac14581e69a4314747454d1f8a860d9a68ec57119dd346e0e581e499df0b3c7534cd389f205ca668c3b10195305e1588e8a982b019c0b84c0f88fa18fa5cfc16b04dd2db6268815c8d5f1a6c3574363868a0d8a533c5f70bfa271e2a088a18a6a12d2447c099012a009a42dc34506bd1fce36386968f0713d40b9476f8ae20b3c0f2876780ce07a23acc16b016a078a3aac6910e111d3e23c80a90275)))) (q (q (ReplayFast.packedGroup 6 0x358c0bbc17b1825039e06880e6801b034400680e796de05ec5b5400d851a0a5c07381e3089205dc14280d103820034005843705d20da4113835706de09340d7807b13710936604824d173a139c1bc807f039e3d821b7c1290256009c3db87fb035e0de45ce42e9861e089e6068ba9184e06bc1bc81cf134105de0738176838b06bc6064177850a0a5c06881c102a6112421b8369001a0a340f18177038a35fc38b8d7481a30034005815308920a5c094828d086e04ac0a2803f06d21ee401380d101ce078c0bb81c51afe3cfc2c085a5044e30dc5d08c2706320de402b8d2e844f073c0c28bb6838b1f343e7835706f22ea20bbcb6f16c204661bc81cf0f9d039e05e800a81a30b7c0058b7b18ca0d5c05e82df18560a5c14681e3175a073c3e64093828a00fc013400d985e002c0948437088a04ac006818502f60604650800318a2051401f836b1d92009c6348bd3195a0f6c1de87d1039e024605e8bb0809b00fc6b7400d852e0a3405e81e280170a5c146812b009a024c00581c501a200345a28c83153601440c68193000631441b585eb060e31a45e98bf519620c54353404d801a2d140a9800b038a034426485a5030626f4617400d81222a6c006800b038a03440a980e702320d5c5bd804d01190466632837706f231e45d485110b4a13a42bc81e10306309a046c08d16f5039e04881c501ce2dec18d800b01a204642718b8f1392030208cc05105ee060c0c681930dd62dbc5b58b730cce0dac2f5807716ca04345b440e7812200341a7800b038a03440a9835718ca0c6c0738717030606340c98c2702323032073c00b038a034400683570122319418d8153052e0a140e080e70b4a060c0c98c27023331241b585eb0231039e0a9800b038a034426480c10e921412048c00d164a0d5c59e400d82a6002c0e280d1001a2c9459e887301cd001e1878035073634bc37e80070cd60242073cb41061e00d40958b550b260ddc271859f019e2ca437e86fb016e3a243a581cd044e3bb2049c747018100360e2800d06360c9c632400d82a6002c0e280d1099200345bd805103062dbc4de8a9b16ee16042d28d27011b0ddc5c7404d86f227245b0400d831a003400581c501a2112414b8285087e10dc222804d0382304c6bc8a930bd60c1c5f3840518420f9c77489be809b00340a9800b038a0344264804d0056060c0c98c2b189a13bc0ba85eb06d626f40e68bf117a2160465f404d801a00ac00581c501a2014402686e30dca1bac744866b0dc2199c32c809300ee060c0c980e706ee013c17483b501aa100c046404f98f2013c5d4408d811a2f240448b96809b003400581c501a2054c0c9804c809f0224613404d80a200ac026804f02ee0dbc33d82f71c02309a1b7c37706f221cc2248297087e0a3421b8445025607945df417786d6014401584c909de05d42f589bd039a16042d281191a5e0ddc0468cbf1805046663c8bcf17da04340bb404f86d6014436f866700ee060c08c85eb060e013c5f6870118fd04660948bc9021a04645f48c3307f2041462283df09ca163a027c0510dbe199c03b84c90bd6013c1bb89bd0b4a35c4046404f8b46349a026c051005631240c18c23009a198c37e8077009e1b647478659174a022462f80cf8b260ddc1cd404f8252312477682e909120ed42c7840307be2f34082810d17d50136744866b1dda19642448ba505ee02241bb8c5e801b00ac0a9800b038a03442648449086e06ac0d7800d0cc619843328e891dd61b840c9804d06d21c5c6b78045009e164c1cd8377189a31945e88d6100b63252027cc79011a317c02d8d6119a90136224843f086e11146098c0b00a235e42f5830717ce1c04610400d80160714068800d00a2013c0268c2b17e217ac0c98c4c801b06bc015800b038a034403b8183032600346158c11189a17ac1b58bf1021a2f42006c1f503de064c16c80cf07361bec77582f709c60032067c2d903ea07bc0c98377001b06bc0d5800b038a03440a98449086e0da438b8c79001a023660f8c5f06d62f7a006c1ab00560a5c142828d021a0dbc19f800d11ce24342d282d503ca17ac601400d8252023406a80cf05d21b5400687ff100210742d2810518050dbe066890301aa034c38d40d1889204a421b812b170e2d346508c8b00560c6c16c805106de17c40d78c1b028a0da41a08c7112061fb43f7808d004e01145eb80d10cc601dc0c18193021a30dc2618c5681a33a2432880d105d117c65c38b4d1942322c1b78051063600ac2248129086e04ac0c68c1b028a0da41a08c71120626e43f78027008a05545eb8a3501a6036403b85f105d10dbe1ab8c70838b002c38e8ca1169a04ac09482df06de051c013802909f631c4193818d183601145eb8d8117fa071407d4d818a5e327207dc04d018a043403b86611ea203ea65fc04d021a01dc33286b303ed1c760a984c906de10fc2228b2d0a5e17cc18383ff1a621c72596c285051a0b521b7c36f166a2d145928cbf02a613242248297051a10dc22281811af22ce41b585f306d22cf459683d716920d5c1dd887303ca2d540e88a0286df054c65f84c9089210dc2228183032635e45b78c2f18460dac2f98369184e0f5c5e48c3306ae0dba6b8c10d1805358e6178c2718120d5c0d789b8997f002c5a68183186d32760c98c568987130c5fe4b5996de) (q (ReplayFast.packedGroup 6 0x106e1dd8beb179a31540888297087e0a342228c23017e02f40f1800b174a073c03183fd189a0f8c43744038806003462b83bb030230da201c00d077606540c28c22877701840fb438583aa0dfc702894e801b0a5c1468437088a00340fb805d00c2018c02f81e317d22e645f8818502f6073c5fe8be710e60dac7648c03178e301c1ed837f17da0dc61de8a0a801b00341b6c00f0076002a006c00d01d210fc22281f700ba01840318d7509920db419d8e07080a10921b6c0e9087e11141fe871f023205ec00041f7817e002a0e2c3e7141900362688161001a057a0a9c4f10af100360df800b04523b242688145086e11141ed800d00f2054a006c00b00f2002c031806100ba0714146829703c603a421f844504da109c1fe8119001a073c4b0886882a710dc22283db0016018c030805d0092006c0d580e9087e0a4c4398e07080a170428585810a6a12d420f84d7023235fc0fb86b10afa3bac0b4823d196232641b88cbc8233111421b83d7087e03a41fe8c331856309c5e483e307760444453402f805e3292049c31505ed00be0178c1d02a62e2c224843706ce024c0c68b5081270a5c142812b0076070c04f402f82a62e2c0178c3b012602e420d409382a62e2c09580430252024c0a2802705be323c0178c3b052e0a345dd81e30231024e04984031801024e1c28c8f012600bc61d80e906da0fe45dd4403805e30ec02f841a87f30a5c14680a106f2073c03881e300f227f21c2c02f1876018c20d4093870a024c03184028127054c5c58043028a04a40958489004d00be01783f916a20184049848985be100e63a830f191d0fe61fc802f82a62e2c021802f009201840358c01080613340b08b5118ea12240c98c5a891300c41b5822b17b633340868f4900b5100e38c8b50805f054c5c58043028a04a4095802705be323c1b68bbb06f21fc40958129028a054c5c58043004e0b7c6478bbb06f202fc5a8819318b60c1c01784030bd60d02201c2df191e10fc222840518020f9c407436d82a602ec5c541538116054c5dd840306da106e0c18b50880730ec033800a870b0fe45a8436d82a62eec0458384812704a4095809282a7022c2018b5106da0de4647806302a50db620d8c3b0142112421b808b06da0a5c142828d038e078c0e788e91402023c4d0441b88062d44045806102a5100e050808b0d690fe61938c74876b11ec09c438580ba054a1b7c7251dd90c7627e8e7d07310ba621f828d1d4d09360c18c2f06ee30aa113c183187d06ee03781ba838b2edc0c28ba0821f0c6420d40e78306065c61b40cf80ce0302048c38b070902360c98c22809b0a1414b804d038e2c945a881b3089210dc5a2836d06b22712026c08d009a16445aa404d8122002c02680cf16510236048800b009a2ca4034806700ca132459a8b41001e0a5c21f828d1af2057c4398b5503ca074404684eb1c0e14141868545168a3a9c1bb8a170ed2191450a40cf89d2033a068c4c909d2141a067c5a50a2202d42bc4091801601345948067166a06145a6408d965e2cd45a0843f051a0a4c2228b5d04c210141f3823d13e5013e1a986cc809b0284060400d809a00341898329190d01366328c71063a31b2006cc8b062232d2005c153009a013c00588731941002e005800d028e013c634804d09ea054c094843f086e1114095808d09a200fc0b0802705be320c0ca8c51060e06f4764822919622fd42028cad17a60f6c1f383bd15ed0236048804f819e039c0278319064a3192027c0e7019e003402684f502ea0734046855d02ca0344632804f09ba015c03f83791ec103460958129001a051c06880270942039c06785a1009a13d40ba81cd1e660224046800b050a10fc146844507321b640c786b305aa07dc18381bd04da06ac20281630001034607380cf0b42054c006800b009a21cc044808d007e03441ab83990db21b841cd818f173a0de460840e7801a002c0a3804d09ea04a409582df01ce009a068c03f01a1033e0a9800d089210dc005814706d201344398089011a0a5c0948285025631c41ab80cf05be009c01f81c1183606bc4e240cf976e31c4094812b19160c3c1bc87fd021e2a42046c04d02a602344398b86811b003402684f51e66002c0a9808d09a200fc0b0819504da2dca046c18f16d50136126800b001a051c094812b009a328404682df004e00fc048c18f00050236126804d194232a40058c6916fe320c189859f01210136005800d052e0a34026803f0f72089a026c00b001a09340268449086e051c1b48153052e0a140e080cf011a13ec073c07b1d650236224843706d202344dd80d106ae0ba2068cc71031e3032046c08d01a20d5c03d89b9061e0c9464540d198ca0ddc63c40cf825204ac01384a1095e16bc2aa404d835601340e280e7019e0c945c381af1835033e21f8445019e034427d82e9035e306c0ca8c0b0a5e0c1c1858eb3066e0ffa067c0e7019e0ba65b5818f170d043e03d8026819f06bc1ab8c1b183e043c067424d8016003414b828d09de089e4cf8174838b2dfc0bbc1af0005039e0e28b76800f0d5c00340d1889210fc21b844516f606bc609400d801a0344073830d1aea112421f8437088a1a7c0bb40e781ce0a5c006828501a207040058449087e10dc22283691aea089c19c817782ee30aa113cd75089210fc21b84450d3e) (ReplayFast.packedGroup 6 0x134c11947cf88ee102c3e7411d8d2e1a1408e489383520a72160c2b905822a1a3a5c6910e95223616482d49103110c21a83d682eb0e8c23b81748ce719cc091487388b621ca39dc7450e7521ce06a812e90df19cc09646e78dce0b52434c613056611140e18437045618b20dcc2b3043e06e242ec4a9095e15da400c015004a038238ec71d15091ffe15985d50a96189a3fdc5450b511fb60c981970306386a3b9c7730d2d1a8615586a08f9f0e8c0ba47cd88fa33ba3dcc51108891ede1898d0e8ee71a1409047698bca07aa3b3ce670e091d2e3b98622837306e414e4749967606545a7474785220702391c0d50e451c962828eef09d618ea391c7551a551c7e36186868e3b09a445b471b8f06334c31d45f1859e17c21d3c541074d1c662058e6c8e2f03bc1204415882a2bea382c47b1da90bb666982ed02e201ac2004701856a150a37dc51d0c4d17c62ba85730be11bae04581308a87150c31546e38296192a35ac61903460a72349c6930c451ace09482030e611ac62da80d08d4f102c57d469f88f23b5233dc46306cd19c628881c28cd70a4414182970b1d199645680f710a9198e4418a7d01e225aa330c2050b810346068805a8cab148c4e0465188ba1184485464b8406009a2f8c2b30e6239d410284b48b9715c42d745c58b8608d2201c5fd080516460f2857d03d106a61a383490351163e73a89710539162602183d280cf019c183457d80ce3cca2b5c205053913562ec84d48acf127c24d8608888b0acc222450782ae03f2261c06102e1124e0cf82b3001e39ac0e04489810e06a222cc15501f911160e1841f843e0a7220dc5750969072610f81c8880717dc25a43fb81de04ca1fcc57301590fb607b8477026d0f8e0af803f06850eee2e28732874f0acc0ab819f03850db62b5856f09690bfe1878d2e82330b1c08c42fb854e356a057c4d9015d0a4e1c58d42826b11dc09a428d85461c12126c2dd074d07fe0a181fe844f050c325413d854e089a08bc2ab022d00e601c813c848b134c6b0405b806e016a121c4cd02c1016602c870084730dfc2c484e303a6143c2b3422788be357a0e2c45901aa0aac09741bf970a2e0c225417587da04da095c47701e204da08cce7105a902060f281e901021c8a08bc461026104562a7862a81cf0b3c2b8863a819f133c4ab40c5848a09dc12140af89720bea049ccdb02f63362046c0f101e625b2015c129025600aa03fcbe9039e2e62017c0b9005d013605d800a805f07a40ba402b828a010c013400f805e0036046800d01ce00ac01e800b00de0234006802b007a002c06780e700ce01ac14b843f051a11140cb8c8b17fa2edc026800f022e07a466184051992074c0e2404d99160de4650402b832e063460d400d811a00340268b4d007a063c599400f8a220234149844501ce13d406781bd032e06346458bb717fa306c16c805109a200f40058b870036003c015807f1df20584114822b17ae170406286a5039a02bc3388f0d0ca21b94249809318e1033e0cb8c9c811b045401e800b001a013408c80cf0119046608c84c9022a00f4005800f02c20124006804d087e0a3443983fb1c0e045c1138581061a3a9c136860705fe09340c18b6f185e30ac6978c26823308e408a803d0016003c1e984c902c2006c006804d028a0a4c22281bf0326060c6318c45045613bc2e081188473003408a803d009a002c035806d00ca21cc113823900ea0eec1b6818318550eee0c18ba086db002c032828d00d60a5c0f1837f1afe21b211cc18316b104662648118837f003408a803d009a002c0df8b6903062fa443984ef00de019c601823917e22e645fc831f0b3d06fe08a803d001a013421f8445037e13b427784e9080a089c1dd863106da10921ddc445022a003401e804d037e13bc149828d04c210fc2748641044e13b4202863106da21744b0889286db13a427784ed001a045401e804d09fe0a3421f8641044e09342c88aee837f045401e800b001e0f4c2648161003605141498445037e2cb2046c183011908e608a803d0016003c1e984c902c2006c006804d087e0a34149823904be0db443985091d4e089c19a8631049a2bca1b6c297051a019c0b9887303d108e60a284c9052611140dfc22b0b8204664508504807b010c01e41158992003421f828d088a35e40df8b3303162ce42f58b2f10e62d5408b8ea7168a2d7431881150be62d042028118822b2d74597843f088a0ffc08a8b48837f00346bc818d152617ac5f384c9087e0a342228873022e307c7538c210c6206fc2f983ff022a30620dfcc210006307c5f38449087e10dc2228405182604661f3837715cd045e14b828d0d4a1d9c183411587ca18c458640d18caa172a01ec4d1037e057a006c00d00be07da006c403022a0eec006803d0676088402e806301a202fc11c8c51174a308c6268c49061e0fe201ec03d001a046403e805d00c6045c62a8c51174a308c626831707f1046603c81f6822b100c006836d02320cec03e805d00c2018c06880bf04722f346288ba5184631345b98c49061e04545f54239847206046178c27061e2d6208cc00d08360f8c19c83bb083e060408c43e3801a106c08bc43f051a0a4c22280bf00160184031825b07fa08e41f18117083f06045f443e3830230ca11cc1811855045e08b83e31102223411c8317185d))) (q (q (ReplayFast.packedGroup 6 0x18400d830d0c320a6430b828f052a05140f18c0d02d232145d78c2d17e632340e784cd1c0e12d41308c9b09d208f46058c9282d307b40248c0d02d2017c030805d00360c3430c8617087a10d422181450536133425a823b1552075211dc49b1c0e3b9a0eac49b181a0a3c14c81e3087a0c3414a844304b607541878c7317de381c274840504750c0e0c28c30847708ec5d18181174d08ee1818c25188e31041f3823b03a627ca181c3850302318214dcc73061e328a0f6c30d0ac907566298181186105a60b481d519120c3c64f41d586460c44642416998ce31ac18b8c6e80db0a64143815b02c213440e34049861a01245e8806c8093012459c8c7300920ccc63540c38a1e160c296406d967e012616f86190532111c30b829b087a0a3c21a8615052a051416b8c13097a0cb406185290b7a12d426b84f306520124036806900c60c0c598826103da2cac59b8b5f16ae08f40ea813f13e627bc4fc81690ac2179c211432998260cb418683250aca2d1a061cc1306520cb418684d309a2126c25e82d70dae17b4024806d00de018c5988b3716962d4c5ad8b2b09be030c5ab850f03aa126427b8b5e893304fc2da823d09321aa40b44c139672304c5a7830d17a3018c2b24b39828a133459c45298c32185c16f8bd0877719b41dd85288a3f147c002873289ef185c30a84f707ea180a60cc4bd065a3d024c4c6170c2608ac4c44c13864e328a061c61905320a3c30a84f30186078c2bf4b398c32185c16f8b3898230d747764c0d981a319c1928c84981b0c4c18c8c6a98170dec4f744bf897e0ee41aa82e6897712f425d8c7c86df0d54260836f073d1bd637a869102791106231844107b52dfe06a81dd10e52dbe2a385ac8be318542f84a3581de3b5413388ac8e8308ac51a44e789ce3bea33bc35d006a1d0433b4a5782ce03dc6d3419196de295a0bfcb7f14ad05f60bf8cf31a0a05f467f417f82fe06440c38dcc82ff37740bf8e1c8dcf0abc3734c0985920ab416a4c07825a300e37c848698030ac431344b7889e11b425b8d2a83930acc14881c897fb1a8477a813697eb0a3477a812a97e30ac42a140ad8a6e02b25f6c0a90e192fae151812e821f015c08743f9834e0fe2328c4530ca10ece1518d588417082c1d948a1852e003c28e8285038d03ee01680fa810322840404be980ca3c0a5f3cd0b064a34625efc863081e275207cc41701f12f6e153813097af11c4239846d131d2f4e34481c497a313ec25a4bcf854e04ba5e6c2b50c592f260bd818d19f114260a28bc8875b142470384ed1aa503761d680dc881b081420645d78a8a175a3a4c7490326065c62c4bc98292070a5e3c4d10ab12efe06a811e92131154228844f12112eee15f89f8976f0ad469a862c8fdb1fb45db8185032a33da5dbc7ed19fa06046814bb188ce0d9a33ec49f0cf92eb65d68cfb02f633c25d6c18d03063722554c2291551080e04d802681bb080c06e43e989a20fa2554c22b07b52446229845508a22442206c5d107550f3e206840f082e2aa21e5c3cf0795248e2298455089e248a37fc2b30dfd107e74e8136844b089420f4ba9974222c420488aa954f104c20b8aa68c9739d4325829c974b215c2098984881b22c420688909743103c2098af6973b12c4254860897332ca45cbcef507d92e3e25884a10bc12e2e6ef86311bc52e1e15f812a97072db42ef80b096ff09ac45a4b3d886e2bbe59e800e8fe711947688628823b07ec0698aef0fe605fc08e4aef83f60a8c069870515de085a3f9c2c301de1fca5bdc27310e51fce3f987048ccb1a1c1464663853a091c0f145bb8cca198a106c20d0b751c5e15d871696ef132473d498989a61772332c9890cc92dce09281271199229e07788a692e30af44b8491d81a624725b7c14f13b11a0e3418b6d0c4d047615e847b01de047409b45bd89ee16f25b5c0d71a551c5e34b86c70e2d280615d82c3150d1c5e0fd82670e2d0a96152862288ff129c793421b84ce086a225c47f0895195632a8acb13ba149458946559402148432a4a01940227622ddc5bb08352da615b829c96cb07042888b6189a2154254dc2a315362ca25aec5390a96100a5accef505190906133824096ab118c1ed4b518546034c592828c969b2a4c31343b387661702106c4b1004a08324b8c47512e12d2628e8b458b86188a48ec0d71239045615b81149537036454d4b4181e2047a59ec51d182d2cee1588628967313b425a49cb8c9e272a453c2bb0d86399c11f813302ca02840f141dd914e1a2a043c1dd010d2cd60f18165047d2cb62688b2c9667081c14e4b2f8386010c1214b2d807e058235ecef50769086635e821896530a8c22d80d9025d0fb615d83ec964b1a2c35f821695df1afc34b4ac78336005a54dce7f04351d2e23082ab0e96045a549c1c7038628d60218108942f1c14506cef50279106e2b9841a84633b7c1184a0b88f60b0c09b45d7856a175c232862c876b0b0c1da4415916e10545554a018a4e2b1a4c4c0f301de26224e4c4ad094a18224dfc41d07523a624ddccef0c7611f44dcc4f90c1122860a4814703c9190623e86408fe71fcc11f4231846222840af499f9cf2057a4b8c5e90c6d24361d4841d1207118c1ea48e7855a3aaa2b5c6170ad514662318eba810f021c28c43b18762112a456c697114f1a1408f48a18462) (ReplayFast.packedGroup 6 0x314c0cc8b4680c3065c0ca8b471d92314a029c02f099a014c089840511022624629819303022d1c618833b07a1014e017804902d21334030810f195600f45c0859f176618641788617087a110c0a2805309de12d40ea80670bd632cc44b8bf683ab0a1c14782d480a700bc6578169099a01840878cab0a3a01740248299051e10d430a8443186207940e8818118a60dac5ea83db077a287c4ff87d10c62014a030c4cd005e01740b480490c320a6430b828f086a110c0a28ca703aa32ac271850f00c212d427584ef196630c40f68b8103ca07440c18181168e314c05c8ec906d62ecc6578bd507b60dfc1b841ed827e130416c861506ba0ca436a8eeb0c9a139c2f38ad480c300bc653801507a60a6414381c7051e01820eac02f194e133430c82990c2e0a1c147814509d212d400a83d3038e018616a802f00ba10d4309844306d61d045ea83db195e0ef430e8822805f01740b486190c2e05140178061099a13a425a801507a6043c14c8287038e07541aa880883ab07540448c3d030602e45a941d5977a0de440c410f8c32184c2d2855080c30174030835506ae043c660803d1711043e017805d00c20d5c30c86170c26185414d81d5007a134411c8b631df2043c1bc82f283ab00bc02e806106ae0a6c26e835503da160402482f706f207520f6c169073a330414d807680c300bc0b482f10092184c030839d04b6330403b80890b3a30e45688a9703020d0462c8ec903d9096e0b48061073a00bc178804905320a1c30a80770536022c0e3825b007e267a12dc25b0682165c54b40778c320a6414786150aee15ec27a81e280c300bc02e80490b0201842d8803d171201dc14d8b6285ef13740248bbd00a213d40cb819516562e9c3b081bd178a2e6c3ae80588537022411c8185032e02e459b4239830a2dc203bc4bd09ba3c9421140618b6201742c08057006a00bc02484d100ee01845dc80891871018602e8169009210d430986150886060c0c08b4f18b23b2402f8385198e0f6c5ec8eed077a1b645618ac10dc219141cf405780ae0de417f4051977206145d1402f80ba05a402486190c26051401782390b020144665803d09a215645c8835700c2331403bc4dd097a0c72030c6171012271c27f8a9880a300bc02e804909820d540308b5700a200c477686df1d12199c39c829b0326060c03b8c6118820dac2f58be1021a301214dccc509ba1d6a030c05d06aa147411c802f02d216ac2c080490c320a6430b8287028a133420c82f506f201845e04239805e01740b4839d19960d542ce8ace80c302e40e3402f80ba05a41bb823907360f741ce8cc10b1a2ad40b4805d05e208e41bb839b00920f741ce8cc10b1a2a7c1a08357171a0a6c24d8299051e0bdc030802e853701741ab8169073a2e3421a8443032a317402f874107b60a6c66783bd15b10e7630c861316c10e6e0b4805d05e208e41bb80490c32185c21a8613088605142c0839d007a13442ac81ab09760e6c4e387f10ffa0d041ab819516ea017c76483db05362e4c1de880c873701741bb803d02d2186430984d10ab206ac25d804909520e6c1ab8195032e06145ba8b2716e2017c764803f09f20a6c5c98161172a0f9e10786b0873701741bb803d02d2186430984d10ab206ac25d84bd00922a441f38eed1d120e6a25dc00717110f9e268803d006e00d45b383e700be06545ba439b86ee012437e839a873b05a402e85a704730ddc30c8617028a13341ce84cd06ee186430984ef047215441ee82f785320a3c0f282f687bb0d542c38ab485ef30f42c981d1142108e602484ff154101760b480490c32185c3098615028a31ac02e8c73099a08e463b85510b4a31ec1bb8819096a13ac27f84c7190108e602e8c7318d6186430a82390b02161c3898c7a847331ac2628c7b06ee131463d84e30472017463984cd18d605a402486190c2e051417a83dd06b21d445bc86e905ee014425d44c58472147402e8c73099a186414c8617050e051427484b5002a057c0e380891852060c25dc0b9167d0f7602e8c73099a05141ee84d709d213bc63d8c290a1e3d121eec6190c2e0e7640c84b485eb2ad454887fd09fe12d211cc05d18e613346358049028a2eac1bc82f504721b9217ac0570c2e185417b82f509ae13941ef8603190108e61bc86190c2e184c30a86e107ba0e7411c8c7b09d212d4179c81b0c8a207202ecc6b0092137402e8bab08461ba439f8049032a065c2d08c4b167e3b2425d84fc80bb131426e8c6b009206540cb81850b42312c59f8c2900ba3b2418384bb190213f439b8eeb05e601641ef876317dd131e3188aa2898b31ac1bb837918f62eac0448499830a30a2211c05706f21dda202c6170c26176a1f3c6190c2e184c0a2803d09a22e2425a84ff0aa1014e30c86170c26051426684b509d613fc2a88052870b12f42628cc686cf08a40714329806a3042182c0bf17190a6e1aa835717ba00f45b3425b832e2d4a121c59509f908f625e85b509fa1ce47448757183219bc17385c90a3e2d4a11dcf2500b107b630e8cc683ab2ef463b8057097a0c1202fc045098d012602f804903aa0c6c18a8c6a83ab2d1c1878b3e8093017c0248b4318ce0c9c6424169888e10d41b4803d06cd017e024803f00be090c0b48c0d191905a602f803f04860124606829a80bf07b402e804900be)) (q (ReplayFast.packedGroup 6 0x16e16f8331063e38d202cc0bf02ee34f2029c24b0ea50146288851503d1012668c818f19e100c61ca8391152100be0c58e2c80132ac43228aae800b0024017848d046e01bc27d8b39000a01cc024828f052a00c478f830b06860fdc1fa841d17fe097c07d836717b100be00280091672065c0c18c38801300240178c8d0063065c002402f800a00246338031005e05a40248145099a014c64884c106aa3bb436c874500a206ac02d80591925016e2c38f4680a30024633802f00a632441aa8005006201242608eed0daa133416b86190c2e051427083d3002a12d4277805d185a325c0c3822b189d001601781690012012430c82990c2e0a1c0a28005099a2ce46338b43083201440298c91038e0d5402c8c9305ea02e402f40598c32185c27488090969014e0048b3918ce133401781690092186430b8615028a00f41ce810f16fa324c1ab8809096a13ac27f87b5193501460048005167200bc0b485810b3a0e746484005801200145a18009191a01440048049005e319c6468053192201645be816900b6324c2d580b907ba017e1bd8bae80b700246468053011216c403b4059897a19dc07a8051192602245d740538012319c25e802f02d2012401e839d00b22df42c081ab006a0d5c1cc86d91d123a3c39c8659175e01440448c9309b213f2028c185185900160a2800500a2014c5a984d10a52017a029c06300a60c14031806700b6014c65c81450c2e186416f8ccb09e612d42698ccf07720184017816906ae2afa029c2df0c32185c0a284d10a5212d4279805280cf0b7c30c8617028a31dc63d84d109e612d2031c14500c631dc26885290931018e02484d9005e163425e84fd0e723a241cc8145060a00f426885290471018621a84431102044c1ea405b80c600fc02d4051800a0b7c01781690092186414c8617051e10d42218145198231cc5a7803d09a22e2429484b506ae30e42798cc503ca07444fd833705fa060465b8a0510d63164205898907aa280a002c04900a200140308c73017a2ee405f80f517110186031803f00c231ec02d8499028a185c30c82df09e612d42698c6f18fa00bc2cb84b900c60124246823700ce14bc1838bef1902136c2da83e50e79019e0ca8c4a80c300fc030806300b501860a280670a52134c024806119ae02245e180f5017e2e4a030c14500ce14a42698443086a0f5401783550b2e14740b4806d0b56018465d406d8092111c21e84350886022455f83b9176a03d405f81be80cf00bc1aa85970a3a0b7c0b480490c32185c21a8443028a014c27984b509a606146218067186a0f541dc85b11579019e6218063086a110c19b822117960f6c701405b866e01f2029c1851881001602882df005e012430c8617028a2d3c5ab8b3f0972165c27982d706aa12d42698b5b00a61d6c39c87371d123cf438a84bf05ce00145a583bb092a016c02fc185166d016e279848d00de08dc18583df07ea17bc5af4053969e137c26d8b3716be01bc183874880a300bc02d8b3f06aa0b5c5a784d90972161c2ae851d05be05a40248299051e184c14a844300a619dc2d58a07164e2b4402881e500861d24034852f060e02044c480cb16be2d6c114823d0b8e28f202dc02f0b0e157428e81690092017c25c85ab00da0d5433b8a97066e014405c8067170a134c02d8b9280a3157414c828f03d206ec50381d300a101b62c3855d05320a3c03680b903d206ec24c406d8a3a0a6414381c716f20d640d989c280b7016c25f4067807e057c0d584b9005e01240338b7906b202bc39d80c280cf00fc0af81ab09b212e4017804906aa030c33687390eb5017e01785870a3a31cc1aa8c730aba05a40248435088616ac54b8337196e017c2698cc707aa01861dc8abc80bf01240b48a970aba0a3c0a2852907c630e428681d1140d017626b84e909d613bc6498c9b185a143c2da813f0c99016e7448739015d014e0e681d103762cda017c009028a321459c8ca3005e329c2688529060500be0048c851672328c02f8009190a2ce46518053195e00bc0d58c6b097a2c8c024860d00b630c4246806f0a5e08dc1288bf7196616d426d805d1956166427e87371e7a17bc1ef83e50612327c19b8197168d017626d85b5097a0b5c2878583015e178c39c87370c6a18cc3368e890e663cf4061852b028200140a185ef06a20d6c31081df0cdd016e0048c851672061465140538012321459c8ca3028a134c294898918620624629402f8012321459c8ca302d201240178b8100b2329c0298067195d016630c8613178d014e63584bd06ba0ca474487390c3a014c27b8cb309b6090a029c5c318d610d43098443193e0f541dc8ac0805f00246428b39194631ac024803d0086177c653815f041e134c657805304522f542ca802e80a700246428b3900be328a017c4bd00b6034474484910ec9002602e802f00a6328c0308caf00b2002202fc19518a50166024803d09a2065c0ca8185168e314c618803f0ec2017c0368cb307ce2f52004c02f194e014c65181991956143c02e8061195e12f426e82d90092065c0ca8185168e314c6188761196616d405787390e6e3a243998eeb00b6002417c80590cf22f541ef8bf717d22eca0ccc02f194e01740298ca3097a13740248197032a06142cc8b4718a630c43b084f5196606f411d8bf680cf134c0af8245007e) (ReplayFast.packedGroup 6 0x863fc801b0952128404485030042040a044c015003602fc02ec2e106d206ac058402190620e3c1cb8814803700540878830802b20c40108307106202e40448021004a14742d3805d0206006c00a807c8113147401285ad0042022202ec7b30fde14943fa40218942005402e802102be000a010c2ff095e128417a855500ba009400a8021013e06d47288e4d1a7e162c40287bd011e1e720dac025060612bc25082f50aaa305c217863f00ba0b7c17f833d080e20c4182859510721ef423881b505c50c160128e4f036216143de430385ea0c1217fc0fb05eb0bfc02e80150942057c00188310042027c01284af0b5a156418488090f8a1e8417a878d011e1b4c1818d3c86130054250815f00060cec184818705e90c26254801b1e662f22181c4131041017602e883085ff00942d7429b85320a6a177c3190666341a0efc5590b59058e5e48002804b009441840f59b82060c67540b990121e843e282fb1031009607a802502c603d417782ff08e20c0c0ef82df0f1a1e843d582e7080e02e420987f910420cf423285a5182d0b9e24382390e4e1f8c733818705cd0c1e18387fd07261fc2183c38b071e1fba181c2ef00b90bfe07a80251089061e15681868227104c08942f988e208e2177c0f5021f043c0bbc02502c72114322883e81eb12a425082df05c203d442e861502c60c142338bb106d2147405f800f1cde11f417f842482c720c402f885d0c2a03d40bb816305de1474210847d001e39ba177c16305de20c46a2830282c720c41798177106203d41778163080e119c12184870e521a2440487c5027a1e820d5c4af094206ac2aa417785f2217430a80f5060a05dc2328aee860b0bcc41842f9906210bc17782f9060712bc2508555182e0bca17cc4a910ba03d423e842509420b7c1708edb017e0bfa179c2f905e620da17cc64910690bde050808b01810bbe17b885d059e185425484a105be0be417782ff8a0a0d02177c0bd055e067c17742f9855e067c16786150952128428187f9020602f4177c0bf05de078a17bc4af095215e2179c649107d0bbe25484a10036005400582ef03810b8e3ce82a708aa300c098429b800a070a0bbc2e105c600cc1e5817684b70a9c0d9813084970ac416a42158a4a0bea0d5c4670aa5062622a823882f30aec0bac0f702e9058e22a844f0f35040e16f81031a2e0c4c0b0c3211a11040e16f8e3500da391203bc87301aa19ca031c2cf0311016e69082fa804b058c400805b004a006c0b08bf102f2018c03b825b020615742b8824b1b66085407787e880ef08845c7807680c720043c7877b0f4e2e94031417984862fc40ef816300b6101c210848708fa1c9c68e8e6710321eac32787d682c3058c02d892302c2101c12184870e521e3441f87a117a620820b0c163094212c42ed880100b605e403bc4a1002a088424b816103aa000c71d8d8f00ee392a0bcc16300b612a4012801b0042096c0818571049602dc0bc8d6b1c42073c3eb402f831e00ba0b1c24300b61284012801509620b8c14d82f301be0f6c1eb81ab0bba101c0b18bf10006077c24387290d120bdc3ed87b1027a1e5a17bc14f0f260ecc3bf42f58fc6053c3e242f380b6009400d80210442096c0818571016e1eac40c87e90fae1e3405480ef1a910a6e164824300b6128416f802500360054010842f089a1194231863f1a3a18f42ae80b7053608840818b9d0e6a10741d6840700fa16c424380c10a3a1c9c394808b1cce1bbc17987a505261e8a179c243042a0b9e76a87e88537090c2508025002a12c406f85dd07b2101c24387270e52399c34487ab042a0a6c76a82bf0c9e1f940958497101d0a6e3ca83b30f950a5632e872d090d0a3e141888c84b70b2431f863b08fa2e72125c2df05c6101c5d4847d07f9090e23784730f4908e624386f90765084e74e848680b708e402e8243092e1e841078025002a037c08784a109621774125842100b6075410784a109621774012801501be006c0b0878d0766034c34586851a6236446bd80730426048a125c2e316a9091615f8bf4848708e43d0878d07661a2c34280d308aa1fa4242826703f6048c0c68b50847308e43f482210fc508e612182390f41090e02e823b8a8e122a11cc78d047601745f887c7055608e211dc23b00b908f60798b7e84770a9c11cc7ab08aa0b842398ed50d2a1a24439813101160da42318820845309a40a781fb16a108861368c0881230d140548090842b11cc3c287810f0e07b6327834501520e2c38641df88aa11443cc41d58f1a103c41441cd856e1514313410f88ce043a0dfcb290eaa0f0a0dec38d06c506ae25084b10bba17840ccc465032b151460b41898ae207a20c3c26d1aad05de23283da82d337440c18cf482830b842a7809d1d0904fe29382fa82270354603410f85c2347a07ac0f501f712a4250850481eb0b7c19e805b80b61fe2061c18f02f6388a05cc831082e1e32057c2c71de1016e00a801b00b60c3403e4089894212a42814067855e3aaa02dc05b00cd01de1de82150fb9019e16f80671a1634441878d1480cf0b7c033831b064e38da033c2df1c760c54721405b80b60b7c033406d865a1eda033c0671a0e0c5c684406786460c44687405b8656016a031c0d51b1d0186050813480bf017c3fe83951029017e1c5839110090176404838b1031))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc40f8025180206341ccc3990fc1009624e840509360ac417f881f07ee1e7c2a585490f86201c047802501aa1e2a202c82f107a192441943f787ee205a201c4cb0b610fde417839107160e3c41988070a7e1fdc1fac5010b610fc629e8c00828b11940a2862487d71e7c4178455024a0b7416d861108e210b21f3c6f506bd0f56417846d05ba0b641ea43878c9e02a41c34399905e1e7c59480d90d161c1c1cc43e584da239a197c79f024a0b7416d832e8757119431486250502152429b82e706120eac17943c7878e1c243488b2887c70ebc33043dd8ad20e6a1e3c79f05ae0b7406c83c6870f3aa41c343d581ee0fb476783f087a7103c3c543d18f16104c40f43c9904e102440f43c58c8e20ca1ccc2d705ba113c1e0433785e61f5440b8391066d0e362b6838c852b11bc1c582d905b60a541c043838a8620ca1b0c46504a50cee0b380c4804b0b5c16e82db004902ae16e82d90155009622b8361004a0f0219bc2bf06750cbe3508461065d02ae19b80aa867702a419d43678e060efa19dc2d905b611e41c1813886730b7416c80f707d61c4434e83ec81bf0f1421483c88187030c06f4043833e0a0410381c31ce6010c0094241851a1c7c120433785b60b7435c432d94b22bec2e38b1683ef0b24158846703ed0176167850c8017002c02e431f80160cda0fbc00b03ed094e0058252863b002c19c431980160cea056c00b01590c260058398860f002c1b3430380160cb202fc00b00bd0056005801485ff002c18f42f580160c72179c00b06310b9e005830885c7002c18342df80160c0a12bc00b05fd090e00582f48407002c179418d80160b9a0a3c00b05c5051600582de81eb002c12140278016080a009c00b004d003612b86288017002c00986130956128c0a38145001a0b4428280888017004c07a800a829302ec0f1401380160abc284851d001e052400940938126060c0c68d4e8797053c10e43bd8f06334c31c43bb82aa0c8a1dcc45d068a10b2084c22b02110cde09482e3114100be017800280bb0b2c0cf81e302d6184c15b805d05c604a4599405d856e184c165819f11423afc02e432b88120caa0afc45b02bd01b6192806c8297052c19b439f8b4a2dda020c041018d0d962658f0485330a2c14c408586ca021214dc28705350dae1658662841b052c1064311859e26ea0dcc00503710896002822485330a6418840ad88fa3b140568366867711f41b3863c867311f4129c2b1059207de1b5863e81eb0adc07a41498292052c30a82c9053906fe3098b6883030b3c14e400d801a002a07ac5450a11027e1d181be804711cc76a401f81de2dfa005c00b058e1f4c0f787c0803315fc2d64013905a004c41d400b8016185400c80131059006600586131075004e32288408017004c0a480190296007c01182b1053a003c005851d0c56027a011c7c101ea008c0a48019029607dc14e4023855a03d401180bf094612cc0a285dd030206cc0d88d3681eb03d40a38149029605146bc829c8303187441d4023801e008c73a4169877205a206fcdc9030a383202acddd035e34ea011c2ad028e004c00c814505a602243ef80f5017a02fc03e830d06760ce40c080230026037c0a38055029e0e7c0bd8d8280ab051c0a280031aa237546b98dc11a52374c6ec8379039e015412940f5855a1f7c16982ad01e90606135878881eb051c0a283bb01ea06040c98ce88777008c00980df028e053c0bd818d073e337a006c14902960abc284800d05390ee60c6817b1a010eb62f48240862b0eb418a8d8d064e362218ac3150636362a1d6cce319c20c3c672411d84d604721cfc7af0efa034c3c8439d88e611ec23c8aea848307ec120439b8a620e6c753842f08763a2c141851a873709fc1458e8b0866146a1ccc3091d810e362fd8140870b0e3439740db870a036c44d438587220e5444a437f83d20c140f1437183ba1a821a8c3510d0d02b60d380ac86db132c746436b865a18f21b3c5fb0bea080a1b1c55d003501760cf8e9b03c639cc02e81c086b722b409b43519cce193a1a6cbed0c9d06fe22d80d9037d0cf607887ce866f13ac2df820286630fa4058432d89e23a2c288824286570e8c23683ea865311cc20f8486810b144c042834c802b00545db4323802a1b8a190c0150c950c7e00a87f2863b00545ae4319802a106a18bc0150be10c4e00a858e862300543354309802a100a183c01514cd020600a8080860b00544ab40cf802a033a181c015138d0bfe00a836c85eb00546a042f3802a14ca173c0151a690b8e00a888e85c3005477f42df802a3b42121c0151d95080e00a84b4804f005401341d583aa35b41bc8e4683ab0ddc1bd8d68836b266c4d580a91279057e06a812c82830b24320405f802a025c101405d802a13444ab402b802a00ac005401180223c22018c34f07260e2c0188a9e804b1c1c37840218da6108200ac05f002a20c4012805d0282008431f87ab1012090c23e84510f420754173878c804320c40af802080bf057c00a883100be050402e41ab8592092a0bbc2c70a19057e418805d002a0094087c5450b59040e153887281f703ec6ee819319e503ee0c5818d1a0902e6161812a81131d340c5818f02f6386a02ec17705e5008641a86471089006e164863a802b005400d8834802b160400a805d017e0b7c01080fb0681) (q (ReplayFast.packedGroup 6 0x59c6c1453b833214e60f789cc8a6b11542268911063a244a299cad5092e29aa297caf31302228c76a849714e914b64318413139d14ae4f583b311d9126624c886c8a53256446583b310a5141e2a085068a3f0abc137888c8a3725cc20b885685c3239409e899c82b3051c1ea81c701fa068c1708159004d145627f85ae8a27229443a864f10b1143e474813d134103e655380f9112114262098a1d139e14160f88afc89a322f40f888628773183c1dc448d871613421d6c5410919086e151821a857b0af41d6444b856e112a25bc40f096d0eb607983ac8a070f7415a84f9031a10c4313853d04860c1c33044fd8716228a27dc0d317f913e615a818d0c5113de733864f15e513d6544817115f908e6468823912bd13be209832889cf1ffc183411388a2044a18cc1a30631044e047811288930ad42ea8626823f09a408f402b833e00aa1dec4490cf50bb623e8497077905c6209832e80d706ec1768c15098605c4213806b00e113960dc822b0c4d138e46086471179137e2b484c089bb22fc32288c082e705cc3c184ef0b5113661578545039a071c07e828b02120b5226bc9950c8e266226aca2f0c8a28b214dc2df0535134e5318b5112751346237872e85f324e453082f91641131e5568649155d111614d82af088a0b52262c2af0af6185416482d503d609bc0d187b889830b2418c44bf8c8a2b4a25ecaf30c8a2bc225dc413157d12e620b8008896b068c33844b38886191445f841315fd07ae2bd815303d512c65168649145512be45e8649117d0826745862708ca34ca021caff0c922bf2015c16b008600ac14e4043841205b402144ad844a0702070c36d01c21bfa255c4550225120679f84810af112a60e384a30aa1129e59781c680a30b1c0cf82af1d06128c0288550821b363c68a810d1b65128e0e384d1038112861e3845689333b544f7435f868a1144368849906bd086e0fd80d30435127e20b83288933022c73b449588fa3472248c47d0a72152c18b83071d8912360ab850109a9122e233801487630bcc056412982520ec2240c1a3038d060630a819f030101960328e9e82030c5c04040ff820203fc009445b88e625d222bc54d0a76009a038c0710d960d020b0cd1700da058471a43af875e1702225c5451ce5110e4608413160110f656d84131145081e10381be88030bc4200443582ce08fa219c78319a60502214c997084719244ca441f933210763228996883722c41d98a528823014c1e3825703c90216042844a88170b9c07344058bca02aa1fbcb070c8e2c321f5cba916090f9e12b85ac87af179406243d58a9614e4013425584aa16fc4dc42dd85ba2c3a1e9c2a302610f4624f86dc879311cc237897c878f185c75f4025804a195a1e2c0250ca50c2e1858340877f288c3278ae48737147400784c9055e019c0cf8f0102ee14d4277857d004e185c029439985760e1e07780d517f90e16230828c87071914586436788aa24aa19cc47915c10cde3248b06865f03bc19442dd8c8a2c2a021c2df00850b6e27585ae85b311e42af80a90c9e3aa41c242d784d6053c5c5429588e20e2c1a2864f0152158c38640ab8e2e3b52012c79f105e115416d82dd004a210c23881250c221b3438183eb0d2202ac1978bf1100e0b5c09e87c3032a073423285c3103e0f441df402585b2157405582b1004a1e7c417845505920cdc41983830ada15a440382ff0632205c1e48294866f0b2416c80ab004a20bc3d48473066e129c25682ff0632207c1e4882707320ce459d87e705ce042a16cc02505b20d9c19782c900360c6418485e50f52209c1ea87e686cf02ac417879f17e20d9c31f842f032a305c28e8807102e0bec3e143678f3e20bc22a812505ba0b6c421861108e20fac36686910e0602ac5f8880705b21e7c417845505ae0b7409e87c3032a07343fd84650b86207c1cc83bf082213fc3fb42d9815620bc3cf82d9065e18fc00d842f08fa272460b82f50a3a14dc1b38807102e08543e14367905e1e7c401881305f61eea197c843078a20ba16cc4a5095a02ac4178bf104860e6c6008c170b8610cc232851b03460d9c16c8471065d0d9e1e8882e865f1e7c4178455024a0b5c16e82db05b218443668367103d0b663cf882f08aa0b5c16e880b104a1f241df8755027902ae1e3882f080a205c237879f08aa049416c85690c7e006c23e85e5107a183c41383d301550b6601283c705920c644178405102e11bc3cf8455024a0b7416d832f090a0b64307842d104e1a7405587a90bca193c07387d485b3101440b83c707ae15742b887d90f5a20bc23782d905b60e1a1ebc025078e0b2418c882b105e0cbc242881708de0c243d683390fd50cbe19783c7907a20bc3228842865f20bc40b846f004a1e7c22a812505ba0b6416d82c9063220f430786cf085a209c32e869d07021ea42ae83ed06121f9a17fc2b105fd00964178025090a127424d879f08aa0b5c16d832f05620bfc40f8399180214742a585490f860f9c40343998f3e20bc22a85c3031a0f1c3f0432f905e00942428481080e1e7c22a812505ba0b6416d883d102e183c322832f0d9e210c066865d0702157431f8439085e11f41eb83c8804b1e7c4178455024a0b7416d83f7004a205c237883d0c1e3cda012c025093a126c15883f105fe06341cc881e804b127424d84050562) (ReplayFast.packedGroup 6 0x112e146813d1279108e2a2886886bb061c1ae43d9830e29921afc00b0176112a1aec28d027a26ca149c0ef057613ea048c019058e1144149835d08fa19242118cef092e18f449b84730ae62a242f283071cc203bc15d809109ea2ff419485d9019a101c1ec435d8526186c322804a8527006424a861b0032191449d841f0526279429382fb09790a4e23986450c360b1c22882af00ce12f41c584ab080e12cc1498187151a3b5407782bb0d2a2ff434486ef019a045c1af808b06ba2204249429388a20e2c25584b9080e019c0cf82af08e60b1c53183b30d0e1a3473386f31daa2a341c9808b017e0a4c1a1851d094d12ae239848703121c9c5318e67030e3b545464411872a25fa1c9c19f1d722284251800508210b863238936852f1914035c6471639006600c8a09003201ac14b8871072611f41b084970956146c284895508a211cc17084868a370a5c00c838b072a284214bc393052e01aa1c9c06b003212c41c98a2d142623bc09f89a685c31c9c3948e670d123b541704393892e11f431f84df059218f42fd85f5055e147c28382df02ae223405f85b10d4a14040b18393071627f2035c0191412114400c806b09ab28ac3238a2e80d7006426a82b1145e21c4477895500d6269c047813d054e1a1c346868b1cce1aac35f870513ee0b140c382d513da098c289c14f01a6136610b811f843a09ec2e186fb036d01ae161847110e2066450e841300d60e2c509406b8652062407789ed030e27da019c45108aa243a00cc0330032114426c89088067244400cc06b0066006408f82970a66227415c897b09ef11f41b080ef097613161948e5f159d047e0358ad50033131408f8033003226540f884ab1291131608f847d0c7e1574019849706c2006415f80e1098a1344273c39512311346480892102e22132262c11f08fa18fc2ae80e108e6006401984c5072a125c25589e1027a1a1c7338a731daa22f2262c47d06c2131422284d1057e125c27a81f10a120cbe19789b4888b11f4164863d0bf617d418e843709ce0f540d18444898b125c23e83610956134415f847309ea07c42848189136112ae23e831d086e18fc24b84c4823f01ac4cc8019006601ac49d82bf09c6047c369818708862a340778329072a2c7a08fc11f09c500660198019052f11f431f84df0a7a100c1f8401980d62664019806b003212ac27b829710cd13de239819908862294289838b042512ae3438e670a250066035801909550d36546834d13c912ae0f789e480330afc019806b033207342a28443003213dc07784ab065113de0c38a8c893f2934234c0d506b5006669986050031107656982418c922b3a019c03300d62b5423e82c9092e18f444e85e503db243c55b8a6b12f6193c15c80ef04821a5c51f86c7055a07b416a42118552149c307813d011e1a1c346874b002e1aac1084297827a2142019c033052e10a21d6c9e30c92278214bc06b0066012c23e82c90c7a179424b84af02520eb41568473052e2a2a1d6c2ad08e6192454482979daa03bc34b83ad05a907b6131833a825311cc0488a6101562a2a048c4730c922a240558a5e80972c7c3248b208067024401989970a4e260417d88d08067024420f847d0c7e137c09482ad05da252430a854102ae141c0e1804b017e0a5c2d884cb0a021bfc28d8bad0066109a094c1290a3e2522094c497083d024604884dd08fa18fc2ae88a301c311cc0f6409180d6038429c8091055a0ee423e82c90c7a223409485e504c61a5434b86890d8e04f448080ef06750ee62398a8d12760d365068ed4812314e427b847308fa0b2431f863d0aba179409486950d321a2432e813d120202ac04888f2825311cc1dc40e180d614e407084dd08fa18fc26f88630a3e15040ab8507017e16c41768501083a058a070c06b0a7214ec24f834d08d214bc30a847d059218fc26f863d0a82055c2838099009616c409480e08a5f11cc49d8a8d1daa1a543448b21038a2c0224fc2ad08e626d44f28ed501de11f4164863d111a1a5c2f283ad84c61b1c19d434d857e11cc1a6893b08fa18fc26f855d075a240476a80ef0d32127c32e809112090d36239834d08fa18fc26f854102ae176428386ff0116033409686871cce0ee6327852e869b0afc54680ef093e11cc76a86950eda1bbc34e820f16420aac5fe84ab15e60346093834507720d342ae85ad0a3a188c42d85b701a114ee29c84f708e611f4164863d0a3e17944da80ab136114e624b818709ba13de49d811f823e298a25ac18909570e2c579411f851a13dc343406b80d6191c56784ab00d625ec25a848509b2047c0f789c4823f2afc44e81cd0a8a243c2d685b101aa13a429c8a6b0e0a03bc34b8685023d14e631781870c0a15fa25ac06b095625ec44e847109b22afc2098487096a1c9a26cc97b113a1b4c51f890f07661a1c25ace670c9e2ada255c64500d62b4a24fc393093d01ae0358647132a0a54576447f8826062220ec3930716222a17ccef50e0901ae0358857052a228a0aac2f90652061c0778a8a80d701ac02dc471083a23444c0838b00b62e944c28189022612ac4af89490116151407e815509b1016e158819908ca016c4a4422f8a3a0bea035c6450c5e0a54578891b0a762b6c06a8539056207342a285ad0b6211fc27484cb0bc215fc0c384b514ea01ac115822f04d2))) (q (ReplayFast.packedGroup 6 0x107c1c18645097a103c228838b095624ea205c3dd081614f474544018da6250a1f8c8cf009e260a118c38b07e10806156810700220804136823085730e2c2734269857209a21ffc615059e1acc0cf82b300c61dbc059831f028e235c19043fd809e259a1f8c39515c506360e6819507ba0634217856d0c7d09560cf82af059218542b8805d05d218ec12a818087ab0abc0cf81e306d605ac18f404f824a0e8c439815f01aa013a1e5c8d1051a257a1dbc5c316750e9e4f480d311d10e8620d892887030e2c573437b8bae09d6480835314f109a61348434809f0f0413a804e86a719fc344840f08a20e8c06a815f1aaa0d4c1e04375881e2d021aec9f31daa2542197c999011a25b42f48dbc85e311bc22d40198032009444e401985e200944bd80250a6a0064120853305762b5427b8ad285e3006401282978c8e2b3a00cc025113a009414b8019092a2b5214bc471052e006401282f109061214322897b121e2b4c53582b1048e3b540778eab138a1a5413182a70d122dfc03586d3157d0bc600c818708e2184414b82c7004a120c322890f15a625ec0358a3f156e049415180d30c260ac412382c30d0e1a2c1c78eab138a399c3ba86bf1532098c59e814f076a087410b815106f60dd42e181f90c6e1b341f883130bca0e842e04297804a227400c8495004a2b5401984710c8a2b4c4bd82470586271414b8a6b1daa03bc34a83290d1212ec369806a852f091c1588187147e1a0c126c14f000501ae487828d147d0096035802510ad01ae14b824d004a036c00c847d08e6114425784970f9a01ac18e83610aba10c413e86870d12399c37b8729090e101c21e834507020bc41fe80e9026e0aec443429780321254126c025118200942718025003209342288473052e184409384dd10c6213413e808f0d0e1a3437988a3068a0e2c17d86d10d9a121c28e83b7182e119445542978e521a2413ec863027a2132126c24709b908be4f2864713c1012e14b804a83fb279432289e282ab1b4c17f816d04dd05462b7851482030e2c20840a5816602d4009402b800a00aa048c13d13c101ae167847d19de18f42fa85750c26067c15b806b07aa2d32035c2b7059e067c359806b086e003c450851d01323994316808102ae173c179406b859e067c248848f1cca02640ab81008063053c4a4402580320094018842900d6266423e8361174a2654468868f1302398410a8189129211144af406b8c5e135a018c49500b62662012c09108a20064012803105c224ec23e849712360e2c170893b127224041b082bb09a100c624a893912760ac4755824708e60b1c22888e1006224043828e670e4e01ac36989210826246c037c38b090d01ae161890101de1c1434b86c70d32197434d861104c611cc09388f9054202ac0fd863104fa08fc0cd81651236078c050848c8063091c47082b1030e1a0c47c814f12360e2c001402581220064012803100d601bc052401f854e007a089c7271cce3b5454440a588e60064163845102a2044c1a680a508fa0d8431f863d0ae60c1c73084490a3a0554243852d05f610f20aac7270e52399c3448ed5027a26d20a8c497163e04a60fa89e480df01bc00c411f81de0aec234406f80d611cc228806f0226129c0528ed5088a1b4c7338b1f08861c9c1ca8486822711cc1d986871cce3b545468a8908fa0d841ca847f14f102962288a6314be28cc23e8361072a03bc15d84ef149501be0cf82c705620b541318497030e002c05a80bb009a07040df814d03f2134a035c2c705620b5413184510c8e01bc544818700d6297c12789e10546034c346868b011e053c35586bf09b101be38280ef0d2a1a5c3448685051a297c3698afd08262efa035c1870016297c05086bd076500c623982c700d6012c23e8cef092e18f42b985e5060e04a401883ad027a1a1c7338ed5151500c6156806b00961854163819f0946055c3598099012a02ec05f81c3002602bc264806f068200c40b08aae804b11cc2288495004a029415882471d56098c076c2b1069a27941ae8187054e023c346868b14c61aac35f80d3029e047c26940a5892a2c82012c47302aa0ac41238025014a1b4c076838b139a04f43438e6702233b5453a40ed858611cc22880ed027a044c343876714f103b6296832e814b11cc228824f0d0e399c76a89b5014a0e2c53a40a588e6399c76a811314f21194745822f14e9009612382b11d56098c2398451030e093c343868d0d161a2473386ab0d7e1ca450580ed01d60ffc243841302220094153808f074e0bec28e8c01182e170c23283cb1495009673383b501420ac412381870d063aac30982c30c22049c1ef87bf13622cf4151836b000627340cd8151068a029400b86cd004a07f412643ff88a2093c34586bf0d1a1aac1c589cd011e0e9e15385131489093e146813d1361091e1588eab058e067c0e6854508462a4a0aac2c3092a11cc2288af1068a0e2c0aa8407097212cc12389e3027a0bec343851d1cce1bdc2d885ad1daa282c280855d04ae2a2c07483810bf21002123c3a9058611cc1638451033e019c1238a8b0e0a1a5434d86890ef20a3453083a71a5a16442ae82570c6e17442f283e2848f067c15782c7072602ec057816b04a2091c127831f0c160ffa249c6b310d214742a5800f092615ac0a380b506fd129e54684451465) (q (ReplayFast.packedGroup 6 0x24040c48a3284db09b400582bc849b11440d58219049a03c4207826305620b2415c83530da61ffc13684210e4a041c5fc8db509ca0d7e0c78d9c86a70e2c1a9868b0d0a0dd40698a42849b03c42078473090e0ca43938729057e0aec7338689026a0284544826d001614aa10cc451049a0e542398929043229fc01182bb01de1a54194868917421b4c20d4219925206ac1368a5303122e842328b3b182e08642e985cd05eb0bd4179801a849b2a744938451046211cc24381890e4e294473381871daa29fa028c03100de014400c824d01a10d7622884870e521a240c4813d135d09361d684291cc203c4207846d08a2121c194872905761a2409e8901030e09341acc64912710d4e1ca838b08a20ae41468a42859b3b5453940518032034416486151cc20142126c689126e0a3452f4051885203c4207846d08a20ca42438271057e0aec39387290962399c3448067026a02841ea80510dd62402068c337161501be00c8031009603445eb806f07ee0b341ca8b1f09ae0e5412642cd88a20b3424387290d1224ec09e822e859b114426b827581e20b0c194406f8062135c00c803100960344037801900960e541fb824d163d077606981dc849b02e434a82c308a224dc1a98bf515fa1b4c52f40d1881e0fda037cbd707ee135c22880f1090e0ca439382bf05860aec733813501422a3400584d480c70abc44640318062018c0378019020e0b24156888d04c6034412683dd0da61084166840f08da114438d82750716121c39387290e56399c344867f0d0a0d641ae80f305ba369a1aec3fd11910d661f6864f06ea27c406a88e484eb103c13a8965129e03cc1a6c1671b4d09d6207846d01e2369c13a8ed50d2e1a1416ec183024109d64f788fd14da0afc234424d81a2006412682ad111a0b24083871b04ea26044aa896d0716059c0798da484eb103c22880f104ea0e2c19482bf057627da13ac0f1081e11b413182ad08a2246c13a8a7505763b541ad86950d2e0334344876d0d8e284c09e845115e20aac08b89cd01160d640b38269114236a431181f90372171213ac48706521c9c15f8e6709310346156888d0592083c00c80d107ba1b4c5d4842104ea0b3668e857101ce10bc16d84f884eb098c38d827512d225f44a8838b02ce388213ac3c908a20b341c5821304e90b3648a8a6f023e2b5a068c01907922b944c680d1049b095412640d18716114413a86951cce1a7434486ef0eda1c9c2438417161624a451182ab01a21a8213ac64f06b901be031803100de06d613781aa80df006403782dd036a09362b880e703bf27242b381de836b103c236845104ea0e2c48d8981148a034c1228a3513dd01be16e806e80c700c400c818700c60ac40d58263051e0b34236840f065e1a0c0da838b049a143c4a783a70d161a141ba424d849a07bc4a0424d81e20afc095835b0d2a1a2412681ef11b10936069813d135506d6207846d0356098c22884870e4e1ca47338689069a0d1412681b5089623120dac40f08a211b424387290d121c9c733812701e204ac09a827104f21b341d1835f11c604f40da435f83122354475814f08ca016e1db805a849b193c22588c7049a230a1a6c7290d121c9c733850f170e14a2197c3dd032a15140e6810b08060b9a166c219051f0ac468e842f0815018e22882dd00de0a3c1c5891b1302291414680d3048a1a1c3458e670d0a04d41ba80a104c62234509828300c50a3e207846d04ea121c2b887270e52399c34483cb026a028409fc063059a0a3a037c45107922b941d086890e5201bc5ef8b0b027e24a216ec451055e095444682630432103c13a838b123626040788a4501a609141b88a1484eb103c23684870e4e1ca4733868904ea0f2c32782bd93da0a344774275881e11b448d8529031204ac15f89e8843326341d08ef5077d03b607985e90e31016e24383290e5209dc10c40318032016c16e837b00622f5c16e893b08a20ac44cc834d01da0b1474b40318032103c5eb82dd00621b4c0c3842104020234303832f1b7a02e42f482750d2900c620784510702121c1c5891b0562114412786870d1a1a2c73386c30d561afc05c894912be0a9c04780d3057a25b416282d50062098c1af43818e4e1ca4733868901720f2a1bdcb0d08a227544c68929027a023c343868d0d16399c35586bf0e0a29fc16282a70562061c16a8a5304c6053c069835f96a2087413d85c3036e147460043559272191449d42dd83fa0a545eb841f05ba0d540c383b886ab191405c8a0d12710b76207845105ba24ec25a8a6285bb1914161893917ea298214ac38305b9016e1ec8019052a0654232801908422ea402d89990a8a00645eb845101e20d7c0838db7048e10447338727090e0d546d8435f81e2065423282b706be0b140c382d504c60dec49288f111f60afc06b835a86f703c41bd8271057e2dfc50f437b81e22fd424f405b80b607342e1819508ca151405c86950d361de42d6855d12e20e040c3837a870302e434a867f08a20e044908b6b11f10e0605c8695058611445fa835314950a560ca846517522f5c2288247052a24b44c78a25057e0e04194818901de29540c38a82852b2634511829515c90f6600c83d888233b545dd812a87b3104449c841f08220b74078840f17ae11441ec838b09790f66194818905860aec1ec8a8e8823) (ReplayFast.packedGroup 6 0x184c048819f11ce0b1c24940918016024408f86d3116e2a144c9839d01de3b5434a86970d121b1c513893115f62dec134411f81021b4c3ff88b7056e06ac1648445031a011438d872509ca108410a80c2821f0a2c18c4091830e002a022c437087e08e4174400b94b222dc005828f01220b1c040819f12622a140fd8ac91326117c4538664801729640488081001602d4059831f023e004c0cf82b7028e07042518247058e0f1c0ac816d02ee3bbc7398b2d008a053475881bf03f222dc0338263068224c40698b51062a117c54a4091821e024452c8081116e147c1478a2712620b0445b8081163218440ca844d0a8a0adc10c81fb04350866226896b04320a32087c081056e090c04885450332073410486050afe043a121c081065e024210dc0d3054604945a8812f029a1a1c56381c2842b1a9c1f5409193260854564408184c2024415a85430102276a076c47501d9085e1ce8ed4810302443698187116e02044c982171509020604882610436020458c421b812222dc0c386d3132624c41368ef50485085e10b8930812302444ed421785f209b20dacef514150246148826117e222dc1588091052e119431485c3036a085c47a895b1476285c52e4217916e085c498821b0d761b04733865f0e0a04f44bc4217916e24d410b8e7f04350a5e5f881b5163222dc498826d0d0e399c3828992852302445424217926a04f456641558ae203d416d80e6812309841588683116e02444ed8a5905620b1416a826317e20a840a7821708ca305c31484cf0a62170c2e682ff02aa095c0f380bd02c6054414880d3043a1b0432f813d15910a4648589170712241a10bc14f05420ac416282d504c62fc448e893104da1a3434586ab0d7e085c10e827b0b86300428e81b7011e2b22048c26117e222dc14889ad1346251c4e088dd08be0244146429183de289a130c26116210a3e1338a8484eb059c50742719452059c543424b858e092a136c103027a2aea130c1f513b5093e12783ab0a6e15242e682f30611093e1fc83ab028a174c2ba8308815b02b429b854907620c1c2e783e2815b119c5e683f9091617542ba80ac849b11dc19c4243950a0fb458242418a92122a11cc3030c7908c67ac8260842b0854588421986a229c20abc28902170a44102837e81eb0f740738d1d085e03d2048c6871cce272a040c38d0a05016e1ee8091021617f402d4015856e067c0e18e73059e18543598157010215d42b98317086e005210acae905b2289a026c19f056e0b3c00580bb016a01342518e73078e0bd2103c5e9110d054e753863d079a13c40a9860907e6145a0f6c27b03ad077607b8bfc830b125412a417b88be1494047813d0d4606f208fc19f0596081a089c4f31e3e079a05cc34309da0cfa035c40f00c303c40354021803200c4010890f08aa2b14207897b01e2018453582bb0989018600c8031158a001c030897b081e243c22a80b9030e28fa05cc0f1022601aa010c031121e0064003806102f606ac131803105e20b240ee810703da1b4c010818d097602e408f417b87ba0ac468e857101ce10bc16d80f4817302e438d8da7030606140bd8ce71b6a10646ce411f92ee29a408f8ab883db06d400341dd88aa06ac1318187065e0a3c0ee840f03da03c403589e703de26a20f6c93f03de25320eec977140a2acc51c8b590c9d01be135806a80c3018400c8031000e2b14488890f083a061c5358ab715a60ab44468263030e02e420782ab06e225ec5bf80cd05760fb455f83290d2a1a6434b838f0d121ab434286c7153204c4090808b00e60304050806f141234740738151087210bc09fceb507b501be4bd82bb059209a40f6816704f617941b181d680c300640188ac500de0182080c26700d501be488890f12f60aec0374061803200c40038061158901ae0ee828c80c325ec535890f122228fc569806b048a09043438a091cce018401940b981e603c44b1409187ba13e4028c49b00a1016e2fb82e704861122028c56d061100ce2b8813e800f00c456a800700620a5a003c05100322f5c01885810066016c487897b01221b4c56a80f1024a103c308827501721a5434b869d157e1a2433f865b074603540af832b020610b41e08373000d024656a82c300df2fd451f405b897e2b52028c01900622b12027c2e1127500c6037803100a2006410c805b012223441ca8451020211b420784870e4e1ca4344867f089604f402784008203251410a897c812304044c5405b8032086422884730462103c078805b072a121c194872904e21a2404881f511c10246228813d049e21cc11c405b80320864118805b071611cc15c824d030e0b3434a8689012109361a9811384c606aa02dc0f1081e11cc0938451090e0ca4393811304e209e412688df12360d1436683a3123e06ac0c3846504c623dc0a7805a849b114424387290d120d74439813d04731b4c4e742318032086411889d512520854572423188e6114449389d3153a04f434487290462121a10cc45104322634236840f02020e5424387270e521a2433f82390da6234402789848473103c228846d0471040608088cf081e11b4228848703121c9c394895d0d1219fc36983f0843306ac131845108e6086420780f1049a0e5424383290e4e1ca413882bf0576399c3448135014209b415e86d306f724045bf8a78857b)))) (q (q (ReplayFast.packedGroup 6 0x154c26480b509360c2a05bc2c7055a0b54233862904a604bc2e78223045a08ac21c82f3019602dc02f8047812e020406080b5008e004a04bc1a501660d2404b870e821702d408540b7816a02da0b7c46d0791058e1538b7e825f126c24e824081ef398c2bb40ed921a08b44df40b78db6079c0b782988147115422888468107079c0f184e9053101fe05f836880e3081c460406982a2080c1fa83e680b709f444e4035854e115409740318ba2080a012c19f0566235a00bc1c1004a005c1ef803109ba138c30d86d31752215c15f81871156221c0ba805a806311b41ef82c9030e1c6c08380350da6215c01882bf117e221c42688a307da03dc15580a902ce1a545fe8d470eda033405d8069090a3692034c2bf06520e2c14b889c806b0f7c08384211752215c52b88868063114c22a884e802f061c01281c100620afc09586950d1203c420783df020e005c01080350c0e0674038835508aa03741ef8069084a00246de81a90bd22bca034c455009608ec0fe82a717b604bc04580cd1db602c42208349068e14fc2e88081004e030427f80b700d20d02038c2bf02561a5c32d869501e2049c207846d07be10840af8bfb089e0e8c19580ed02e21ae41b98af2806b00841ef810700620afc09586970d0a03c420782ad08da0b2401a871b010608ec446826306b603340388bf91b4e07440e78db91a9615b404380bb0ad60632038c0dd055a1094051805f017601fc03840a39dd23b6c2208223043501c61568263024201cc0388301066a028c2d8408385921c6c1ef8107057e04ac34b868501e2103c2108da7111a098c16e403587be041c01882bf02561a5c342869501e2103c15680350592008434482ad05c2054c04182d504c6048438d81831b4d054e22a82cc8107118c76d8ee90876054a01ac2c9057e103c0758042802f00940e080310da60af401a8007069e00942078017038100d61ef86d30842041c01880210c260ab4233862b022a2cec29b82c9081e03c45fc82bf02561a5c34282ad111a098c1118121053a01cc04180348063061c0188163085208ec0f5c1ef1291058e01886d317e2058c26b4031806225ea0b1c2c9055a01141ef84210c2a041c2078467022a18ac59d8537111a088c38d829d091202346a581cf1b4d028e10180830ad5016e1ef8857117e230415a854300b61b4c44e8909110e2ea407b84fd065100d624480c0804b009401a80a30476050a053c3eb11662be40538a808287008445840a3804a07040f789d4806b070401280350286028c0a186491615050e4c68143069e00c445782d9113d050e08a81118042226201ac1c1004a00d41a78031115e07c442f4035838200944c68035014619240f889d681470cdc5844035958a1b4c15684670c562cec28e85c30146275422a83eb08e607c44578af515c606a401a40a3924e07c446d402581460d3c01240a382c607040518187028604420ceca8d0c8a2a2a088c01917e20b040ce84dd06aa07f40888455054e1a54344812f019a26fc00484b9035212f20cec01917e206720d4c4730c9e0e3c109419d89ba0d540fe81110d2a1a24081815f95fe1914580414380320ab430a82c908fa18fc44682c505da137c29f83f50b62133405880bf028603e42138bac82870ef40d440eb88e603ac3248937070e2a22075c9391516029e06a847301de3a5c1ad40a383820064156815f09c6029c05180df89c6104c221864715f9029e00b80a38da6012a00bc2bf08e6049c156804b009e119c10c8c170c5211540ce82a70a3a170c28280d5020600d4343868b0d12399c38387290c9e04e409b8ed501be0f0c24380a3014e03ac172842b074a0e5c00b81ff10220f1201ccad90c8e2b7a01ac2a7033a0afc09380d502061a1c346868b1cce1aac3838139026e3b5406f83c30146029c075842b074a005c11381ff02861b7c1e28039006a06da0afc019059211f40fb8497181e12bc31e81eb0bf60d1c28881110d2a1a240af82e186b224da0afc45502be010c75e82cd811602745ed83ac822311cc327811082bf040c0af83ad011612020b1c019059a2fc420f80190592125c23e871b0c7e137c29f83f50b62133405880bf130225cc1c78162859b10a400c8467063a135a162c2b30e420274283810e82e3113c0b842c18566151c0d1427988a61154469425b8c9e1a54344825a8473114c1b341758bd205d20e0c1c113d904d61d180f10826113c23981270722121c19487270e5209e4733870b0d7208e409a42bd97e200820e0c8710382061c0108bf112aa11cc4778455145a27dc15580ef00460aec5fe8695019a0354344876d143a045c15cc08b052f02c45a48440838312c426a86d311de008422a811508ce0c7459d85c3052e287451181c114250a5e50d89a514421c8c081429181ee36f2147c64914c10a2e531864714bd046e531864514c10226044811b0fd909b61bb83ee83830e440e04261880e240a121c2ab16fd06a62318519075217640d48f4f07b508e61be832a8437111c4494219856a04542a1822e8383035425b41bf827a217a0d1cb6f0e4216c40d184e90afd065609382bb0c1e0fb434a86890d6e06b408b41198ae204620c6c203016105de15f874e82b32db427085a8828f09dc5a8411f97ce3452040c07b00f2004a005c081022a002a048c09908b1002e0058081056e) (q (ReplayFast.packedGroup 6 0x170c05b405d804202b2011c03100460abc0c2819f0e42008426e402380620174207802306aa115401a811b083e01be078806e8047008407385710bca16bc2d6803509d6080c2fb80a311f2257c01a8a330172008a051c40f08da028c07880ab12021154037405d8062017426e884d10c601440738571114617dc2d6851d04060bec44e405d909a215c431805d003e21ea02ec887054607ec0ca88be8063005c018823b004201740e681990b8621ec1ef80b79752213404f88aa80bb00c411d802110ae02dc26e889d114621c4070855d00ba006a05bc4dd0062005c28f4031802e02dc0108bf1018602dc06580f100422fc4207803101b601bc47740db80422fc4018824503de2382065c1eb12a9030e47c81c112be0afc09580b98d2a1db43448455136229841538bcf02062f6c06682b91495028e207827911a2028c4b640b790c607bc43840ad910e215c5cb805a814f080c2d640a381e6040202ec2e30b5901160508032801b013416782b7033e01147458629030200342a5820d0622017204ec76b0ee2399c32f813905ee0f4a00ac615059e00943598015014a14742a58157001e1cc2046c2cb1a3500ee01d80b081031924766407f8a7e0fd203ccba1042901de11d8b8280e716941cd407181f21052012c09900490116142804480b311cc1264051894a014200bc20f002d003630b800c808f0aec519403988122bf200fc20f003d00c622984551271007e00b801f006a00e401884dd095e006412a403991ce0b1c159819f0c26124a01ac01f041e005c01880208027185416786b30566027400988a10301004e159819f013a025c01281c70946042c00940318566067c16388e7013a2284256401f841e005c01c803101ce15c400f8019006a08840ef4035841e005c01c803101ce15c415a82db01e900c600f8021003213743698187116210845d488570c0e041c0388291110d007e00f8039041e005c018870109ba011c2b884950c7e08842e580e7087213ac75a82608063007c01c820f002e1c0426e8857092a34740738473087210bc2f28221006a172c2758eb507b6033401888b1110e213415d81dc806322244598b97006100d645588b102f2221a018c865006a213a00fc039041e005c00f8701008e016424a8d1d079e10e421d867b02a200c41304059881e1c0414a84b9055a03b47554047896612545d4401f803e118c02380390e02083c00b82ad1d56061c131805900e603c403b819d1202347407385cb08aa10e421d84eb1d6a3b6c1ed808b019a21bc1ba407780b20ab47558263030e118c23982bb00460d6c34b80cd0d0a048403b8d1d01ce172c21c84eb027d01de380860700ea1034034800880e7118c4948239052a347407385cb087210ec2758eb51db60f6c04580cd025a1a1c733802314fd01661568eab04c6061c380849501da067400480ef004601d43b9401f808e00e4380805907be108402380f100721c041078017055a3aac0c38263020e007c2e5857101ce36cc1b68db90bca36ec03b861f06f603c423982bb00460cf434b807315b501de0788077120229ec0b189b680ef03c423982bb00460cf434b8add00e7196c136405988e600e41078017055a0b1c755818704c6007c24a892900b22bdc1cc8a7e80b32a0415d80a6803f0d540fe815f003e0672023c0390e02083c00b82ad1d56061c131841f092a039c4c68d1d085e10e42e584eb1d6a011c1ed80cd132e23440468370808f011c4c288d1011a090a023c9871296234c4b782a7047900e601c8047004212ba023c20f002e0f9401c80190da62ea40234049800e138a023c0210146215c23980db090e1c9c3948e670d12011c1f68886808f006408881bf109100e610780170072011c25782ad058e0b542078413082e010c26380ed01a1011e3698ba9015a037a01cc20f002e011c01c8429095e0ab416382d5030e098c04180ef00461a5c342812100ea131a01cc467056a18a42e780470da6109c315853709f204bc1078017058e0b541f2850b04c608ac040804900e602f403f843b04a6044c117804f00b20a9c03b80c3060a075401c4049841e005c15a862b0a6e119c27c80470da6109c31485cf07ca142c16382d504560204309851d001e088c14e822d0092080403c408189c615d418880c280f3043403c811f064e0ccc71f407992c20d7c6da40498a160ad431584670c52173c3698427025e083c00b80ad09ae138c117804f08e611540b884870186012403a8f1f03b20c140ea8aa0808f083c00b8097008e1b4c21484af055a0b1c16a83e501da020c083802301ba1a5404086890196054c1704047808e083c00b8429095e010c15682c707ca02e2023c04700f6083c00b809700f20c8c05f8331010202f403982b508ce18a416382d507ca098c11680eb0842080400080b709ae138c1fb822f01e206bc69240eb841e005c0568cd109ae138c07481210d02399c0118a0b1519011e1078017055a0b1c1f28047085212bc02180b981d60aec041ca890c922a2a023c2ad0c56119c29b84f9008e108405c4047841e005c16382ad0c560b542338629044608ac11685cf0a6e13e4097826307ca02b417e84d709c608bc027847308aa0a9c0b884870b46020c05d804719a203a45bf8afc81070d044de808282e31c9c3948e670d12008c0818a7881973b6c05880c1068e) (ReplayFast.packedGroup 6 0x109c0388e3081db0354076406d8342058403682ee838338a471783571a7506860b081a1064e0c3c68941a19a1a0c6c71c409583420254387834b0951035e52f80d7123d06fe06683708367032c32180dc835f11ec1618773026d06ae051814f003103de75280f6834f069c0618267025d069e131888d055a006204cc2b3053a0c841dd8099034d06a602e81f30041069e1408746834b1a1c7338021033b193c02a4199864e0622003c0071239065600382748323001c138400b800e002a0c6c007065905fe003817e8313001c1b74183800e06420bec0070b7505e60038b7282eb001c5004171800e19520b7c0070e3905a60038a7c82c7001c42a415f800e21820abc00712a505560038b1282a7001c58b4151800e2b2a0a6c007126505160038ac88287001c4fa413f800e23fa09ac007146104be0038a84825b001c5434123800e22a2090c00714ed047e0038a188237001c57d4115800e2742089c007160904460038b02821b001c466410b800e25aa081c00712b50406003899081f3001c4d640f5800e28ea079c00710f103b60038a4881d7001c52740e7800e296a070c00714b9037e003888281bb001c45d40db800e22d2068c0071095032e00388b88187001c45b40b9800e277205bc007128d02b600389c08157001c4ec40a3800e276a04fc0071269024e003890a8113001c47a4083800e24c203fc007122d01d60038a7080df001c507406b800e24ba02ec0071621016e0038a4080ab001c5744051800e2c52027c007159901360038b1a8097001c58c4049800e28a2023c00713bd01160038aaa8087001c51b400d8a3a1504007800c8073067c5b28e72806b095c14c81e8806309fc175402b80aa06c40d98d288043001c513401f800e264a00cc00714b100360cf82cb078e095c0cf82cb078e14340b6802b05be070a004c19f055e3a0c45084a0800f003400f8009000e0174145887b004207dc23e8a528013001c00f803102362fc400c80088063003400f800700622fc4010801910ed00c6003803100c6007c43d80090042257c24a8497181e10cc03b81c109be022429f84cb016202ec05f809302fa05a4054861d148d00c6003801f0012125c1374009801a294a003c0090062001c02484e3022a09ac027822f006a11541148046800f00c400381aa80630024003804b00620134164847d010618f40fd82650bf617d4257801905c211545a88229029a0eb422b86e6801300340048bf1057a00644584009800e083c0068039052a13741aa801904d60ecc069823b00ee1a2c0fe86850d7e053c01180031ae6170c24280e3121a048c03a80088073001c031800d00a2125c0218929047205bc01c814f092e2c2c458838504d61a1c5a88e6704ee0efc022813880a3001c03182c9041e014422a805b092a0064607847d086601dc26f863d011214fc1b280b1017e05f40b4861d132e278c578825b1459016e22a800d007229fc11488b080a30b24006891b1202213449488d108de1da40554007841e098c003826f006b013415880350092138c08a8467009e08bc31482a30766034c0a785c30cd100d60268497006a014401083b301a60454233868b00722cec35f85c30045014600688b0809b012c24b8030808f2a343238a88806b00344944031801a0342003c263041e001c00c826f17e208ec03b849706aa07f426e841f08aa0a8c0a783b301a62d4423980030d0e1a2c13b84851cce1a1435f81390246087403a85c30012243403f80e3097a065c6be8d7b06f217cc6bb4007801a00c414a8bf1000e22c2018c20f0c2a0b2401880e70ae20ba413780510bee092416983130b5a13242d74031806a08ec01881ef0071010e006898c800302f40004039801a275201ac00d028500c60068a2280470a840a7826b0439005e5928bea801b008c00b800d009e012c163845505620b54131801f09ae138c035828a801b005c011800d006200d400f88f910f6257c5228455081e008409a80f10722292c194824f008d00d6257803500b900c60068023003e297a006c017059e008c1ef820f00b600c40068023095e103c021403180b6115401c801700460f7c5d48043035602dc1318061006201340fa8862806300c45cc88aa80b700e400b802308da0b84468891b0562213401081350c5614dc49082ff049e15d44808405003500e600b820f059e008c1ef805b00722a74021800d856206ac23283610c523a2c006843b099e1734179801b0cea07940f381a7017616ca021c455004612bc03784288073016c22a820f004600e407180430356098c4ca80611179010e1ef84210072083c257855b0086034c6c885c71639016e0118936802f005c01180a300b6027c0e0405b8046028c02d8455015a02dc05c840f00dd02e605681f310e102de2368857081e06241c88980815b008c05183df00b6115454e899500de008c45e40a3802e008c25782e10962017422a82450851027e43d8021022a297c0f889b080bb0a3c52f405b91de21340108115126e07c4470403188aa11b4442887f08122ca404f86890b861ca459d848708ce0e5443e402380462fc4010801f10f6008c5f8802100620ac40aa884d048e017442b824b0546008444e801f0562184c23683df10c6230402d808f05861a1c3468b3d029e399c355813901420dac0cd81a7036e14746008209028a))) (q (q (ReplayFast.packedGroup 6 0x1abc0eb4029804200a409780ef0e0a1a6434b86ad0d8e031431881d7005702a402a402982ce04ba006c187004a098c005800d00520082006c00b013e0644096839d001900961578eab05aa00c40458025003d00a623d812f0106059c00640258106004401081170d0e399c0ce401383761b2c261801280470aac15488e0803b1a7c037401580ba002c0a98015003a006400f808308c2008c00084970042044c12280c28047007c00e805508f20064041812f0526030a00ec581003a000c0d4401d8b02007c0618187025e03bc15d808305561184051801d00aa11e40bd813717fa0e640a28695019a046c344876d022e188c04585c30881005e06982bb01de0e745fe40158b02005a009c34100da0112003c00701a203cc06c8122800f001c07680888013193c03a4003804a185416786b3014a067c0f1801500260acc1ff80950012075474d80390116059400188e70186098c02a801f08f204bc006c2bb01de3b5434a86970d121b1c08b823f02a209cc22f813080070ffc02e80250c2a0b3c35980a5033e005400982b3012a00240ea8e9b0072022c03f8093029a04fc086845d0a420aec00781bd03021bb40fc816f01a203bc0014009863e0262001ce670d862cd4050813b08f201fa000c02300120034008800107ca00a4001808302f2179423080a30096007c0d580c308f60b0c1c28b5117ea1a1c13d81130eea08442fc86010c6e05142ae80a68007067c03381d5000500a61f280188047002400bc01101020172004c00900ce005c05181f500b9005e00482c705aa0a7c03380010bfe17f42fb800d00220f9408c85710c7e00cc12c80a708d6028405d80c30ca2020c0518017020603ac07a80f1011e348a00bc0d3051a053c00b868704ee399c09c801e8013002c000825100120044061802901050076051852300b900361f2801904d6030a004c001058e0abc0cf80af0a1a02ec05984f11d06128c004800d0e85004600581528003002c000815280070b4c163819f005605241c9400181860f9400880190102020c1c286871cce007c02582c314160ed407480a10006068402e816d0002098c04182ab08c20f9400c80d3070a1a2c35f868d0d56007409282cb0056028c0d5802316a2170c30e827b154a06dc10880350116051429f80b0805705b4165819f055e0c7c1e3829b00a5004604180010022030c014c49708c2098c1f28019003e044c0d5814717e9007604180010186046c1f2861b031a156c07182ab04c60b2c06a8be317ca0714169868b0d7e006454d821d03f23b8c0d54011833e0abc16581d5063e0f1c000861500360dac17980bb0945000e00083e5173e02d40d0400180020f9400580030022039c52f864300360382008c003001600041f2801100ce007406d801b03650076165801d02aa060c080817f08c20e145a8868703f209dc733825f025603a40888a0b0282014200ec2cb003a190c31d8128803b07d405c40118006000403580110036027a008c00b0c860532001c00b000202340b6816b05960f94033863b05aa0564140829f0506097c36d80e9017a02ec2d6851d0006029c05585c30022039c081808901c211843498a0a8023002c00880d10196058c06e8461073a0b0c04e82a4802300ac00882d7013d004606982d7009a0e1473f80228007030c015802904d6053c6948b8b013e023c027400185960f9403382d505020ac412e825f03c203a400080c3003a15c401b802b0006031c00840298206022407a80e1036a04f2008c02d0032053c6b980d30105000e1f282cb00ce0b54158828104be03a412e81e10002030c00e8571005600dc2c08237005200441ef8003073e19f401780cf005a00640a78de31bb6374c6f0819709b60c9407285e3035e007a001c0e9018615c4015800301f602fc03d81cd0086022407a805b011e0e2469f400381d2030c2b8802b000609ac073852701e9000e07480c30ae200ac2c08002805702e447080b701f2011c75682c309f5000e014802b017e06c46758dd30332000a01bc15b0bbe00fc060402d84d6006200ec0c3003a056c0ae8011092e39e200ec55702e203ec05f801904d6076c0e080ac8003025c16582d5050209740f0816d04be0ac4143828500ce072c0ea83e500c216042b8807700d2118c00080c10082017c04d89bf01920c3404280fb003a062c0c9800319da337401b8188803b06ac67580031ba600b46b940018b02025c0f081cb03aa02fc01d807b016203fc1cf801d000200bc0c58056807702fc2c08d5d00fa00ec1cf802f00e2062c3af80448137010404d805f01fe03242128e98805b00b40cc406985960b54140825d07ca072c0ea806702da018403b825f056201a2038c07100af063c7158d391ace015c71340719a5235446ea80571ba501a60c6855b015601a40b08071084e062c70840ab875e082c082406185aa0a0412f825d05622e0c03080e31e06118c24b80f680c302ac24b863d003a10e400c80c304d6035c05c88e1016e045423080d300c2361c1f08d8481af09ac0e1814f07a2033c6b981f516aa035a055cea502be02ac0e180e714be190c07041c384d6070c0a780fb1ae6166c0ec415f82be07d406d40ab817202ac321804683b709ac01541d981a601aa0eac2cb0eb1072e0ed81ca839b09ac0e1c0bf00550686165823081af297c06980d682c3) (ReplayFast.packedGroup 5 0x1600280010022028c061812f003e020c23080170a3a16c4007808b17b6004c3434017800200440418461055204bc00f80c30c461dac009ce67042d003e00280110006169404180a300261d2c293800e8027028c047800f81620512002c0110146002c15680030c3a003c0098005043e005c168829d010e00d40604017807a16242d840138b86000400882a9025e007c00580c301de0ab40ba81270c1e020c1ce8ed517fa1a540668689046a045c0fc81ad0d6d002e000801f025e004400c8083002e030a001c00100060044061812f003e03bc0ba85ad0a3a16bc04182ab08c2002c0108073073a028c1cc8ed517fa1a5406686890eda045c09e8623011605142e184410235002e00080030106004c16880110186002c156816f025e007c0ba85ad0056059c23082ab01de147400780330d2a1a5c344876d0d8e1a8431181ef047e03342e180a303f2006e0dc82348027000400180110186002c156816f025e007c07785ad0a3a16bc16a8eab05120084365808302ce0aac2308da31c3e074c0198d650d2a01943b68b450465002e097801f0032020c08e804a8007001c2d6851d001e16bc26480010022002c164801b0c7e303c04185e51392052c2758439085e009c2dc81a7018605f400982ad181200942ac8003037208d406686a10d0e399c3618009018a059c00e402592060f6c20381be802716bc00d84eb0b5a132460780011392009c31f843b0592001c005817d020e00dc4468063050619f476d85910176004c0128020806f000413740098012042a00ec01d02ad008e76a817708d606541eb863c8003061c00080210032020c00880c3070a1a1c02a8e67004500d620c83e90b6100ce15d83fa80630abc0cf88e7058e089475c40238c9e007a003c033000e00c40be8107084200d40d38dae800f098c0038037002200c411080c3006a05f4041802316fe046a003c0110c3600c40c68421006a001a01bc0330062041c0be8011084200d40c282c90186069c04182ab16fe047c090871b069900d603c80c28067004430d803108420884061818d00f2001a018c011010611f408d801f018634740d281c4805f0084016c1ef014500a60458507004d00260048142800f156c00380e31b21009601281d3039e36aa012cd4703a23532006c2af0286042c15f80df002204ac09f869508c22fd43448135022e00340458091038e03f4283810f0212041c0be812f002205cc0128167004100966d4861d1b59003601282d1055e003405f85b10b5a22840e484e90d6a15fa006c0c3055e068c0c38175004a098c157800d0116071c0cd80290092064409680ef0b5a03042ae80a10266)) (q (ReplayFast.packedGroup 3 0x15c4010802d000e0014000851e800f00140018571005e030c003800b003d001e0028c090592001c04182b3000615b42b485710002004400486950d12045c350808b019a141c45084df004e05a410285d100360032005c005000615c4007800b0041003e0028083000615a400886c50d921a2434d81171daa022c02c85070981002e07780050002069c16480070106000c2b685690ae20044011833b0d2a1794344840d0052045a002c00100160014041812f003e004406180ef02ea000c2ae8055073a3b5434a86990d2e1a2435686c7022e022c4508031004202a40b381ed04d10016051800b055a001475581ef0041) (ReplayFast.packedGroup 0 0xa8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25498 : (runProg 6 (evenMask 217) (s25498,get4 s25498 0) p25498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h24 h60 h64 h72 h76 h80 h84 h88 h96 h98 h103 h104 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25498 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4605,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1281 93),(R Z5551 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,Z6274,Z2239,Z2239⟩,⟨Z3045,(R Z7539 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z221 65),(R Z4996 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1485 93),Z5696,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u64 Z2441 64),(R Z6564 u98 98),(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3432⟩,⟨⟨Z558,(R (R (R Z5135 u60 60) u78 78) u124 124),Z558,Z558⟩,⟨Z1801,(R (R Z5851 u60 60) u124 124),Z1801,Z1801⟩,⟨Z2666,Z6815,Z2666,Z2666⟩,Z3706⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1998,(R Z6072 u104 104),Z1998,Z1998⟩,⟨Z2840,Z7213,Z2840,Z2840⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4664 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1336,Z5573,Z1336,Z1336⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6394,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3176,(R Z7605 u104 104),Z3176,Z3176⟩⟩,⟨⟨Z300,(R (R Z5032 u76 76) u103 103),Z300,Z300⟩,⟨(R u29 Z1505 29),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6606 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1828,(R (R Z5872 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2748,Z6918,Z2748,Z2748⟩,Z3739⟩,⟨⟨(R u93 Z1076 93),(R Z5423 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u24 Z2859 24),Z7316,(R u24 Z2859 24),(R u24 Z2859 24)⟩,(R (R (R Z4180 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4726 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1383,(R (R Z5627 u103 103) u112 112),Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R Z7761 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z5055 u60 60) u76 76) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1568 29),Z5800,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3569⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5214 u79 79) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5994,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2773,Z7029,Z2773,Z2773⟩,Z3810⟩,⟨⟨(R Z1142 u88 88),(R Z5476 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2158,Z6156,Z2158,Z2158⟩,⟨Z2942,Z7490,Z2942,Z2942⟩,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4961 u76 76) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1412,(R (R Z5650 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6520,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5099 u60 60) u78 78) u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5823 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6754 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3642⟩,⟨⟨(R Z933 u84 84),(R Z5248 u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1946,Z6030,Z1946,Z1946⟩,⟨Z2801,Z7092,Z2801,Z2801⟩,Z3856⟩,⟨⟨Z1193,(R (R Z5503 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2197,Z6220,Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z7519,(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R (R Z4459 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4612 u60 60) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1293 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨(R Z3049 u124 124),(R Z7543 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z244,(R Z5000 u76 76),Z244,Z244⟩,⟨(R u93 Z1489 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),Z6576,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩,⟨⟨(R Z562 u76 76),(R Z5158 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1815,Z5858,Z1815,Z1815⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6840 u98 98) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3715⟩,⟨⟨(R u20 Z998 20),(R (R Z5298 u79 79) u112 112),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2031,Z6080,Z2031,Z2031⟩,⟨(R u24 Z2844 24),(R Z7248 u98 98),(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R (R (R Z4110 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4684 u60 60) u124 124),Z35,Z35⟩,⟨Z1347,(R Z5580 u112 112),Z1347,Z1347⟩,⟨(R u45 Z2298 45),(R Z6412 u98 98),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3207 u128 128),(R Z7692 u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z320,(R (R Z5037 u76 76) u112 112),Z320,Z320⟩,⟨(R u29 Z1509 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R Z6614 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1832,Z5958,Z1832,Z1832⟩,⟨Z2755,Z6948,Z2755,Z2755⟩,Z3759⟩,⟨⟨Z1091,Z5434,Z1091,Z1091⟩,⟨(R u109 Z2110 109),(R Z6130 u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7327,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,(R (R (R Z4243 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4915 u76 76) u78 78),Z88,Z88⟩,⟨Z1390,(R Z5633 u112 112),Z1390,Z1390⟩,⟨(R u109 Z2326 109),(R Z6494 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3278 64),Z7789,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5061 u78 78) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2549 113),Z6666,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5219 u60 60) u79 79) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1906 109),Z6002,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R Z7060 u104 104),Z2777,Z2777⟩,Z3817⟩,⟨⟨Z1146,Z5480,Z1146,Z1146⟩,⟨Z2162,Z6182,Z2162,Z2162⟩,⟨(R Z2967 u60 60),Z7494,(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4367⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4969 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1421 20),Z5674,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6538 u98 98) u104 104),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3372⟩,⟨⟨Z512,(R (R Z5107 u78 78) u103 103),Z512,Z512⟩,⟨Z1734,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩,⟨⟨Z962,(R Z5252 u79 79),Z962,Z962⟩,⟨(R (R Z1972 u98 98) u104 104),Z6038,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2815,Z7138,Z2815,Z2815⟩,Z3868⟩,⟨⟨(R Z1198 u88 88),(R Z5513 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,Z6242,Z2210,Z2210⟩,⟨Z3018,(R Z7524 u98 98),Z3018,Z3018⟩,(R (R Z4504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4633 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,(R Z5562 u103 103),Z1316,Z1316⟩,⟨Z2253,Z6366,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7549,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5018 u60 60) u76 76) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1493 93),(R Z5753 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),Z6584,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3458⟩,⟨⟨Z569,(R Z5163 u78 78),Z569,Z569⟩,⟨Z1820,(R (R (R Z5863 u60 60) u112 112) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3724⟩,⟨⟨(R u20 Z1003 20),(R (R Z5303 u79 79) u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R u64 (R u24 Z2849 24) 64),Z7275,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,(R Z5593 u112 112),Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R Z6420 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3216 64),Z7715,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z5044 u60 60) u76 76) u124 124),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5787 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2518 113),(R Z6622 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3545⟩,⟨⟨(R Z695 u16 16),(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1836,Z5968,Z1836,Z1836⟩,⟨Z2762,Z6952,Z2762,Z2762⟩,Z3765⟩,⟨⟨(R u24 Z1108 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2122 109),(R Z6138 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7355 u98 98),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4920 u76 76) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1395,Z5639,Z1395,Z1395⟩,⟨(R u45 Z2331 45),(R Z6502 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z7808 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z466,(R (R (R (R Z5070 u60 60) u78 78) u79 79) u124 124),Z466,Z466⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5812,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2555 113),Z6682,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩,⟨⟨(R u20 Z897 20),(R Z5229 u79 79),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1930,Z6010,Z1930,Z1930⟩,⟨Z2781,Z7084,Z2781,Z2781⟩,Z3824⟩,⟨⟨(R u24 Z1155 24),(R Z5494 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2175,Z6198,Z2175,Z2175⟩,⟨Z2982,Z7498,Z2982,Z2982⟩,Z4396⟩⟩,⟨⟨⟨Z139,(R (R (R Z4976 u60 60) u76 76) u124 124),Z139,Z139⟩,⟨(R u29 Z1468 29),(R (R Z5682 u103 103) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R Z6546 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3384⟩,⟨⟨Z519,(R Z5114 u78 78),Z519,Z519⟩,⟨Z1765,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6799,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3674⟩,⟨⟨(R Z983 u84 84),(R Z5271 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6052,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2822,Z7202,Z2822,Z2822⟩,Z3878⟩,⟨⟨(R u24 Z1205 24),Z5525,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2215,Z6258,Z2215,Z2215⟩,⟨(R Z3024 u60 60),(R Z7529 u98 98),(R Z3024 u60 60),(R Z3024 u60 60)⟩,(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,(R Z5567 u112 112),Z1329,Z1329⟩,⟨(R Z2266 u60 60),Z6374,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7559,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z285 72),(R Z5023 u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1497 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6594,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨Z580,(R (R Z5168 u78 78) u103 103),Z580,Z580⟩,⟨Z1824,(R (R (R Z5867 u60 60) u112 112) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2720 113),Z6863,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3732⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z5311 u60 60) u79 79) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z2052 u8 8),Z6106,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u24 Z2853 24),Z7311,(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4720,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,Z5619,Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z6428,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3258 u128 128),(R Z7735 u98 98),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5049 u76 76) u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1564 29),Z5796,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z6636,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3561⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5190 u60 60) u78 78) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1854,Z5986,Z1854,Z1854⟩,⟨Z2769,Z6986,Z2769,Z2769⟩,Z3794⟩,⟨⟨Z1128,Z5464,Z1128,Z1128⟩,⟨Z2150,Z6148,Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z7379,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4936 u76 76) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1406,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2335 45),Z6512,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,Z7844,Z3328,Z3328⟩⟩,⟨⟨Z478,(R (R Z5094 u78 78) u103 103),Z478,Z478⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5819 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6734,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩,⟨⟨Z928,(R (R Z5239 u79 79) u103 103),Z928,Z928⟩,⟨Z1940,Z6018,Z1940,Z1940⟩,⟨Z2785,Z7088,Z2785,Z2785⟩,Z3848⟩,⟨⟨Z1186,(R Z5499 u112 112),Z1186,Z1186⟩,⟨(R Z2186 u98 98),Z6212,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2992,Z7515,Z2992,Z2992⟩,Z4415⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4986 u76 76) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1476 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2397 45),(R Z6554 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3422⟩,⟨⟨Z534,(R (R (R Z5124 u60 60) u78 78) u124 124),Z534,Z534⟩,⟨Z1789,Z5841,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6810 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3684⟩,⟨⟨Z988,(R (R Z5280 u79 79) u112 112),Z988,Z988⟩,⟨Z1984,(R Z6064 u98 98),Z1984,Z1984⟩,⟨(R Z2836 u103 103),(R Z7207 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3885⟩,⟨⟨Z1254,Z5531,Z1254,Z1254⟩,⟨Z2225,Z6266,Z2225,Z2225⟩,⟨Z3041,Z7534,Z3041,Z3041⟩,(R (R Z4580 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4607,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1286 93),Z5552,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,Z6278,Z2240,Z2240⟩,⟨(R Z3046 u124 124),(R Z7540 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4997 u76 76) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1486 93),Z5697,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u64 Z2449 64),(R Z6570 u104 104),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3433⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5148 u78 78),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1811,(R Z5853 u112 112),Z1811,Z1811⟩,⟨(R Z2675 u124 124),Z6833,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3707⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z5294 u79 79),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1999,Z6074,Z1999,Z1999⟩,⟨Z2841,Z7216,Z2841,Z2841⟩,(R Z4081 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1337,(R (R Z5574 u60 60) u124 124),Z1337,Z1337⟩,⟨(R (R Z2292 u76 76) u124 124),Z6406,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3183,Z7612,Z3183,Z3183⟩⟩,⟨⟨Z314,(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),Z314,Z314⟩,⟨(R u29 Z1506 29),(R Z5767 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R Z6608 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩,⟨⟨(R Z591 u16 16),(R Z5176 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1829,(R Z5922 u104 104),Z1829,Z1829⟩,⟨Z2749,Z6921,Z2749,Z2749⟩,Z3741⟩,⟨⟨(R u93 Z1077 93),(R Z5426 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),Z6120,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u24 Z2860 24) 64),Z7321,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4727 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,(R Z5628 u103 103),Z1384,Z1384⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3266 64),(R Z7769 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z406,(R (R Z5058 u78 78) u79 79),Z406,Z406⟩,⟨(R u29 Z1569 29),Z5801,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z6658,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5215 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5996,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2774,Z7039,Z2774,Z2774⟩,Z3811⟩,⟨⟨(R Z1143 u88 88),Z5477,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2159,Z6160,Z2159,Z2159⟩,⟨Z2946,(R Z7491 u98 98),Z2946,Z2946⟩,(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4963 u60 60) u76 76) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1413,(R (R Z5651 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2360 109),Z6526,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5102 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5824 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6755,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3644⟩,⟨⟨Z934,(R Z5249 u79 79),Z934,Z934⟩,⟨Z1948,Z6032,Z1948,Z1948⟩,⟨Z2807,Z7093,Z2807,Z2807⟩,Z3857⟩,⟨⟨(R Z1195 u88 88),(R (R Z5506 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,Z6222,Z2198,Z2198⟩,⟨(R Z2998 u124 124),Z7520,(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R Z4460 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1299 93),(R Z5559 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2246,Z6358,Z2246,Z2246⟩,⟨(R Z3050 u124 124),(R Z7544 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z247,(R (R Z5013 u76 76) u103 103),Z247,Z247⟩,⟨(R u93 Z1490 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2491 49),Z6578,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3454⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5160 u78 78) u112 112),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1817 u103 103),(R (R Z5860 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6841 u98 98),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3716⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z5299 u79 79),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨(R u64 Z2845 64),(R (R Z7249 u98 98) u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R (R (R Z4111 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4687,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1348,(R (R Z5581 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u45 Z2307 45),Z6414,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3208 u128 128),Z7699,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z5039 u60 60) u76 76) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1510 29),(R (R (R Z5780 u60 60) u112 112) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),(R Z6616 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5181 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1833,Z5960,Z1833,Z1833⟩,⟨Z2756,(R Z6949 u98 98),Z2756,Z2756⟩,Z3760⟩,⟨⟨Z1095,(R Z5435 u103 103),Z1095,Z1095⟩,⟨(R u109 Z2115 109),(R Z6132 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7328,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R (R (R Z4244 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4916 u76 76) u78 78) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1391,(R (R Z5635 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2328 109),(R Z6496 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(R Z7800 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z455,(R (R (R Z5065 u78 78) u79 79) u103 103),Z455,Z455⟩,⟨(R u93 Z1590 93),(R Z5809 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6676,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5220 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1917 109),Z6004,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z7061,Z2778,Z2778⟩,Z3818⟩,⟨⟨(R Z1147 u88 88),(R (R Z5483 u103 103) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2165,Z6184,Z2165,Z2165⟩,⟨(R Z2970 u60 60),Z7495,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4970 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1427 20),(R (R Z5677 u60 60) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2382,(R (R Z6540 u98 98) u104 104),Z2382,Z2382⟩,Z3373⟩,⟨⟨Z513,(R Z5108 u78 78),Z513,Z513⟩,⟨Z1735,(R (R Z5831 u103 103) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩,⟨⟨Z979,(R (R Z5253 u79 79) u112 112),Z979,Z979⟩,⟨(R (R Z1973 u98 98) u104 104),Z6046,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2817,(R Z7145 u104 104),Z2817,Z2817⟩,Z3873⟩,⟨⟨(R Z1199 u88 88),Z5517,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,Z6250,Z2211,Z2211⟩,⟨(R Z3021 u60 60),(R Z7525 u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4635 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1322,Z1322⟩,⟨Z2255,Z6368,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7550,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z273 u8 8),(R Z5020 u76 76),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1494 93),Z5754,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6588,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3460⟩,⟨⟨Z573,(R Z5164 u78 78),Z573,Z573⟩,⟨Z1821,(R Z5864 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3725⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R (R (R Z5304 u60 60) u79 79) u112 112) u124 124),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z2041,Z6092,Z2041,Z2041⟩,⟨(R u24 Z2850 24),Z7285,(R u24 Z2850 24),(R u24 Z2850 24)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4711 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,(R (R Z5595 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6422,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3228,Z7725,Z3228,Z3228⟩⟩,⟨⟨(R u72 Z329 72),(R Z5045 u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1531 93),(R Z5790 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R Z6624 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3547⟩,⟨⟨(R Z745 u16 16),(R (R Z5185 u78 78) u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨Z2763,Z6953,Z2763,Z2763⟩,Z3767⟩,⟨⟨(R u24 Z1111 24),Z5442,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2128 109),(R Z6140 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z7370 u104 104),Z2893,Z2893⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4929 u76 76) u79 79) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1396,(R (R Z5640 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2332 45),(R Z6504 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,(R Z7810 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z471,(R (R Z5071 u78 78) u79 79),Z471,Z471⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5814 u60 60) u124 124),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2557 113),Z6684,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨Z908,(R (R Z5230 u79 79) u112 112),Z908,Z908⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,⟨Z2782,(R Z7085 u98 98),Z2782,Z2782⟩,Z3825⟩,⟨⟨(R u24 Z1158 24),Z5495,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2178,(R Z6202 u104 104),Z2178,Z2178⟩,⟨Z2989,(R Z7512 u98 98),Z2989,Z2989⟩,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4977 u76 76),Z141,Z141⟩,⟨(R u29 Z1469 29),(R Z5683 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R Z6548 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3385⟩,⟨⟨Z522,(R (R Z5119 u78 78) u103 103),Z522,Z522⟩,⟨Z1786,(R (R (R Z5836 u60 60) u103 103) u124 124),Z1786,Z1786⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3675⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5274 u60 60) u79 79) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1978,Z6058,Z1978,Z1978⟩,⟨Z2828,Z7204,Z2828,Z2828⟩,Z3879⟩,⟨⟨(R u24 (R u20 Z1208 20) 24),Z5526,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2218,Z6260,Z2218,Z2218⟩,⟨Z3025,(R Z7531 u104 104),Z3025,Z3025⟩,Z4565⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4644 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,Z5568,Z1330,Z1330⟩,⟨(R Z2268 u60 60),Z6378,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3158,Z7582,Z3158,Z3158⟩⟩,⟨⟨(R u72 Z286 72),(R Z5025 u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1498 93),Z5760,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z581,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z581,Z581⟩,⟨Z1825,(R Z5868 u112 112),Z1825,Z1825⟩,⟨Z2731,Z6876,Z2731,Z2731⟩,Z3733⟩,⟨⟨Z1042,Z5418,Z1042,Z1042⟩,⟨(R Z2053 u8 8),Z6108,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z7312 u104 104),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4722 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1370,(R Z5620 u112 112),Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3259 u128 128),(R (R Z7741 u98 98) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5050 u76 76) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1565 29),(R Z5797 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6640,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3563⟩,⟨⟨Z750,(R (R (R Z5191 u60 60) u78 78) u124 124),Z750,Z750⟩,⟨Z1864,Z5988,Z1864,Z1864⟩,⟨Z2770,Z6987,Z2770,Z2770⟩,Z3795⟩,⟨⟨Z1131,(R Z5473 u103 103),Z1131,Z1131⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z7380,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4355⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4956 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1407,(R Z5645 u112 112),Z1407,Z1407⟩,⟨(R u45 Z2336 45),Z6514,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7846,Z3333,Z3333⟩⟩,⟨⟨Z483,(R Z5096 u78 78),Z483,Z483⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6735,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3637⟩,⟨⟨(R Z930 u84 84),(R (R Z5242 u79 79) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1941,Z6020,Z1941,Z1941⟩,⟨Z2786,Z7089,Z2786,Z2786⟩,Z3850⟩,⟨⟨Z1187,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1187,Z1187⟩,⟨(R Z2187 u98 98),Z6214,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2993 u124 124),Z7516,(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4436⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z4988 u60 60) u76 76) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1477 29),Z5691,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),(R Z6556 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3425⟩,⟨⟨Z536,(R Z5126 u78 78),Z536,Z536⟩,⟨Z1791,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3689⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R (R Z5282 u60 60) u79 79) u124 124),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1987,Z6066,Z1987,Z1987⟩,⟨(R Z2837 u103 103),Z7208,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R u29 Z1255 29),Z5542,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z6267,Z2236,Z2236⟩,⟨Z3042,Z7535,Z3042,Z3042⟩,(R Z4590 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4608,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1287 93),Z5553,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,⟨(R Z3047 u124 124),(R Z7541 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4998 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1487 93),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u64 Z2452 64),(R Z6572 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3434⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5149 u78 78) u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1813 u103 103),(R (R (R Z5854 u60 60) u112 112) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6834,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3708⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z2001,Z6076,Z2001,Z2001⟩,⟨(R u64 Z2842 64),Z7239,(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1344,Z5576,Z1344,Z1344⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6408,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R Z3205 u128 128),Z7625,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z315,(R (R Z5035 u76 76) u103 103),Z315,Z315⟩,⟨(R u29 Z1507 29),Z5768,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6610 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5177 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1830,Z5954,Z1830,Z1830⟩,⟨Z2750,Z6925,Z2750,Z2750⟩,Z3756⟩,⟨⟨(R u93 Z1082 93),Z5427,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2089 45),Z6126,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2867,(R Z7324 u104 104),Z2867,Z2867⟩,(R (R Z4224 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4728 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1385,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2324 109),Z6442,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3267 64),(R Z7770 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5059 u78 78) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5804 u60 60) u124 124),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5216 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1873 45),(R Z5998 u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,Z7054,Z2775,Z2775⟩,Z3813⟩,⟨⟨(R Z1144 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2160,Z6164,Z2160,Z2160⟩,⟨Z2952,Z7492,Z2952,Z2952⟩,(R (R Z4360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4964 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1415 20),Z5652,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2361 109),(R Z6534 u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3353⟩,⟨⟨(R Z509 u76 76),(R Z5103 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1727,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1727,Z1727⟩,⟨(R u49 Z2589 49),(R Z6756 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩,⟨⟨Z936,(R (R Z5250 u79 79) u103 103),Z936,Z936⟩,⟨Z1960,Z6034,Z1960,Z1960⟩,⟨Z2809,Z7096,Z2809,Z2809⟩,Z3861⟩,⟨⟨(R Z1196 u88 88),(R (R Z5507 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z6224,Z2199,Z2199⟩,⟨Z2999,(R Z7522 u98 98),Z2999,Z2999⟩,(R Z4484 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4624 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1304,(R Z5560 u103 103),Z1304,Z1304⟩,⟨Z2247,(R Z6362 u98 98),Z2247,Z2247⟩,⟨Z3105,Z7546,Z3105,Z3105⟩⟩,⟨⟨Z255,(R Z5015 u76 76),Z255,Z255⟩,⟨(R u93 Z1491 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),Z6580,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3455⟩,⟨⟨Z567,(R Z5161 u78 78),Z567,Z567⟩,⟨Z1818,(R (R Z5861 u60 60) u124 124),Z1818,Z1818⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6842 u98 98),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3718⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R (R Z5300 u60 60) u79 79) u124 124),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z2033,Z6084,Z2033,Z2033⟩,⟨Z2846,(R Z7257 u104 104),Z2846,Z2846⟩,(R (R (R Z4112 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1349,(R (R Z5584 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z6416,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R Z7706 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5042 u76 76) u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5783 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2515 113),(R Z6618 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3540⟩,⟨⟨(R Z693 u16 16),(R Z5182 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1834,Z5962,Z1834,Z1834⟩,⟨Z2757,Z6950,Z2757,Z2757⟩,Z3761⟩,⟨⟨(R u24 Z1098 24),(R Z5438 u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7329,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4918 u60 60) u76 76) u78 78) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1392,Z5637,Z1392,Z1392⟩,⟨Z2329,Z6498,Z2329,Z2329⟩,⟨Z3318,(R Z7803 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R (R Z5068 u78 78) u79 79) u112 112),Z459,Z459⟩,⟨(R u93 Z1592 93),(R Z5810 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),Z6678,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z883,(R Z5226 u79 79),Z883,Z883⟩,⟨(R Z1920 u103 103),Z6006,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z7064,Z2779,Z2779⟩,Z3821⟩,⟨⟨Z1148,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1148,Z1148⟩,⟨Z2166,Z6190,Z2166,Z2166⟩,⟨Z2978,Z7496,Z2978,Z2978⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4971 u76 76) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1440 96),(R Z5680 u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2383 45),(R Z6542 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩,⟨⟨Z517,(R Z5111 u78 78),Z517,Z517⟩,⟨Z1736,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R Z6796 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3671⟩,⟨⟨Z980,(R (R (R Z5255 u60 60) u79 79) u124 124),Z980,Z980⟩,⟨(R Z1974 u104 104),Z6048,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2818,Z7154,Z2818,Z2818⟩,Z3874⟩,⟨⟨Z1200,(R (R Z5518 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2212,(R Z6254 u98 98),Z2212,Z2212⟩,⟨(R Z3022 u60 60),(R Z7527 u98 98),(R Z3022 u60 60),(R Z3022 u60 60)⟩,Z4553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4636 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,(R Z5564 u103 103),Z1327,Z1327⟩,⟨Z2257,(R Z6370 u104 104),Z2257,Z2257⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7553,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5021 u76 76) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1495 93),(R Z5756 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2499 49),Z6590,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3462⟩,⟨⟨Z574,(R (R Z5166 u78 78) u103 103),Z574,Z574⟩,⟨Z1822,(R Z5865 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R Z6856 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3726⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R (R Z5307 u60 60) u79 79) u124 124),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z2044,Z6096,Z2044,Z2044⟩,⟨(R u64 Z2851 64),Z7307,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4712 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,Z5608,Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z6424,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3229,(R (R Z7733 u98 98) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5047 u76 76) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1533 93),(R Z5792 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),Z6630,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3551⟩,⟨⟨(R Z746 u16 16),(R (R Z5186 u78 78) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1852,Z5978,Z1852,Z1852⟩,⟨Z2764,Z6955,Z2764,Z2764⟩,Z3774⟩,⟨⟨Z1114,(R (R Z5451 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2136,Z6144,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z7377,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4333⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1401,Z5642,Z1401,Z1401⟩,⟨(R u45 Z2333 45),Z6506,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,Z7825,Z3326,Z3326⟩⟩,⟨⟨Z472,(R Z5088 u78 78),Z472,Z472⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R Z5815 u60 60) u124 124),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R Z2574 u98 98),Z6690,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3632⟩,⟨⟨Z926,(R (R (R Z5232 u60 60) u79 79) u124 124),Z926,Z926⟩,⟨Z1936,Z6014,Z1936,Z1936⟩,⟨Z2783,Z7086,Z2783,Z2783⟩,Z3830⟩,⟨⟨Z1167,(R (R Z5496 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z2183 u98 98),(R Z6204 u104 104),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2990,Z7513,Z2990,Z2990⟩,(R (R Z4411 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4978 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u29 Z1472 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2394 45),(R Z6550 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3390⟩,⟨⟨Z524,(R (R Z5122 u78 78) u112 112),Z524,Z524⟩,⟨Z1787,Z5839,Z1787,Z1787⟩,⟨(R u113 Z2614 113),Z6803,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3679⟩,⟨⟨(R Z985 u84 84),(R (R Z5277 u79 79) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1981,Z6060,Z1981,Z1981⟩,⟨Z2831,(R Z7205 u98 98),Z2831,Z2831⟩,Z3880⟩,⟨⟨(R u24 (R u20 Z1214 20) 24),(R Z5527 u112 112),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2223,(R Z6262 u104 104),Z2223,Z2223⟩,⟨Z3037,Z7532,Z3037,Z3037⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4648 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1333,(R (R Z5569 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2270,Z6382,Z2270,Z2270⟩,⟨(R u64 Z3169 64),Z7583,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5026 u60 60) u76 76) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1499 93),(R Z5762 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R Z6602 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨(R Z586 u16 16),(R (R Z5173 u78 78) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1826,(R (R Z5869 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2734,Z6887,Z2734,Z2734⟩,Z3735⟩,⟨⟨(R u29 Z1044 29),Z5419,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2055 u8 8),Z6114,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u24 Z2856 24),Z7313,(R u24 Z2856 24),(R u24 Z2856 24)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4723 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1380,Z5621,Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),(R (R Z7742 u98 98) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5051 u60 60) u76 76) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1566 29),Z5798,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z6646,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5209 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5990 u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2771,(R Z7009 u104 104),Z2771,Z2771⟩,Z3797⟩,⟨⟨Z1138,Z5474,Z1138,Z1138⟩,⟨Z2156,Z6152,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7381,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4957 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1408,(R Z5646 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z6516,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3335⟩,⟨⟨Z495,(R (R Z5097 u78 78) u112 112),Z495,Z495⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6750,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3639⟩,⟨⟨(R Z931 u84 84),(R Z5243 u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1943,Z6022,Z1943,Z1943⟩,⟨Z2787,Z7090,Z2787,Z2787⟩,Z3854⟩,⟨⟨Z1190,(R Z5501 u112 112),Z1190,Z1190⟩,⟨(R Z2188 u98 98),Z6216,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2994 u124 124),Z7517,(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4444⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4993 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1483 29),(R Z5693 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),(R Z6560 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3427⟩,⟨⟨Z538,(R (R Z5130 u78 78) u103 103),Z538,Z538⟩,⟨Z1799,(R (R Z5847 u60 60) u124 124),Z1799,Z1799⟩,⟨(R Z2649 u60 60),Z6812,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3690⟩,⟨⟨(R u20 Z991 20),(R (R Z5286 u79 79) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1990,Z6068,Z1990,Z1990⟩,⟨(R Z2838 u103 103),Z7209,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u29 Z1261 29),(R Z5543 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨Z3043,Z7536,Z3043,Z3043⟩,(R Z4592 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4611 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1292 93),Z5555,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z6282,Z2242,Z2242⟩,⟨(R Z3048 u124 124),(R Z7542 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4999 u60 60) u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),(R Z5701 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2457 u16 16),Z6574,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5152 u78 78) u112 112),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1814 u103 103),(R (R Z5857 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2677 u84 84),(R Z6839 u98 98),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3710⟩,⟨⟨(R u20 Z997 20),(R Z5296 u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2003,Z6078,Z2003,Z2003⟩,⟨Z2843,Z7246,Z2843,Z2843⟩,(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4683 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1345,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1345,Z1345⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z6410 u98 98),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨(R Z3206 u128 128),(R Z7691 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z317,(R Z5036 u76 76),Z317,Z317⟩,⟨(R u29 Z1508 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R Z6612 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5179 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1831,Z5956,Z1831,Z1831⟩,⟨Z2754,Z6946,Z2754,Z2754⟩,Z3758⟩,⟨⟨(R u93 Z1083 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2107,Z6128,Z2107,Z2107⟩,⟨(R (R Z2887 u104 104) u128 128),Z7325,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4912 u76 76) u78 78),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1388,(R Z5630 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3272 64),Z7778,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5060 u78 78) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5807 u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2532 49),Z6664,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5217 u79 79) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1905 109),(R Z6000 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z7055,Z2776,Z2776⟩,Z3816⟩,⟨⟨(R Z1145 u88 88),Z5479,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2161,Z6170,Z2161,Z2161⟩,⟨Z2965,(R Z7493 u104 104),Z2965,Z2965⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4965 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1416,Z5666,Z1416,Z1416⟩,⟨(R u109 Z2363 109),(R Z6536 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3359⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5106 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1733,(R Z5827 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2591 49),Z6772,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3647⟩,⟨⟨(R u20 Z941 20),(R Z5251 u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1971 u98 98) u104 104),Z6036,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2810,Z7122,Z2810,Z2810⟩,Z3866⟩,⟨⟨(R Z1197 u88 88),Z5512,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨Z3011,(R (R Z7523 u98 98) u104 104),Z3011,Z3011⟩,(R (R Z4503 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4628 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1307,(R (R Z5561 u103 103) u112 112),Z1307,Z1307⟩,⟨Z2249,(R Z6364 u98 98),Z2249,Z2249⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7548,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z267,(R Z5017 u76 76),Z267,Z267⟩,⟨(R u93 Z1492 93),Z5707,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),Z6582,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3456⟩,⟨⟨Z568,(R (R (R Z5162 u60 60) u78 78) u124 124),Z568,Z568⟩,⟨Z1819,Z5862,Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R Z6848 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z5302 u79 79),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z2035,Z6086,Z2035,Z2035⟩,⟨(R u24 Z2847 24),(R Z7265 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R (R Z4124 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,(R (R Z5585 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z6418 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7707 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z323 u8 8),(R Z5043 u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5786 u60 60) u124 124),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2516 113),(R Z6620 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3542⟩,⟨⟨(R Z694 u16 16),(R (R Z5183 u78 78) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1835,Z5966,Z1835,Z1835⟩,⟨Z2760,(R Z6951 u104 104),Z2760,Z2760⟩,Z3763⟩,⟨⟨(R u24 Z1107 24),Z5439,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2121 109),Z6136,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7346,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4919 u76 76) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1394,(R Z5638 u112 112),Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z6500,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R Z7804 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z460,(R (R Z5069 u78 78) u79 79),Z460,Z460⟩,⟨(R u93 Z1594 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6680,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3595⟩,⟨⟨(R u20 Z894 20),(R (R Z5227 u79 79) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2780,Z7082,Z2780,Z2780⟩,Z3823⟩,⟨⟨(R u24 Z1154 24),(R (R Z5491 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2174,(R Z6194 u98 98),Z2174,Z2174⟩,⟨Z2979,Z7497,Z2979,Z2979⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4973 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5681 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2384 45),(R Z6544 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3382⟩,⟨⟨Z518,(R (R (R Z5112 u60 60) u78 78) u124 124),Z518,Z518⟩,⟨Z1737,(R Z5834 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R Z6798 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3672⟩,⟨⟨Z981,(R Z5256 u79 79),Z981,Z981⟩,⟨(R Z1975 u98 98),Z6050,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2820,Z7165,Z2820,Z2820⟩,Z3875⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R Z5524 u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2214,(R Z6256 u98 98),Z2214,Z2214⟩,⟨(R Z3023 u60 60),(R Z7528 u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1328,(R Z5565 u103 103),Z1328,Z1328⟩,⟨Z2260,(R Z6372 u104 104),Z2260,Z2260⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7555,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z277 72),(R Z5022 u76 76),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1496 93),Z5757,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2503 49),Z6592,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3463⟩,⟨⟨Z575,(R (R (R Z5167 u78 78) u103 103) u112 112),Z575,Z575⟩,⟨Z1823,(R (R (R Z5866 u60 60) u112 112) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2719 113),(R Z6857 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3730⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2047,Z6102,Z2047,Z2047⟩,⟨Z2852,(R Z7310 u98 98),Z2852,Z2852⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R Z5612 u112 112),Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6426,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z7734 u98 98),Z3237,Z3237⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R (R Z5048 u60 60) u76 76) u112 112) u124 124),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1535 93),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z6632,Z2522,Z2522⟩,Z3560⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5187 u60 60) u78 78) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨Z2768,Z6956,Z2768,Z2768⟩,Z3793⟩,⟨⟨Z1120,Z5452,Z1120,Z1120⟩,⟨Z2138,Z6146,Z2138,Z2138⟩,⟨(R u49 Z2901 49),Z7378,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4934 u60 60) u76 76) u79 79) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1404,(R Z5643 u112 112),Z1404,Z1404⟩,⟨(R u45 Z2334 45),Z6510,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,Z7835,Z3327,Z3327⟩⟩,⟨⟨Z475,(R Z5093 u78 78),Z475,Z475⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5817 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6692,Z2575,Z2575⟩,Z3633⟩,⟨⟨Z927,(R Z5233 u79 79),Z927,Z927⟩,⟨Z1937,Z6016,Z1937,Z1937⟩,⟨Z2784,(R Z7087 u104 104),Z2784,Z2784⟩,Z3843⟩,⟨⟨Z1174,Z5497,Z1174,Z1174⟩,⟨(R Z2184 u98 98),Z6210,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2991,(R Z7514 u104 104),Z2991,Z2991⟩,(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4985 u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1473 29),(R Z5688 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R Z6552 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3413⟩,⟨⟨Z531,(R Z5123 u78 78),Z531,Z531⟩,⟨Z1788,(R (R Z5840 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z6807,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3680⟩,⟨⟨(R Z986 u84 84),(R Z5279 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1983,(R Z6062 u98 98),Z1983,Z1983⟩,⟨(R Z2834 u103 103),Z7206,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3881⟩,⟨⟨(R (R u24 (R Z1225 u8 8) 24) u32 32),(R (R Z5529 u60 60) u124 124),(R (R u24 (R Z1225 u8 8) 24) u32 32),(R (R u24 (R Z1225 u8 8) 24) u32 32)⟩,⟨Z2224,(R Z6264 u104 104),Z2224,Z2224⟩,⟨Z3038,Z7533,Z3038,Z3038⟩,(R (R Z4579 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4663 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1335,Z5571,Z1335,Z1335⟩,⟨(R (R Z2290 u76 76) u112 112),Z6386,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R u64 Z3171 64),Z7584,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5030 u76 76) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1500,(R Z5764 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R Z6604 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩,⟨⟨(R Z588 u16 16),(R Z5174 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1827,(R (R Z5870 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2742,Z6903,Z2742,Z2742⟩,Z3738⟩,⟨⟨(R u93 Z1070 93),Z5422,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2056 u8 8),Z6116,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 (R u24 Z2858 24) 64),Z7314,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩,(R (R (R Z4179 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4724 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1381,(R (R Z5622 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),(R Z7748 u98 98),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5054 u60 60) u76 76) u124 124),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5799 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6654,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5213 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5992 u98 98),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2772,(R Z7011 u104 104),Z2772,Z2772⟩,Z3799⟩,⟨⟨Z1140,Z5475,Z1140,Z1140⟩,⟨Z2157,Z6154,Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z7390,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4357 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4960 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1409,(R (R Z5647 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2338 45),Z6518,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3337⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5098 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5822 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6751,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5244 u60 60) u79 79) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1945,Z6024,Z1945,Z1945⟩,⟨Z2797,Z7091,Z2797,Z2797⟩,Z3855⟩,⟨⟨Z1192,(R Z5502 u112 112),Z1192,Z1192⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨(R Z2995 u124 124),Z7518,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4995 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1484 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6562 u98 98),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3430⟩,⟨⟨Z554,(R (R Z5133 u78 78) u112 112),Z554,Z554⟩,⟨Z1800,(R (R Z5850 u60 60) u124 124),Z1800,Z1800⟩,⟨Z2660,Z6813,Z2660,Z2660⟩,Z3691⟩,⟨⟨(R u20 Z992 20),(R (R Z5288 u79 79) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1996,(R Z6070 u104 104),Z1996,Z1996⟩,⟨(R Z2839 u103 103),Z7212,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1278,Z5544,Z1278,Z1278⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨Z3044,Z7537,Z3044,Z3044⟩,Z4593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25498 ok25498)
