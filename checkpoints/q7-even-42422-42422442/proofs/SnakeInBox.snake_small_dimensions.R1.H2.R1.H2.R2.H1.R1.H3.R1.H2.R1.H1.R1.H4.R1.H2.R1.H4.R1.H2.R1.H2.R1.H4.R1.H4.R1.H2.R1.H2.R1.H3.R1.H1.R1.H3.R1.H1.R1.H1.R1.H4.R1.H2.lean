import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 130853024677926) (lf 57349)) (node (lf 130304007577741) (lf 98961281417232) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 9371909865326282195008) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 6124985639985762959368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 598025) (lf 1335312) (lf 598025) (lf 598025)) (node (lf 1080969475564880044) (lf 7527136358968959959068) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 64327135043605) (lf 16845438984) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194609) (lf 129751499767816) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 131954281152576) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 747682760361295894) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 7231916388498450808846) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88255274414894044026257412) (lf 131954482479182) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 1135001672419491884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 1130533261190987832) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 9076843001849941131286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8781695110963702595632) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 1116998268757737488) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 1144026463994495052) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 6125057697579801018376) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957921293) (lf 131954482479120) (lf 24740957921293) (lf 24740957921293)) (node (lf 93089501971846011145191444) (lf 112161729380396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087519248530) (lf 1135002774548742190) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 123158993305676) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980386013) (lf 1130504672546062372) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393785) (lf 129751902421006) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1035927981531652258) (lf 1144050657881211000) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 1116988373153202222) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1044943975603830854) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 6789194542823244169252) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 8781541992974418231352) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 136347495546896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302231113) (lf 9372081013107238862932) (lf 5302231113) (lf 5302231113)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 11544059948) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 123156980039726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 828747553117241358) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 101164465455116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261038683465875464) (lf 1008913531129298998) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466539) (lf 138552693194836) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1130511269750145062) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 8560181044298291658772) (lf 1024123) (lf 1024123))) (node (node (lf 3825508361) (lf 12885426192) (lf 3825508361) (lf 3825508361)) (node (lf 8412670170696942895236) (lf 7527172400960118521908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 8707745998485074772004) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 127556503011396) (lf 9597689991)) (node (lf 3288702993) (lf 109961632350236) (lf 3288702993) (lf 3288702993)) (node (lf 7583899665) (lf 792718755695558664) (lf 7583899665) (lf 7583899665)) (node (lf 140203773485231) (lf 8707691939896383438856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11678113926) (lf 14227767363) (lf 11678113926) (lf 11678113926)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475966664) (lf 738675560972320788) (lf 136354475966664) (lf 136354475966664)) (node (lf 9150688575524852891828) (lf 82472901722126) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14832345229) (lf 1117002671837872200) (lf 14832345229) (lf 14832345229)) (node (lf 8389107741) (lf 139654889193596) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1130512369932877872) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 96767089967126) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 954857684640038928) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 8559919828922833928200) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473729) (lf 7305703377987562766374) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 8707691961886615994416) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 864791188308672528) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15638012041) (lf 918844280381472840) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930637) (lf 8559955857719852957704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13422895238) (lf 107213926793232) (lf 13422895238) (lf 13422895238)) (node (lf 12282405043) (lf 7822320292945868685340) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 1130484879725854732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074417) (lf 6789041407241773760524) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1946329107) (lf 819749701120606252) (lf 1946329107) (lf 1946329107)) (node (lf 8120639543) (lf 112163608428616) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956932425629850) (lf 891797948437413910) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421719) (lf 96766553096206) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1026919682631049378) (lf 1008922877850550356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187618913452080) (lf 819750794927980590) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 12349300792) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 130851950936086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3260771) (lf 9003074054247129382960) (lf 1089541)) (node (lf 105015240155303) (lf 954873077803057168) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097464516) (lf 1008923970718318670) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 8560027915313891016712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81000833945388945089052676) (lf 878296495806578716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 1130537656284774412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867123) (lf 90169349013516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 900818892459933748) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261812) (lf 139651667968076) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832803997) (lf 1130512369127571492) (lf 14832803997) (lf 14832803997)) (node (lf 1693419988264484920) (lf 6789140490831622602772) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3825524773) (lf 819740897712504848) (lf 3825524773) (lf 3825524773)) (node (lf 97926681115943860034904130) (lf 9371909855430677545006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986864231) (lf 1130534361642156102) (lf 7986864231) (lf 7986864231)) (node (lf 3473693) (lf 8781442902787499622436) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 8781695115361749106744) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 1135023662652096528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510207049) (lf 9298276037806919712880) (lf 6510207049) (lf 6510207049)) (node (lf 69826572574767) (lf 6789194527430081380360) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 139649654702126) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711868629) (lf 891797947900542990) (lf 16711868629) (lf 16711868629)) (node (lf 139104933028053) (lf 9076842996352382992396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 153935386148872) (lf 918839888039215168) (lf 153935386148872) (lf 153935386148872)) (node (lf 2056363) (lf 136353804124246) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 1130531060959739942) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 134150351650836) (lf 2056435) (lf 2056435))) (node (node (lf 7046897713) (lf 14227767312) (lf 7046897713) (lf 7046897713)) (node (lf 98530627489893313900199942) (lf 8855355988668131672116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 8707755005684329529380) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 129755660517446) (lf 10134610055)) (node (lf 62125695672337) (lf 117658213859356) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716463577138528272) (lf 882790748243132424) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1080995317913796782) (lf 7305793433487435923464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140973581) (lf 15033720928) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 116560447045686) (lf 135801968418983) (lf 135801968418983)) (node (lf 778267) (lf 1130500273425743892) (lf 778267) (lf 778267)) (node (lf 69827109511255) (lf 7305649321597894688782) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1835164) (lf 112163272900684) (lf 1835164) (lf 1835164)) (node (lf 8523358271) (lf 8855220876281263800364) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1071953478740197424) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 8707691947592964833302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 90673421238059478307651620) (lf 819750793317302288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 1144014369366589494) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465828) (lf 76974940848136) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178821) (lf 9002803832771928522790) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 7305793455477668479024) (lf 1335429)) (node (lf 26941189316623) (lf 1080963973643681808) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 1080973869248528456) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824881924623630630988) (lf 6493929528659879837704) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 109962102112272) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 9150539909450900865052) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587504) (lf 6789068428839538032652) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46732801187861) (lf 1080958479508570156) (lf 46732801187861) (lf 46732801187861)) (node (lf 532537) (lf 123158724870216) (lf 532537) (lf 532537)) (node (lf 6241820749) (lf 1071941933532561430) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 8781478919489890746382) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 106115624272048) (lf 8855301942174068244526) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443613413) (lf 1130531062973005892) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 134152230699056) (lf 2483134469)) (node (lf 131404458762415) (lf 112155421147152) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 1080987063388209230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 9076536749378697986056) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479093899) (lf 900827138327379996) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 139649520484396) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134423) (lf 698139315632504846) (lf 14430134423) (lf 14430134423)) (node (lf 66528305913909) (lf 8560081960708442816524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117657878806662) (lf 954870335466537012) (lf 117657878806662) (lf 117657878806662)) (node (lf 516147) (lf 16107044942) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130537657895387172) (lf 6510338135) (lf 6510338135)) (node (lf 16712130793) (lf 6789194534027151147028) (lf 16712130793) (lf 16712130793))) (node (node (lf 3288653833) (lf 954848888546885648) (lf 3288653833) (lf 3288653833)) (node (lf 117111747322053) (lf 9372062977818008420398) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 1071984265065775208) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 7305739405685070168100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3309943) (lf 129754720993336) (lf 1543577607)) (node (lf 26941189365777) (lf 1135043453861691408) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510206993) (lf 698136016694919176) (lf 6510206993) (lf 6510206993)) (node (lf 69826438291535) (lf 8707655911099364409352) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961448974183116652550) (lf 13422362691) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 12080234548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101239497) (lf 1130533258372415502) (lf 15101239497) (lf 15101239497)) (node (lf 136905641074869) (lf 8559955861018387841038) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269899) (lf 1116999922857476160) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 136354475212896) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 1107976778201088038) (lf 942183) (lf 942183)) (node (lf 14020088513050675216444) (lf 8560027923010472411158) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1400875) (lf 16643981328) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 7379562420672666271798) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121098345) (lf 16510050422) (lf 8121098345) (lf 8121098345)) (node (lf 3359031) (lf 8707908128071660404772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 134155988795496) (lf 13355901063)) (node (lf 62126769446929) (lf 139648446742556) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 16107462768) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 1044920335634071572) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 6494001589552452780046) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 303139) (lf 1080976068271767587) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 8855301941074556616748) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 11812429872) (lf 1925283) (lf 1925283)) (node (lf 1148555360443547838) (lf 101165136543766) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 97318390292645) (lf 95662746484752) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899512329) (lf 9372026953419035902006) (lf 4899512329) (lf 4899512329)) (node (lf 1117024664621449416) (lf 6493893499862860808200) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293509) (lf 8560118003799113007142) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 8560181059691454447664) (lf 1335431)) (node (lf 61026049777679) (lf 900825483422728208) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315496973) (lf 9372062992111659581512) (lf 7315496973) (lf 7315496973)) (node (lf 132507057873069) (lf 8559964864919107715080) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 116561319460880) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443416725) (lf 1130504670935449612) (lf 16443416725) (lf 16443416725)) (node (lf 7986913395) (lf 82472767504396) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 918841538044854318) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 139651399532616) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 1130494776941264932) (lf 6241755165) (lf 6241755165)) (node (lf 9150697582724241866934) (lf 8707908115977032499214) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875364007) (lf 1135030264486920288) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 8855355985369596788782) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 8707610890496253411364) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3211631) (lf 8707746009480191049784) (lf 9463472261)) (node (lf 131404458746023) (lf 1144026463994478608) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302181903) (lf 1144052852273938510) (lf 5302181903) (lf 5302181903)) (node (lf 8855504637150434525356) (lf 7231871349203642138632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 954870333855924252) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 112161863598126) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430036119) (lf 747682759824424974) (lf 14430036119) (lf 14430036119)) (node (lf 112434528969722038816768052) (lf 7305739392490930634764) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1543675913) (lf 1116999922052169780) (lf 1543675913) (lf 1543675913)) (node (lf 1564851) (lf 117661971955796) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 792724804284579878) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 7231952420594004721684) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7046750217) (lf 11543085072) (lf 7046750217) (lf 7046750217)) (node (lf 117111747289221) (lf 7527136372163099492404) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831)) (node (lf 3408169) (lf 9002839860469435924516) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 135252279214136) (lf 2617368583)) (node (lf 35737416622097) (lf 95667980976156) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510190609) (lf 738675560167014408) (lf 6510190609) (lf 6510190609)) (node (lf 132507192090799) (lf 96766150443016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 1335374) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 131953475846196) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159665344712) (lf 1130538755930636302) (lf 123159665344712) (lf 123159665344712)) (node (lf 134705544077493) (lf 6789077437138304417806) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164998020038606868) (lf 109962102161480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 138554572243056) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1130504673351368752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105000128748) (lf 91269531746326) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15772000427) (lf 864785690750451728) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 7896071254737473241142) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803303) (lf 6124949611188743929864) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3506559) (lf 135255903092846) (lf 73735)) (node (lf 132504104607919) (lf 783712102304301084) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309182611) (lf 1130534357481406472) (lf 16309182611) (lf 16309182611)) (node (lf 7584211049) (lf 9003056017858387312648) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 112163071557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 8781397854696597929998) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1400995) (lf 1135019269370642508) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 891813891691561016) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8560181045397803286550) (lf 3187075) (lf 3187075))) (node (node (lf 130303739125925) (lf 1135002771930857488) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1144019866924728384) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 9002650693891923230728) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 8560181054193896308774) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 7231952435987167510576) (lf 90117)) (node (lf 130303739076749) (lf 954862082686615568) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 9150666030031676768320) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 6789068426640514777096) (lf 1941613) (lf 1941613))) (node (node (lf 9195012228) (lf 548880) (lf 9195012228) (lf 9195012228)) (node (lf 131954281685166) (lf 7822284264148849655836) (lf 131954281685166) (lf 131954281685166)) (node (lf 12544308438262509879364) (lf 698136016963354636) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584161841) (lf 130851011411976) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161207443) (lf 17046683715) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728667) (lf 792718756635082774) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 7305703364793423233038) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413499013) (lf 136352529055822) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9371900847131911159852) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 1071957876786708536) (lf 7315693637) (lf 7315693637)) (node (lf 3449251) (lf 127553416003606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3514795) (lf 9076843016143592292400) (lf 1335443)) (node (lf 97318524510375) (lf 1135012667535654928) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 8855446073854818779212) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 6493992579054663139336) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42333143965709) (lf 138549404860432) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593337364) (lf 11543363628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 8560027917512914272268) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 1144009973803499566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1116998273120780468) (lf 131955086458956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304989) (lf 882795697320525860) (lf 15101304989) (lf 15101304989)) (node (lf 66528440295481) (lf 130851414065166) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1035923583015338118) (lf 1144052856904466556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 1135002771931119662) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 7231916400593078714404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 9076689898154307928120) (lf 11074117765)) (node (lf 8781442908838841073806) (lf 138546787237904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510207053) (lf 8855446079352376918102) (lf 6510207053) (lf 6510207053)) (node (lf 69826572574827) (lf 9002758780282980319240) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098979476296204436) (lf 131953073193006) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798001593970114710) (lf 1130504671069667342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 107761535320076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 153933104447496) (lf 1116992774085738550) (lf 153933104447496) (lf 153933104447496)) (node (lf 1466523) (lf 139652204838996) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 891803996086911014) (lf 1843297) (lf 1843297)) (node (lf 1040507) (lf 8707908119275567382548) (lf 1040507) (lf 1040507))) (node (node (lf 7046897701) (lf 13422362640) (lf 7046897701) (lf 7046897701)) (node (lf 8412670172895966150788) (lf 900818886755680308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 15838961772) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8781532974780047196196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 129755526299716) (lf 10134560903)) (node (lf 7583703085) (lf 112160655638556) (lf 7583703085) (lf 7583703085)) (node (lf 7584096273) (lf 1130500272620437512) (lf 7584096273) (lf 7584096273)) (node (lf 140203773452463) (lf 8781478916191355863048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95667109314694) (lf 14362632278) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 6125057700878335901710) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990878240020267148) (lf 1135017070347386952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1044931880975925296) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529086) (lf 7231952421693516349462) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 26941055082509) (lf 1080958476085461008) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 9150485880549023481910) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 8707493781512778776584) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506497) (lf 8560081975002093977638) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 8781478938181588418608) (lf 1106053)) (node (lf 1062944631225090188) (lf 918834384642424848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044945627757707400) (lf 7822338331533634011208) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 9002677715489687502856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13422895236) (lf 95668450738192) (lf 13422895236) (lf 13422895236)) (node (lf 12148170899) (lf 8855355975473992138780) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509764628) (lf 698140415009931276) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057856689) (lf 8559928838321111941132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3557007381) (lf 864785697394393132) (lf 3557007381) (lf 3557007381)) (node (lf 4362543157) (lf 13422411848) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1044920335768289302) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421687) (lf 7231952417295469838350) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026915284114751620) (lf 1117009268907638868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 9371765740242601426990) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 16845832248) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 9076897045045469675542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3309923) (lf 129754184122416) (lf 872488965)) (node (lf 97318524477583) (lf 1008916274136809488) (lf 97318524477583) (lf 97318524477583)) (node (lf 990904631520952460) (lf 1080981565829988430) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 8707601867903835865096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81000834017446539126980612) (lf 783715955829489692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025331) (lf 131952938975276) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104419007622332438) (lf 1130538755796418572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329415253) (lf 6494001588452941152268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145171) (lf 900827139937992756) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 14227767374) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1044925283906158628) (lf 16980353229) (lf 16980353229)) (node (lf 1693419988130267192) (lf 7305649324896429572116) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 2617548809) (lf 864776894657298448) (lf 2617548809) (lf 2617548809)) (node (lf 97926090784102505085681668) (lf 8855446057362144362542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 13288824902) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 9002803831672416895012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3309941) (lf 127555697705016) (lf 13221798021)) (node (lf 1450033) (lf 1117024657037197328) (lf 1450033) (lf 1450033)) (node (lf 7583948873) (lf 9372063014101892137072) (lf 7583948873) (lf 7583948873)) (node (lf 62129856700463) (lf 7231916385199915925512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25839664226315) (lf 12214362166) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424767508503) (lf 100067638165556) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101255881) (lf 1130512367651176462) (lf 15101255881) (lf 15101255881)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 237595) (lf 105564055650368) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 138552827412566) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 1130533259983028262) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 6789140491931134230550) (lf 2056427) (lf 2056427))) (node (node (lf 7046832137) (lf 14362001424) (lf 7046832137) (lf 7046832137)) (node (lf 98531217785703672605851654) (lf 1080962874132250676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032805) (lf 16846274670) (lf 8121032805) (lf 8121032805)) (node (lf 3244337) (lf 8781541981979301953572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 4362477585) (lf 131951865233436) (lf 4362477585) (lf 4362477585)) (node (lf 12396716473472877395984) (lf 1130511267736879112) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1144046262788374702) (lf 8560172030501967134728) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1140973577) (lf 15033172035) (lf 1140973577) (lf 1140973577)) (node (lf 105015642742935) (lf 117659958689846) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 828747553519894548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511223) (lf 8560027918612425900046) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15033958556) (lf 954875276826345507) (lf 15033958556) (lf 15033958556)) (node (lf 4228309039) (lf 7527091331768779194412) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1130534360165761072) (lf 1892515) (lf 1892515)) (node (lf 140204310388927) (lf 8781478923887937257494) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 90673421184014633310388236) (lf 864786790262095888) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899528713) (lf 8855401025763917086774) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461640) (lf 5534662808028219293704) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195205) (lf 9076590809066900946982) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 8560172052492199690288) (lf 1597573)) (node (lf 61026184060967) (lf 1116992771199516688) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1144024264971239496) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 6789077433839769534472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 109964249595920) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9371900838335818137628) (lf 16308920467) (lf 16308920467)) (node (lf 16443482325) (lf 792718755963994124) (lf 16443482325) (lf 16443482325)) (node (lf 132507124990128) (lf 81373255860236) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626131) (lf 819750800632234030) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 131954818023496) (lf 8120705081) (lf 8120705081)) (node (lf 8389369941) (lf 10403102742) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363734) (lf 9076626824669780443150) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3691372583) (lf 1117010368419266646) (lf 3691372583) (lf 3691372583)) (node (lf 1597507) (lf 7527172397661583638574) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933)) (node (lf 3244303) (lf 6789149506826970382372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 135251742343216) (lf 4630618117)) (node (lf 131403519221903) (lf 954875276826345488) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097415308) (lf 1117024657037197390) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127393965) (lf 90169080578056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 918841536836894748) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 100067235512366) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 675618011243266062) (lf 14967038151) (lf 14967038151)) (node (lf 68727329300565) (lf 8781442889593360089100) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117659959222418) (lf 963877534721294388) (lf 117659959222418) (lf 117659959222418)) (node (lf 516139) (lf 16643981390) (lf 516139) (lf 516139)) (node (lf 6510338127) (lf 1107975678689460260) (lf 6510338127) (lf 6510338127)) (node (lf 136905775456441) (lf 8560081965106489327636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7046832167) (lf 1116978477548142608) (lf 7046832167) (lf 7046832167)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 1130534363923857512) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 8560118002699601379364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 9076870042139403075640) (lf 2617319431)) (node (lf 4362477615) (lf 1144050653250650128) (lf 4362477615) (lf 4362477615)) (node (lf 7583948817) (lf 1130481580922486792) (lf 7583948817) (lf 7583948817)) (node (lf 69826438094895) (lf 8781442887394336833544) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593089371192508422) (lf 13423370312) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950549) (lf 1071941932995690510) (lf 16711950549) (lf 16711950549)) (node (lf 139104664461525) (lf 9002677718788222386190) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 138553498501216) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 11141341222) (lf 942187) (lf 942187)) (node (lf 14020088513050138345532) (lf 9076536757075279380502) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3154485291) (lf 16912449552) (lf 3154485291) (lf 3154485291)) (node (lf 127007083520135) (lf 7527136373262611120182) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584161865) (lf 16846340214) (lf 7584161865) (lf 7584161865)) (node (lf 3424567) (lf 9003056033251550101540) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 135255500439656) (lf 13356032135)) (node (lf 91882494649641645491191824) (lf 6715389547731715719196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 108860778528776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288473609) (lf 16107044931) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 138550679928886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 1130531059751780372) (lf 2056413) (lf 2056413)) (node (lf 69826975162455) (lf 6789149494732342476814) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 9150449846254446313516) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 16845766704) (lf 1990851) (lf 1990851)) (node (lf 1148555359906676926) (lf 7305793441184017317910) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 97318390292621) (lf 954858784151683088) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 918839882334961728) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 6789041405042750504968) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 8707691956389057855526) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 8707755012281399296048) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 105558351282192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 1008918473160114252) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 8707538817509052563464) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 123156241842192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 882790748511567884) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 6493992581253686394892) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 95668451000366) (lf 117110136348821) (lf 117110136348821)) (node (lf 136901614297269) (lf 13690847308) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 792723704772952100) (lf 8389369885) (lf 8389369885)) (node (lf 9372063017957162926262) (lf 9003056021156922195982) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005338427527) (lf 1117024659922944112) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 954858784151945262) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1130538759554515012) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 9002758795676143108132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 107764488110136) (lf 10000343173)) (node (lf 131403384938639) (lf 116553870327824) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 9150666041026793046100) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368015970476) (lf 7305658325498614562824) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552966797) (lf 1080953531236483100) (lf 112711552966797) (lf 112711552966797)) (node (lf 828761849185206420) (lf 11677581358) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577650839) (lf 1130494775464869902) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028083) (lf 8560117989505461846028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3825393685) (lf 1144021519816441908) (lf 3825393685) (lf 3825393685)) (node (lf 1564843) (lf 123159530176596) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 1130500274633703462) (lf 8523604047) (lf 8523604047)) (node (lf 16712114361) (lf 9002839851673342902292) (lf 16712114361) (lf 16712114361))) (node (node (lf 3825606693) (lf 11677319184) (lf 3825606693) (lf 3825606693)) (node (lf 8412670172896167502018) (lf 7822284277342989189172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 15570526312) (lf 16577847527) (lf 16577847527)) (node (lf 3375405) (lf 101166076067876) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 8560181070686570725444) (lf 4764852231)) (node (lf 62126769446959) (lf 98966515908636) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583932433) (lf 1130493675550572552) (lf 7583932433) (lf 7583932433)) (node (lf 140203907735783) (lf 7231952413996934955016) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597698182) (lf 639043) (lf 9597698182) (lf 9597698182)) (node (lf 105015777091751) (lf 136351522422836) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475983060) (lf 10403037198) (lf 136354475983060) (lf 136354475983060)) (node (lf 9298276040563618513108) (lf 7305586271203111387150) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164998020038606860) (lf 109964249645128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 139654083887216) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 882802294390292528) (lf 1892581) (lf 1892581)) (node (lf 139105000128732) (lf 6789194535126662774806) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11745452171) (lf 900814488306286608) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 8265006136212335362102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 6493884492663606050824) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 134151425392676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899020805) (lf 3539327) (lf 135256305746036) (lf 4899020805)) (node (lf 132504104607917) (lf 7379508363183486566428) (lf 132504104607917) (lf 132504104607917)) (node (lf 8929188018558074372242) (lf 1130537656016338952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584210993) (lf 127552476479496) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 12885540928) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 10403086356) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 9076545759876487626766) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1466531) (lf 116561319460942) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 900814488709169196) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130512370469748792) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 9076689879462610255894) (lf 3195139) (lf 3195139))) (node (node (lf 130303739125901) (lf 1144009971319816208) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 9150539929242110165056) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 9076437670186895654920) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 8781541983078813581350) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 7305739412282139934768) (lf 286725)) (node (lf 792728653582860428) (lf 1116991671687872528) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490495625) (lf 9298276011418640646208) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478797) (lf 7231790284410349322248) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109960357789828) (lf 1597456) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281685164) (lf 9298023790048298139676) (lf 131954281685164) (lf 131954281685164)) (node (lf 12544200348022960848916) (lf 1130481581190922252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107241) (lf 135249057988616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 138551351017536) (lf 466999) (lf 466999)) (node (lf 2056395) (lf 1130500273559961622) (lf 2056395) (lf 2056395)) (node (lf 136905775440055) (lf 8560081961807954444302) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125906229502117) (lf 138551552344142) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 8855446056262632734764) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 129752439291926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3162467) (lf 127555160834096) (lf 1597587)) (node (lf 97318524510351) (lf 918844280247222288) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 9298239989218691383372) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 6789140484234552836104) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217707533) (lf 10469531676) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593222676) (lf 116559775957036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672326) (lf 1130533258238197772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9224480056519836713138) (lf 8707601870102859120652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087519248516) (lf 819754099167117364) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136351858475188) (lf 136353133035596) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832804045) (lf 1130511269615927332) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 135249460641806) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035927981061849222) (lf 10469212176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 8265096203806836424750) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1130533262130511942) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 8560081973902582349860) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3195253) (lf 108863999754296) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 139646433083408) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583948877) (lf 9150666042126304673878) (lf 7583948877) (lf 7583948877)) (node (lf 69826572574823) (lf 9076545756577952743432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980775231620) (lf 11677491246) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 136351119769646) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 882790748645785614) (lf 15101255893) (lf 15101255893)) (node (lf 134706483601589) (lf 8560181039900245147660) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 153935386165268) (lf 1144014371850010678) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056371) (lf 123159664394326) (lf 2056371) (lf 2056371)) (node (lf 193520556818524) (lf 1130512369261789222) (lf 193520556818524) (lf 193520556818524)) (node (lf 2072827) (lf 127553281785876) (lf 2072827) (lf 2072827))) (node (node (lf 7046733833) (lf 13690830864) (lf 7046733833) (lf 7046733833)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 16846258284) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 107763145932836) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 8781695123058330501190) (lf 11208302727)) (node (lf 35737416605713) (lf 10469621788) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473472877428808) (lf 828747552714588168) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 1144046262788374758) (lf 9076626821371245559816) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9346855575561) (lf 14362001475) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 112162400469046) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 747682760227078164) (lf 761939) (lf 761939)) (node (lf 9298276040562678857908) (lf 6493992582353198022670) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075613) (lf 1144024269602144328) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 783720898397323308) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1130531061630828592) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 7305739397988488773654) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 59926672416781) (lf 1135001672419213328) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 9371846809433940754486) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 8781280757807751200776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522881) (lf 8707655927592038826022) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 9076626843361478115376) (lf 1138821)) (node (lf 1062946280693858444) (lf 100060793061392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 81372987424776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739467) (lf 98966985670672) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 7896161312436369653788) (lf 16308936883) (lf 16308936883)) (node (lf 14295916741) (lf 738675560435449868) (lf 14295916741) (lf 14295916741)) (node (lf 132507124990184) (lf 78074720927756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704491029) (lf 900814494413422636) (lf 5704491029) (lf 5704491029)) (node (lf 466997) (lf 116561655005256) (lf 466997) (lf 466997)) (node (lf 8389402717) (lf 1130531059885998102) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 7305739393590442262542) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1026919682161262724) (lf 1135023667417153620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 7379562416274619760686) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 891820488761327684) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 134150485868566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 9076870037741356564528) (lf 2483101701)) (node (lf 131403519221927) (lf 1080973869248479248) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062962225558880396) (lf 1117010363385823310) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590605) (lf 8781388844198808289288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017453136398098436) (lf 810737553593761820) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 99517816152213) (lf 136350985551916) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 10403020812) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867093) (lf 8707610877302113878028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145159) (lf 918833290969448500) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 14362001486) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 1071946881670430756) (lf 14832738461) (lf 14832738461)) (node (lf 136905775554793) (lf 8560027921910960783380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7046750245) (lf 900805692213133328) (lf 7046750245) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 9150593962542034059310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 16845946950) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 96768029491236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3162487) (lf 8781713129760258621496) (lf 1105927)) (node (lf 3288719405) (lf 1135039055815114768) (lf 3288719405) (lf 3288719405)) (node (lf 5302198289) (lf 698134917183275016) (lf 5302198289) (lf 5302198289)) (node (lf 69826438324271) (lf 7305703361494888349704) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 43433863553039) (lf 12886237248) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258023) (lf 105565196386356) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950551) (lf 1044920335231418382) (lf 16711950551) (lf 16711950551)) (node (lf 136905641205973) (lf 135249326424076) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1286299) (lf 1080969474624847936) (lf 1286299) (lf 1286299)) (node (lf 1126004372394033306) (lf 139652339056726) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 876645) (lf 1071947981182058534) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 7231862349700968775702) (lf 2072701) (lf 2072701))) (node (node (lf 7046897673) (lf 15033171984) (lf 7046897673) (lf 7046897673)) (node (lf 98531217821732469624815622) (lf 7896161325630509187124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258185) (lf 16375832692) (lf 7047258185) (lf 7047258185)) (node (lf 3391797) (lf 9076689887159191650340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 129757942218856) (lf 13355835527)) (node (lf 7583834161) (lf 136349911810076) (lf 7583834161) (lf 7583834161)) (node (lf 12396716473472743178256) (lf 891797947497889800) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1144046262788341934) (lf 8707745983091911983112) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288473615) (lf 15033983072) (lf 3288473615) (lf 3288473615)) (node (lf 135802505322663) (lf 123157516910646) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1130504671472320532) (lf 1827037) (lf 1827037)) (node (lf 66528440148023) (lf 8781388847497343172622) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1835200) (lf 954875284275494988) (lf 1835200) (lf 1835200)) (node (lf 8523341879) (lf 864785691690139692) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1130537658700693552) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678942) (lf 9002839852772854530070) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 90673421238059478307651596) (lf 900815587817930768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 9150593966940080570422) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 6051171642093026263048) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 96768163708966) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 8707746005082144538672) (lf 1138823)) (node (lf 61026184060943) (lf 1135007169977434128) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315497029) (lf 9150548940839411433544) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091627) (lf 7231799291609604079624) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 112163272884240) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 8855446047466539712540) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443416773) (lf 1130500272888872972) (lf 16443416773) (lf 16443416773)) (node (lf 132507124957360) (lf 6789077436038792790028) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 117108525670547) (lf 864786796906020910) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705081) (lf 136352864600136) (lf 8120705081) (lf 8120705081)) (node (lf 6241820701) (lf 16845553686) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968363702) (lf 101164599672846) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120685952352403462) (lf 1135024766928781398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 900815588220796974) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1071964473856475204) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 7305658340891777351716) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 7305793459875714990136) (lf 4630683653)) (node (lf 96218744414351) (lf 1080976068271767568) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302214727) (lf 1144046255204073550) (lf 5302214727) (lf 5302214727)) (node (lf 9298240007368016167116) (lf 6494001586253917896712) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049477) (lf 107212853329948) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 105564793733166) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038103) (lf 1130485979371716622) (lf 14967038103) (lf 14967038103)) (node (lf 68727329169461) (lf 96766418878476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 1008913530995081268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 16912449614) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 11007123492) (lf 8523620447) (lf 8523620447)) (node (lf 16712130745) (lf 9002803822876323872788) (lf 16712130745) (lf 16712130745))) (node (node (lf 3825524745) (lf 1134992876326060048) (lf 3825524745) (lf 3825524745)) (node (lf 112713432342661) (lf 9150404814656219037748) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 1099005862830047336) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 8707691955289546227748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 130854232637496) (lf 4764803079)) (node (lf 3288719377) (lf 1144052852273938448) (lf 3288719377) (lf 3288719377)) (node (lf 5167980561) (lf 698139315229851656) (lf 5167980561) (lf 5167980561)) (node (lf 110620845065368920025317422) (lf 9002803816279254106120) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723237347941498886) (lf 13691543628) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711852233) (lf 1130534357884059662) (lf 16711852233) (lf 16711852233)) (node (lf 139104664461493) (lf 6124994650483552600078) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478020865789331144716) (lf 1135014321366990912) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389140541) (lf 139653010145376) (lf 8389140541) (lf 8389140541)) (node (lf 876611) (lf 16845684774) (lf 876611) (lf 876611)) (node (lf 114852565098911132447113276) (lf 90170020102166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745468587) (lf 17046683664) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 864791189248278582) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032777) (lf 5239505895649074839560) (lf 8121032777) (lf 8121032777)) (node (lf 3522871) (lf 9076843009546522525732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 135255768875116) (lf 7305658333200028598407)) (node (lf 106114751783085) (lf 7379472334386467536924) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 1130533257969762312) (lf 16309215443) (lf 16309215443)) (node (lf 7584211053) (lf 8707908112678497615880) (lf 7584211053) (lf 7584211053))) (node (node (lf 10035244958226898321416) (lf 16643981347) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076626847213796245654) (lf 139650191573046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 1130533258775068692) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 7305658328797149446158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 1117004868713644108) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 882806692436803640) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 8560172038198548529174) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 130304007577771) (lf 1080959575597105168) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028745) (lf 1080969471202017344) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 8559928836122088685576) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 8781478932684030279718) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 108863462883376) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 954868679756480528) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 1080976068271784012) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 9076473698983914684424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 123158389325840) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 105564659515436) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1130511268005314572) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 6789140486433576091660) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 107214061289518) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 116561923440716) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1130500274499485732) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 9076842997451894620174) (lf 2039929) (lf 2039929))) (node (node (lf 127005875298439) (lf 1135039058432458864) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 963865983540903982) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 13154607172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375385) (lf 9076545771971115532324) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8560181064089500958776) (lf 11074084997)) (node (lf 131404458745999) (lf 117653516173328) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 9298239993616737894484) (lf 7449731087) (lf 7449731087)) (node (lf 9298226494919463764140) (lf 8560036922513145774088) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774704907278172292) (lf 1134996726765027356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098979476296319140) (lf 116559910174766) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 792718756098211854) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320661) (lf 8707691942095406694412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3825393673) (lf 864791194952532022) (lf 3825393673) (lf 3825393673)) (node (lf 1564827) (lf 131955623329876) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 828753601303609382) (lf 15101321431) (lf 15101321431)) (node (lf 16712016057) (lf 101165002326036) (lf 16712016057) (lf 16712016057))) (node (node (lf 3288637449) (lf 12080021520) (lf 3288637449) (lf 3288637449)) (node (lf 7822338331541218279556) (lf 9150449850652492824628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 16846225512) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 7305793448880598712356) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 108864805060676) (lf 4764917767)) (node (lf 62125695688721) (lf 100066027552796) (lf 62125695688721) (lf 62125695688721)) (node (lf 7584096329) (lf 747682759421771784) (lf 7584096329) (lf 7584096329)) (node (lf 132507192058031) (lf 7305739390291907379208) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95667109314694) (lf 1597518) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091735) (lf 138550545711156) (lf 105015777091735) (lf 105015777091735)) (node (lf 136353804878024) (lf 16845488142) (lf 136353804878024) (lf 136353804878024)) (node (lf 9298276040563618513076) (lf 8559964868217642598414) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663780156267462668) (lf 1008916280780783688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 138555109113976) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1130511270421233712) (lf 1925349) (lf 1925349)) (node (lf 139105000063196) (lf 8560081966206000955414) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 15772016811) (lf 918828887084204048) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 9150449851752004452406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 6789032397843495747592) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408193) (lf 6789194543922755797030) (lf 3408193) (lf 3408193)))) (node (node (node (lf 139273) (lf 89620666875920) (lf 139273) (lf 139273)) (node (lf 105564995961004) (lf 7896017197248293535772) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 8781713103371979554824) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 116561118134336) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 16845537300) (lf 1826971) (lf 1826971)) (node (lf 136905775538359) (lf 91268994875406) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1351717) (lf 117660831105102) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1044936279022436408) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 108861718052886) (lf 3219847) (lf 3219847))) (node (node (lf 97318390243469) (lf 819754091852234768) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 9298113881832055013440) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787)) (node (lf 3178833) (lf 8707908129171172032550) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 8560118009296671146032) (lf 90119)) (node (lf 1062946280693907620) (lf 1135006070465789968) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595131529) (lf 9372062987713613070400) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 7305577260705321746440) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 109960357789828) (lf 94568939094032) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 7527172387765978988572) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 698139315498287116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107185) (lf 6124958620587021942796) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 139650862661696) (lf 8120639543) (lf 8120639543)) (node (lf 1663131) (lf 828747553654112278) (lf 1663131) (lf 1663131)) (node (lf 136905775308983) (lf 8781442890692871716878) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 810742502000967812) (lf 963886881576763476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047669808) (lf 9298276000423524368428) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 9076870023447705403414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 8781713125362212110384) (lf 7158066364012550996100)) (node (lf 131403519221931) (lf 109956397858832) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 1144030862041055310) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 7305649318299359805448) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217805837) (lf 13087506460) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617996332616565440534) (lf 1071941932861472780) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007157) (lf 8781388846397831544844) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 864790095440904244) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 138552156323916) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353237) (lf 891802896575283236) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264583224) (lf 82473304375316) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3288653861) (lf 810733698323546128) (lf 3288653861) (lf 3288653861)) (node (lf 46734412161093) (lf 8855401021365870575662) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1071965573368102982) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 8707655926492527198244) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3228021) (lf 8707908139066776682552) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 1117009263874179088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302231057) (lf 9372026971011221946454) (lf 5302231057) (lf 5302231057)) (node (lf 69826572574799) (lf 91268592222216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828892453707908) (lf 12080930868) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150857) (lf 1130511268139532302) (lf 14430150857) (lf 14430150857)) (node (lf 139104933028069) (lf 8707908114877520871436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 153935386165256) (lf 900827140743299136) (lf 153935386165256) (lf 153935386165256)) (node (lf 1400987) (lf 131955757547606) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 1044926383417786406) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 130851816718356) (lf 2089211) (lf 2089211))) (node (node (lf 3825606665) (lf 638992) (lf 3825606665) (lf 3825606665)) (node (lf 47834058006599) (lf 8265042163909842763828) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 1130537662861443182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 8560181053094384680996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 127556637229126) (lf 13355786375)) (node (lf 62126769446957) (lf 116558702215196) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396644405983100600336) (lf 1130504670667014152) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 9372026984762366017710) (lf 101164197019656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 26939175854093) (lf 14362894422) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 12214452278) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 792718756500865044) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 6789140487533087719438) (lf 2023543) (lf 2023543))) (node (node (lf 1573020) (lf 112155421147171) (lf 1573020) (lf 1573020)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130533260654116912) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 8560117995003019984918) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 90671650296583557193433100) (lf 810743593928343568) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 1116992771199713334) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 9002641686692668473352) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 8781442903887011250214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 101166881374256) (lf 1204357)) (node (lf 1433647) (lf 954863182198259728) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 954873077803106376) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 6051207670890045292552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 105564055535632) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 8855392004271011168284) (lf 12282388627) (lf 12282388627)) (node (lf 16443416787) (lf 747682759690207244) (lf 16443416787) (lf 16443416787)) (node (lf 1085498367919587504) (lf 5534689831825006821388) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5704687637) (lf 963877534184423468) (lf 5704687637) (lf 5704687637)) (node (lf 8120639541) (lf 117661166649416) (lf 8120639541) (lf 8120639541)) (node (lf 6510321693) (lf 1130533258909286422) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323383) (lf 8560117990604973473806) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 864786791201767470) (lf 12953526449) (lf 12953526449)) (node (lf 15638241445) (lf 1044942876092203076) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 135249997512726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 130853695766576) (lf 4630585349)) (node (lf 105015240155279) (lf 1135017065582231568) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062970472097464460) (lf 1144031961552699470) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 9002749773083725561864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 864780749122306076) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 138550008840236) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650899) (lf 16845471756) (lf 16577650899) (lf 16577650899)) (node (lf 68727597867061) (lf 6789194529629104635916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100065692762246) (lf 954862087988478004) (lf 100065692762246) (lf 100065692762246)) (node (lf 499755) (lf 15033172046) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 1130534359360454692) (lf 16980353181) (lf 16980353181)) (node (lf 136905775554745) (lf 6789149498030877360148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825606695) (lf 85767141687312) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115941660810297348) (lf 9150666020136072118318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 7231952429390097743908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 9003074058645175894072) (lf 1006706695)) (node (lf 35737416622125) (lf 1144046255204073488) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096335) (lf 1130480481410842632) (lf 7584096335) (lf 7584096335)) (node (lf 61030076637231) (lf 8560081958509419560968) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 43433863536651) (lf 12885450816) (lf 43433863536651) (lf 43433863536651)) (node (lf 65424633159703) (lf 109963242962996) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711868617) (lf 1130531059349127182) (lf 16711868617) (lf 16711868617)) (node (lf 136905641205941) (lf 6789068429939049660430) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269907) (lf 1116998271643877440) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 131956428636256) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 1130534359494672422) (lf 876647) (lf 876647)) (node (lf 14020088513050675347516) (lf 7305649325995941199894) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10920940896786848186376) (lf 16107044880) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 127008023060679) (lf 9371900851529957670964) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 16846323828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 9076870068527682142312) (lf 11208417415)) (node (lf 7583703057) (lf 138548935098396) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 107761266884616) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140957193) (lf 16107044899) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 891797948303196180) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 90169483231246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15033958556) (lf 1008918479804039244) (lf 15033958556) (lf 15033958556)) (node (lf 8523341871) (lf 7822284272944942678060) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 1130538758212337712) (lf 1925315) (lf 1925315)) (node (lf 1148555360443678910) (lf 9076626829067826954262) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 90673421238059478307602444) (lf 918829986595848208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028805) (lf 9150666024534118629430) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621465800) (lf 6124958618387998687240) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260741) (lf 7305739406784581795878) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 107763951239216) (lf 1204359)) (node (lf 61026049810471) (lf 1144014369366392848) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167947789) (lf 9371909869724328706120) (lf 5167947789) (lf 5167947789)) (node (lf 132507057873101) (lf 7305586267904576503816) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 13086867472) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 828747552983023628) (lf 14295802005) (lf 14295802005)) (node (lf 132506990739632) (lf 8559964867118130970636) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 99516339626117) (lf 918829992434565166) (lf 99516339626117) (lf 99516339626117)) (node (lf 991289) (lf 138551887888456) (lf 991289) (lf 991289)) (node (lf 8389369933) (lf 747687708499165220) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 108861181181966) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100617059360903) (lf 1117015865977405536) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 918829986730311726) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1130534361507938372) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 8560036937906308562980) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 8560172056890246201400) (lf 4630814725)) (node (lf 131403384971431) (lf 1135019264605519888) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449731143) (lf 1144050653250650190) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167084) (lf 6789149491433807593480) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093893) (lf 954852741669879836) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 109962840309806) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650887) (lf 738675560569667598) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389332) (lf 7231952416195958210572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117659959222406) (lf 1080962877555081268) (lf 117659959222406) (lf 117659959222406)) (node (lf 94905178124558540946620442) (lf 17046683726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054863) (lf 16845668388) (lf 6376054863) (lf 6376054863)) (node (lf 16712114409) (lf 96766955749396) (lf 16712114409) (lf 16712114409))) (node (node (lf 7046897703) (lf 1144000075715018768) (lf 7046897703) (lf 7046897703)) (node (lf 125908377247941) (lf 7379562419573154644020) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1130537662458789992) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 8781478931584518651940) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 134152767569976) (lf 1543626759)) (node (lf 7583703087) (lf 94568469331996) (lf 7583703087) (lf 7583703087)) (node (lf 7584096333) (lf 1130484879457419272) (lf 7584096333) (lf 7584096333)) (node (lf 140203907735787) (lf 9076590792574226530312) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105863934074886) (lf 13690830915) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 101717107957927) (lf 123157382692916) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950537) (lf 1130537656418992142) (lf 16711950537) (lf 16711950537)) (node (lf 139104664330421) (lf 6493929531958414721038) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164980977407000588) (lf 918844288233209928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074925) (lf 136355548954736) (lf 4094074925) (lf 4094074925)) (node (lf 942147) (lf 828759098861748272) (lf 942147) (lf 942147)) (node (lf 139104664527069) (lf 6789149499130388987926) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11611234443) (lf 783720896249823248) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 7822284278442500816950) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108807751488355205487820872) (lf 6051162634893771505672) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 127554355527716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3473791) (lf 134156391448686) (lf 1122313)) (node (lf 132503030849709) (lf 7527055294175667142684) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 1071941932593037320) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 8781695088973470040072) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 16644333688) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 109964048269376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 1071941933398343700) (lf 1827027) (lf 1827027)) (node (lf 113038991888536552793096246) (lf 8560036925811680657422) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1368227) (lf 1117004870861127756) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 9371810775139363586092) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1130511270958104632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 107762206408726) (lf 3162371) (lf 3162371))) (node (node (lf 95119232770189) (lf 1116988373152940048) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 1116998268757852224) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 8707502788712033533960) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 101166210285606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 8707908134668730171440) (lf 1335435)) (node (lf 91277957880799342247591950) (lf 1080969471201902608) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 1117004865827618892) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 82472499068936) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 24740957888523) (lf 131952334995472) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 891797947766325260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 7231862344203410636812) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 1008913530592428078) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184565) (lf 117661435084876) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 828752501791981604) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393833) (lf 127552879132686) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 819750800901554310) (lf 1135043458626453624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 1080959575597367342) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 16845930564) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 91270471270436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 8707755016679445807160) (lf 13221568645)) (node (lf 7010555477762724118670) (lf 131948912164880) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 9372062998708729348180) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 8707610875103090622472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918820095354028164) (lf 1135014318951071772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098979476296319124) (lf 117659421818926) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976533143) (lf 1130500273023090702) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320629) (lf 9076626823570268815372) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3825377289) (lf 918834390481076278) (lf 3825377289) (lf 3825377289)) (node (lf 2056383) (lf 136353669906516) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 882796796832153638) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521933496) (lf 7305793440084505690132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7046832165) (lf 12214255632) (lf 7046832165) (lf 7046832165)) (node (lf 8412634141899923931268) (lf 9298023803242437673012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 8560172045895129923620) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 9076843027138708570180) (lf 4765048839)) (node (lf 4362477613) (lf 105563585773596) (lf 4362477613) (lf 4362477613)) (node (lf 6510157841) (lf 1130494775062216712) (lf 6510157841) (lf 6510157841)) (node (lf 140203907735727) (lf 8560117987306438590472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11678113930) (lf 14228414548) (lf 11678113930) (lf 11678113930)) (node (lf 135802505339063) (lf 139650057355316) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354475983048) (lf 698140415546802196) (lf 136354475983048) (lf 136354475983048)) (node (lf 9298276040563618382004) (lf 9076473702282449567758) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10537312397) (lf 1080973872671359048) (lf 10537312397) (lf 10537312397)) (node (lf 8389107757) (lf 139654620758136) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 891809493645049904) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 9076590800270807924758) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8633859947400709554314) (lf 94563234840592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 9371810780636921724982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 7231754255613330292744) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440961) (lf 7231916401692590342182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899086345) (lf 107212852920336) (lf 4899086345) (lf 4899086345)) (node (lf 131953275027628) (lf 7527091322972686172188) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327672045637) (lf 10402988040) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129722695729) (lf 9003074032256896827400) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 117660629778496) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728715) (lf 738675561106538518) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 6789194530728616263694) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3557138469) (lf 131948912164899) (lf 3557138469) (lf 3557138469)) (node (lf 11806208975238779568176) (lf 7896125292435443646508) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 1130531062167699512) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 8707908120375079010326) (lf 3318163) (lf 3318163))) (node (node (lf 130304007577765) (lf 900818886352863248) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 9150548936441364922432) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 6051198663690790535176) (lf 15772246187) (lf 15772246187)) (node (lf 3211601) (lf 127554489745446) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p31843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7c8d151d982be059a8ebc22b222947562b4856b004d474e21383be884b109420f8508a3a3057c02080be812b08940fa809503bd473e37c8576a39b1a2c2f442ed85d20bb41a651cb871e0a0a413c85f104e15628e4d13f0c711fc60bb81a48eff1dfc3f8484d90ba21328e3c5b707f247162c685ec907f1fe432a8819107d470e0af811ea38317d431c51bf85c606928dec395005e0eba8ddc5f50cd146e634285b30cd146b61ce91aca36f1a1433451b583ba0d328d9c5b7073e0ff41ed51ad809246b28d8c5b9223546be1ce858d235b100c1e051ab8d321bda8d4c00b0036165c24a83c0a34f002c00b91a5892e047a8d1c1f3069946863f587f4a33f002c00b8499056e048a8cec7170e3216ec89851978ff2465c2eb519b89f210a28ccc201084e030225ac56d0cdd12c625a84b10a11465e40c8830a32b15b436d51938e2a19842bb50ed80e643b28c8c69b0b2e15da336c39d0cd9463e1c7816685ef16bc25183cc85eb0bd419c82f6a31b162c39b85eca317162c39c85ec8f27213c3c95189801e002c0975187801604c2397c69b0e5e1c621ebc39f07ad46162048088a30701b41ed50d380e6434a8c0c4b707ad04de01c8083002a0302099c137002e04ca8bfc70322313ace0ba8043030d1b9618b831117791b7e75886791d6518fe372855f0dbd18ee31f855d0c7545f628f8432a2f71d0428b80a52266183c0f6884190d21efe42087be97fb1abc3588bfca2f3166c0c74491892214228bbc08f017945d61bb82eea2e715d4013517181f604c28b7c55d0ccd306e229846308b6306a845c2210e86422a8b6c0fb024545ae08d82bea2d3023c06c471b811e030238bc7170ace1c6a897c373225d459e16a88750fa7215c3e9447388e61a92422c85f1089459604780daa2c705e40eb8026a2c300642bb515f8b620f2e1cb83ca90930e5c02f83cc907b20f4424515d85120d328adc049023d45660bb85bf0aed455e02980551ff145562df80650345454e10889f0940f454c50386ad1405454e35786b114911f2e42787ca90072064401486f8fe61ff2403c86f10e2201a8a8c3f507d231ba8a7c1d5047d361e2288c1099f3361c14c8cf88907120c8a6c8671017215c405514b873a101401f83c0a29315dc3a486a10a11218e2d985e887030d9c1c0478190c61e0440e854490ab219c39387838f0621521d6c39507591fce42e87f2a28f13d4283842a8e9f1d043a7514580c6021289ec7492279450e155834ca2830e542bf83ef075944fe0fa834ca27b1a74284513b83aa025406c51398dae1d6a063c0fb023d030e061800d018d1f8e3f18544a26f14941d8842aa26b1d1c2a087110ee1441e2f286968da70d9c88346c18da61b042bb513386be183c3a947e3870a208441187e28ebb1d1c1ba853f0ee216ec290875d0bea0492898c53f225944be0ea8275048944b63a383750ee544ae295875c824b1d143ad875d0d3616442bb41218242003c092408b82ea00f42cc82b503190226045800b011144a602483bc8efb007400b80da8ef700243be877aa24f17ec208512180e24482892c7470df21dc427b86a4a247420c40d47a190ae1e82890c39f098217041ef511f86f61dd288ec58d0775446e0bb82e1034944661bc876ea22f16e40d2511582ee16e40d151138b1617a2888c16d0a46059a887c29106994436292842ea2170a241785105a20a0362884c0490245441e1aa8384a20b0074098510386a242023bac7470ee944061ce81750096009a425c4710a111dfe3bf884a99a733546698508a1ff166c02583bea1fb20643f847af90be1eba87dc5b721e543e607e834c8137054404d50f78452088c1a650f5812e036a1ecc39f07b143ce1cf83daa1db0e7c87650f181b6007409750ef8bea1992876c5c507b543ae07d812ea1d3046408a8026a1cf054c0b450e583aa0912871c5c121c30e7c1ef50df873e17141ef50dd88e2127a3c6c84f0f1920d64278834a1b71a6c36d50d98a3e10aa86bc52121ab1d143ae47eb90be1faa869c5c50349203e438880e8f7b21943de50d1a10e2072409c8231025433e3f888190f6143363e788570f4d1dbe3a3876ea1971fac42f882ea193054406d425b84e2096c4f650c78d5e0d6c3a850c5a17e430e2fa8636a1831f3c42b88668be3075412045ef8bde156c2f850bf8ab6157433250bd8f2e21aa85dc09d0c0642ba85cc5bb0e2942561ae9094a16f420c43050a586b2429285ac2f921670d0412450b182f205ec1a650af83aa0822840c7430c8e4202856c40f0a1142ae3a286330ebd1ece3a087b2a153003406d50a780d2036a3c4c7890fa20b52852c7410a361abc3a850a3904a0e0a3d2c7dd0f3721943d247858f0a1e6a3e6c7dd10ca1f32850c3a10746142284fc46f090d427623784a8a13702e40c1820aa1330a9c84850978c1607b284ac51b0c161d4a849c289212307541a6508f8296146c0ac4825a10e1f723d9c51b0ea119b62cb83c08cd721743d940e18cd6159433640df81be005407047e590f60e043c3c7870fc91de63bc88250ab1422e8458766a11b0884845c8770f8f21043e347c390e21f0a844c0fb004d421e4328862a10b018406d508390e221ba840c3690a761d9c1c287ab90de21c43ed47978f0a1eaa1c4c7a510ca1e5a1c3c38906560e1a83fc40d085141f61808365070d) (ReplayFast.packedGroup 6 0x492c06987f50ff603a43f587b71f823efc7518039248e47ac7a88015002e42547e88201026e02f4209815f1e5a00d407c83ad0ef616140658fd3032a0b141638fb3071e1cec1935095882a160c1d483ad08fa00d48e18f2c9f833e7c92587f3105a1fdc41d926524fe4a240db8fbb071e3f042bf85d70ce20a141008fd89f833f04100828504fa19c4343820f0bae3f0c2a69094a51303a475440d381a63f5a943c08d0066105c054846702a63a962a1816881a70f847e7924b0fe620b43fb879324ca016c21c927f036e3eec1c780d301ae083c10c8283250e19c42bf85d681a7034c06b808d041e086475282830d0e3a9a7e6c2c5059e0c9c39a8fcc81a302348e48033082e1fa43f687910f1a0344055820f03c209f2402c05910094a1e7e08fc304021a1c13f4fc98826105409b82011f91485e1ca805902e6485a942c5210ebd4a0e2bd867d232d4a062a1816ca4ff15ec33e85d6a4fb018c8b8527b8b7a4382908c3ff011120160469211239103de1ca808d239200cc07b87e88f1f02a43c78804a4f308047da40f7801203dc0985241a482020a7dec4051f7949de0af8120a4eb0ffc7e752738a3e10a290bc08d0066485a917cfb31d3a48bc7d74fa39f4a3e8c9178e9aa39300cc8e452718e7a17ba937c585075d49b6587926b82522b8a934c03f24cf16341df52658b4e16c47e352638b6a1ccc2f65261807e019c042525f8b6a1cb4903525d851e04128c9d1931f663e4c0d98fa0a42f485c8e4522f806647242d2922ea4b701948c8525990021fb292bc267210119b624e866ca4ab019c1ec5253881e026a694cd271a52142285ac3772169494620b83aca49f0eb42a583caa28b018c8a29241801e04c291dc737093d485e00487e8a423490406951e59f5e105c74e51e38126107c89348318b4a0f2a401c803106147362d28683079621bc23551c9882e45027e5c593077d3ba67768ee9087a3f2a776c439086e3bb28c9d1931f4a06bc7cb5193836e07247c85191845a45ee2df81a2a27317141ee51338b6e0f72882c591239143c68509216a18f16ec8c95097808248ea84ac5ab23c921c61af917a90bf01a4882485d80d243c242bc35f212d213e03080828cef16cc90842df8cee0b7a415c589239920a61ce919090471cec8f142f7872e0bda410c741226520663a291388ebb1d748984159829605623aac7410ea906060b8818082b7052c0ad415d829605720aac14b02a9055e0a5815687530e541d443ab872a0eaa0cac17303290f361cb83cc8ec71d0c3b147698e861da23b2c7430ec9205e3a090948fcf1d0486347518e821d421e4c39707911d4e3a087528ecf1d0c3b347d58fce1f523d6c7e70f591f6641188208f1f1f643c747f990321fe23e7c8570f9d13ae43884ea8fa321c43e84801909e20023c5c85f0f15002642e80088ab320ac2ac477790521562275c81709d500263bb8008a49b15b431b524b8b62017c21c83caa49316f41eb520180b64802923c06323d5460e1cf9182a2f305d48bc515582ee4552239c74908e5457e02f915ea24f0e84893512b8e8a44aa894c39d225144761ce911ca23701bc88d4105829e0412352c7490d49077e0bc81de8edb1d1c3b647718e8e1dc23b9c7470ee5068e0bb81a2834305dc0d04411874210420b1c14d02c5063e0ba818e831b05d40c6418982ea06220c5c1750315067e0bb819e877b0e741de43c3873a0f0a300c74b0c011d6e3a2875a8eb31d143ac43dd873e0f7214ac17b052911ee1d1847a830f05d40c3475f8e8a1d7a3d9c3610f650efe1ce83be87770e741dd44c18b8213028d8c06f236102560bc8094a3af01ac8eb513586f244d287fc39d21fd42ae29590aaa48b016c02f8ee2a4870d0419d82f0a4831e443f4523f87f643ca339c6730bad46ae38f91aaa47b023406a523b82be48e608e9237803a02f291ac067246716f487952318bea18d2917d1a1079548b60328082a3a7164c8e9522b85064244142522980c6020a849c283050a08e61bb9092834b01940bb91550b7e08dc11c81a4a44f01948c047b78fb21eda912c40f085d06960d2922385ae0d32910c0610109487e041800d01b9487601f84052289486e2dd85f50aed42a68548082a4330b8c39a8326a37f05dc17185c3034146060bb91be90cb17048c0480990ca20223d2c7a506fd1cbe2e182e30e5d485e89e8509020611ea24dc2010509124624d8490875f0e541d740958bf2025290ac2e1064d434e0bb90d287bf0e7c03983dea1a70b84869521380da43828dfc5c3237d07ee0fd834ca1bf01cc86f44c1873e01c426083dca4231a242f5520f82a648361be81669067217c41951ad8b0a120435c479190ba1e4241dc84f10750b7e0f2858308360b7a3ebc58d092e46b219bc8710fae0cda905c38f050948262b285e8a40f1a6c3895205887e47cc90052038b1217d43428638a40316ac21f83caa3ff15b433451fd807602121edc39f0b6e10041ed51fb82ee434a8fcc70705e9445e0bb911687830e741e051f78076020a8fac3cb23e703543c987f6a3e3157433451ef8b6a17a28f6c5e90aee077432c8244a3d700e404151e98b1617b28f3c4072389474e1ce804523a5479621f865485cb12ec1728132a3c70adc24c86e0a3c30adc19451df85ca0c9a8eec38f23b1476e154834c85bf17cc30942d985b2)) (q (ReplayFast.packedGroup 6 0x4b2629a92c8a667183c28b87549043145c41053318cbe45fa997c6cb0eb547062c891c0a65b202c243532b832e45d2994c625264f18642bb532586d24bd629c92f4a6470da43b253218ca63c8a97bc53b25ed4c7e43692d6a63b0b140c983071fe24c14824531b86b61ad43a844a990f212a2403c46f0dd2121c4038764a63319243b3531785120afa98ac4f9085d4c4e2c983c0a587144c39392c30ea14c464128752a61f13fc217530d8a421d6a985c5d10e514c261ad90c10ea14c1e29092e8a60b16fc0d0530380d60912980c8270fe94bfe8418766a5fb06ac7f152fb8f5a203297cc78710b54bde3238766a5eb1ba43b252f3840a4bc62ca818ca5df1a9c15f52ed83260b4a5f0c6eb17c14bae0358026a5d318a486a52e78b761c4a972c5c107ad4b8e3298766988b1bac37a8c44a5c3042c0ac50c1a1820a8a96fc341040d4b7619d8206a5b7144c3568750a5b314ec96552d78d5a1eca8ffd19d0b7647fa96ac72725a71e0c43a52d1891e1422967c6f50ec94b3609482d4a5970db4964c6eb0ec94b1e2d985eaa58b16e40d052c38f06219a43cc81310f14b062cc8188a57f219c3c1872aa57b104428452bb8f361e7a95cc047030d4ade2c78188a56b30442ea8c32a56701c41ec52b18b1e4abe01e818aa11301a484452ada2ba1b82955c0fd05294a1e943834ca55301a4098529b88a6116c94d52a78a7e1dc2952c06d24654a8e1598120a4df120493741a580d60692950c56723fd4a7e021818aa53b163c431529b875a46848af44b38b3612ca928c04724a14a6634f8294a52f166c0258ea8a52b068c11c87f0a527011c2cc82b903194a4602283bc897f12fc870528f8b36012c1e152898126449a943c5fd03bd49e62b6855d0dc149d615a818c8967012c1e044ad896612b4284466d809219b2932c15f22ed49462c7924f8566063291ec07121f548be2c383aca42f161c9285201881a18028f9c5b70bd5479614482f2a3bb01a48b24fd58b8a068a7e4c1f106993f0e2f685b30d253ea62cc818c9f470a241bb82f29ea300f40434f4f8b1e062a777c43923993aa63f881a3031a08e40c54ea78b360632751c06523d53a7e2cd818a9a4b07f40c543db80ce0f6a51ec03d030d20ee105827c900b00f40414793803a048a2e5c23301b910ce1199168885b10b427884328a9b18ac34841a5847645ea065c6bb0aed015e77780890812032c03285cb08723f2491391eb00ae3f5475180e91e9e3d442518a3c80af032c03291eb2512172c21c805b01120f842d283cb0fe620b43fb883b10021e4c3fa878b0fd63f24065806523d63d3c202880508d6150c7d48fa3034a175c38e84db08fa15348aa820f00ae035400183ae8a9b10e402d85a507961fd43f5854d1d3e3a9c1d780031fb1153621c805b0b4a0f2c3fa87eb011a47247ec8fc2834b169421c854d0afe3aa46928d23034a3f0a7d4c08907c2172c21c805b0b4a0f2c3fb880101963f243fa878b0f261014402846b0a863a6e1c7816c900b01948f586791d36464440292871f853a6e3418fa91d364554046820f01a9470e1b88390a32f00cc20b909588d21ffc3fe87eb0fe6493a7e4c08907c2032c03285cb1f9210147eb805b087216941e587f71002465c2e8909501da11a40e491eb23c9465e2d283cb0fe620b484a86830bae15fc0e48faea12b47ac7d14fd980b6480410a91f29f9b03ec8844fa98d0619e47d44fc98b96016c21c80cb00ca02241f091f7080a47ac9178fc901d2201474f8ea30b4a0f2c3f9882d0cf215fc18b85d69f930c141868a0d14023f1614482ba9e9b170c0d140579e9a3a7c02b923c9f7f07742bb4fbd905e175a7a7c2e102653cb643783ca9e57465c1e54ea9842a195224ec49d07853a862b28634900b01948c891eb1d4d1fee2fe80d78122077a065ceef1f3e02241f085cb24961fdc3c9805b0872032c076821101ad032e0658fac8f6f49648e445cba4ea0222069d0bf10c503462d985890d0a17a2067c5890bd1032e77780890812034c0658f9f08721c7404483e124961fd43fb87eb0f16200406784051f7e4994751803923d6005400b90951fa2080409b80bd0826057c7968035075611f426d854302ca11943388284819f0f8492587fb0f6e16c402d84390e3a033c1c78327058a06542e885cb041e09f420280d104023f1440284151fb120163fb88010fea1fac1d4846508fa03de2a184da81a3492c3fb88010fea1e2c21c8ea91f89033e1f0924b0fea1fac02d8439036e10149178faf007247ac2bf8017019e45041d4803508fa470c79440cf8826105493c813681973e7c04480d301ee032c1ff8fc681973ef402c80cb07fe3d3c0db8fb1071e3f340678f2b23ba3a8407480d0819f169c1ca805902e603e401a92171d423f248a087e90cd60024067819481973ef41f083ff1e9e06dc7d8838f1f9a032c79591dd100a3a82065c5a7072a01640b980f9006a485c7508fc922821fa43f6866b001220040ca85d1019611a2402c0e9100903de92380f69d534994754528d882a4502945d14124b211a207bc0f707fe3e5207bcfbd00c605cc02c83ff1f8e03dc7504fbd87fe3ef2069c0890812034a932c0e9250d490634488629fa7162c2da872d0bd13f3e031924081a7034c7774fc186f20d32069d21101120f842028fcf072e016c7cf817324ca) (ReplayFast.packedGroup 6 0x6c40de81c7191e323464b92512362321a055c051082e367463f8d71278646cc5bc8347029e0544880820502a2053c880850709fa13d4281809f02a2053c88083eb0156078c69a40ab88062dea003c3e3006611a48cb87ff000e1e2c055405198fe35c48d98507029e13f427a850302a201441f583f11b1a440404fc1bd1a5101466b880f3195a4f0c8d98b790b12053c0a88051193e01540d881bd038e323c6468c9722022a049e78c9b0ce21a1484a8437194d01466b881bd00a235c49e191b316f2141c1a3814f09fa13d42818151013e0814694938d279605dc8d8918119fe130c69984a3121e2dfc9cd80272732451a04fcd71278646cc5bc809f0362071c11d8d42813f141c27a8151029e44042158051005635c407993c323662de404f87f50fd61e2c9d480ad0362071c58d843705ca0eac23e810d277e0f32172cd9505ca33121e6c96b19ca0694658409f80a235c407993c323662de465681c7013d0b960d28d3e813f027c92881b10a96053c67281391a020b940988d51094216bc1e6454b80aa16248d891810a9610dc540868527ba25aa540c5b914ef1cf42f4454b879616bc6e8409f80aa05440a79101005635d40d88d3d013e1ffc2a587ed0f1a4ea466081a51b0625c633d843708d1152e0a8814f220235d41d683ab0a9611f41e693bf094233ac09881391a0d027e3f5878b075a4ea42a58cc10796069421b8d8280a335c40f181e1278646cc5bc809f00aa014c0288d431a4e34249c891b1008e4e7204fcd7103c64f0c8d98b790362071c04f8d431a4e08ee6bc91b124a2342409c8cee813f35c4131825f049a071c0d881e301e64f0c8d98b79195a053c0a88397047611a43fe87f30796167c2d5809f073a440468b8d2d27c2347a11dc3971ae2098c12f824d038e06c40f1814f02a210dc21c809f2202345c6968c8b047632da04fcd7103c607849e191b316f232b428384f50856480c6ca809f12d734b46c1925119ed027e0f0802b068e053419e81391782027c53b8a8115161a141c882412362344204fc14f013e043408483ab0fd200244b58971098e1a140988d109783041c0a68a87021a042c6054b798a0e053c27a8151194231c46d083eb27a62de40f18d2b02ea4404215840b12ae009c0238cf10362071c09c8d47273e35f25bccca118e236849e983eb0a0e053c0a684f502a206f46958175220210ac2058a8716f2255c0138047030633c40858bc0a7a7053c0a8841727a6363a8d9cd71278646cc6388151029e0e7c9ed8177004e06f4695804719e24f8c0a8814f073e05dc01381bd1a56011c67890d3027e35f29f1c1391a154f860bb93df8b120d0c28185f501a215dc39c87330d494f7609c8d10a7b746cc9e853d98d761d6a9ebcd3f1a2e105c0f18b78a7a34f0c9e853d5838e35f29cfd39f1a154f4e88093a4a7a331c46b881b11a8d10fe6478d4d1a8610fc65c53cf805600bc64d53cd829a05a29e5c1bd038e347a9ddc14d067a4eea9e4c3430b7217a495b93910fe21b2c02393c786360afa9e2d3390cc931a61fa83ef18d14f0e6b881cb18fd4f0621c93c09fb315b431e443f811a039c21f8fd8a783432466243cd80aa0f329dfc14f029a011c08f53bd8bea45629ddc39102cd4ee60d68d1aa76f053c25c8130a76b060c10253b3839a07146ab924f1a3545ce0a781510ae645ca8eac14f02a247529d8c31d02cd463610c9204972f08645cb4c0b8b1213d42818c0b1782127c36b918d275f159431e53ad88061cf42f64cad995a35c29d5c0f1082e277253ac9db14ea028c5bc4cad995a370a9d4c08d01ce02aa656c347041232b40f2850709ea10bc20c93a781e227729d2c1bd1a5520de41b90fd07594e8e06d8244a7434e84025803f18b14e86634803d1a454e7e1709188a73b33bc09f8d78a737053c09f81391a3e33fc170812ea73301246704c8b98b24e340e581a30b7234aa643cc870272322a9cbd397042a08446a653978a0e13f427a85031972084c669539582a2038a9c9c1ab18c14e460a7815127214e2621c9388a723062c0ba8561004d4e3e20c841519354e369c681a7037a31729c6cd17036231629c5d38b037e06cc68b538b9a56069c6a34889814622229c4d0c9190520662938818a70f17140399296a70b0ad40c45383814e056a9c0c6170c4615da9bfc52f0eb6435435d9374a6fb1d2c2fd8508a6f705e40bb823ea6f3076c1225377873a0e8421453758c4218542bb46d58d861b542bb53738a6a4b248918544a6df074c066936ea6e3159c2ad86e0a6df09441b7865321154b261b692c883df02dc0b141eb83de0cbc0f5536d86ba02840ad536b87c60fc472e53698a521b26364875aa6cf144c35a8755229a427a9b2c5f708214d8e9448508a6c314bc86a535f86a2093c9af4fd19c563f440dc8f988e031c04123c5410ee1090e123833b04854d7e0e981eca6bb11bc27552d78cbe4b5a9add24304814d6629f92d786f61dca408c811210e4b5a9abc65304414d563d58764a11b194c8468768a6a719040c8935186e609029a7c5c303414d3628687e6a69711dc082534980d6067a9a3c4c122720bc2996d32d10cd4d162e8826320494d0e2a0912ca68316540c552ef820e4bba99fc5170ea54cf6350847aa5a71c9c9698764a67716540c453398e061dc299bc6490ec54cd62cc85950ebd))) (q (q (ReplayFast.packedGroup 6 0x32e639991ee996f00f46534cb18d16162431c4cad8d1616248f9454b8a9600e4005878b071e01424b5c14f02a215bc2b880268a97152c48bc14d231d152e2a5808300ca46149c58d63277234e22a5c34709fa0cf42ca818d194e062c101805100c2019411f854b122e25ac2fa8cad0c5603845cd8770995b101487f496b80a20184032890700ce0cf41a3823f013e25ac656939713e132b6028804d013e324c6b18d5f1a7235a404683e92319241e4838cbc973716ec3344917880e49a431592708a97080c028806100ce0cf41a38065047e027c159808b09ea140c24f8b9b0a9609cc9cb891713e1152e5cd805100c2019c19e834700ca08fc026809f029a241c2a581689737141c27a842b00a20184033809f197a324c6ad8d5f08722e6a2a5c5430a95329e0ff93409943166493a4c9f868e05340a880bf0186010c1034c9b87ce0f2a646c4950dc1322e0a7815102ee01cc0134c87807202fa641c23301bd302e1038bc18a0e053427a8151018602f4022842881c708ac0714b9b882e28c25bfcf4f0bd52dee92c83ac81c7054403580e296f3175c86591c8951701848644a818a360d843a94a7994f206c421b8d4294f310dc6af49d79ae206c46a949ad9ad206c46a64917922e25ae21e84391b4d25660398fd48fc31efc3f0491d935e277c0538a309233246448dc0e901d6313248ccc5101de320a48bc50709fa13d42818cd3086e3322487c21913e1152e2a58d4303663682483cccd036632e22a5c7cb087205342a58cf114f204345cd47cb87d23bba3dbc14f029a46923c5c14d02cd17ae2f58d390396351a2f5c1b10372358a172c1c71a7909ce00c801b0b664f7a056c5890bd5027e056809f04e603cc626427381e2027a056c09f00a2018407680f11905027e0288c93013e03a465e40ab957e0334596409f80c203bc630405180a2027c0bb878b121e245c05583e907de3632055c917121e027c05585bf0346083c6b887b701e2190402881770f1606440568d8d05ca169402d808d087247d2056c151029e027c0bb80ad004e158448b8d71121e1a0c05585bf0346083c3f881a50f6e03c4028814d09fa0cf4281841723921fb40df87cb100211b42a1816b06fa0e44139918122360c640f084c3031e015a056c9171ae2243c3418cad013e01440bb878b015616fc3f88907034a1edc078803d015a105c8e487ed100211a40df8cb70872349a48bcd71121e1a0c656809f00a205dc3c580ab0b7e1fc448387b701e2053c0a68151073e009c01e8917015a105c8e487ed10023a9423640ad807a02b248bc3ef0159243e656809f0a0e13d402881770f1610ac05585bf0fe2241c0d28d710f6e03c41a3814f02a2363c20b890f073e009c01e82051a56078c9d3490f999a368421c8a30920f16fc2fa84fd067a241a3dbc09f015616fc65685f509fa0cf43f887b71942241e34293c501a11ede6b8809f0156069464180ed0b7e1fc402881770f16326c656814f029a05441f787b70b2a00f40c68027073e327c21c805b239a150c0e4816b0632325a3dbc1bf191902ae028809f068e0cf40a880ab007a475448340ab9ae2014404f890f0156141c27a81770f1610ac1a38205122e4eac056cd8f037e348a055c1e1015600f49c840ab82ee1e2c05680ab07de32840f18d2a815705dc3db80ab0b8a0ffc87947b78f1602b43db8917991a06fc65047b781e2078c20b8d2b1a5a1edc4b8490f813e0d1c19e81510b72241e9d181a2815b02b464d4007882e001a200c10f26cd027e864809e8157141c27e84f50a06327c0f18d28813f0d1c04f8d71195a0cf411f80ab272e08ec20081bf0a9733341088d468803345c1088cb6847717d48dc40ab9ae208ec19e8347047e02ac04f820500a20534200856b120a22ac0f180a71a4e245c91f9146880335c411d80f1067a0d1c11f80ab013e0814028878b08020f842a589d703c6348c1f78d2a8a97141c27e84f50a0643ec2a5478b829e05441ce803f004d10066b8823b068e02ac04f820500a2141c27e84f50a0610ac9c5878b0802152e2a58d428f174e2c28384fd09ea140c87d93d70a97069c694423b813e35c464781a7191902ae6b88347067a432411f80ab191e320c076843922a502ae19e8347219208fc28380ab013e08140288d71195a13d411d878b0856152c48381e32755241e0788d17248a32dc2d88439011a08448fa478b867a0d1c11f823b029e054401f8027080a24344ac81e3087232da11dc14f02a20f8c2a5803f23aa009c2b8823b236e4e5c482891b03c63bb22a5cd23198a34fc0f1843904222d921e6ca25135a029c4ed423b86860f841f493131a56125424b81e31b6a33c4160829f120d02ae86480aa815b078c69140ab868e027c1028cad0a0e13d41ce842b1ae20cf411f80ab015a4e5c901938a813f01446b88cad0a0e0d1c0a7833d09ea05440ba9101007a10ac8ea8027013e432411f80ab01e202b49cb91bb0ce21a1411d8d47197234fc1f4843900b6465a11dc21103663332056c919123a105c21c8cc48157323c64184390422247204fc39f1ae2327c6c680f1082e2252028c051236602ac04f80ad082e4e2464f40ada782363204fc05118fe02ac6b88413278646cc5bc8cad0a0e0d1c0a784fd09ea140c0a89101040a480c04f8437037a34b2055cc7f236602ac6b893c316f2) (ReplayFast.packedGroup 6 0x1dfe3bf8d7ca5df0af415f92eb808e062a892c28d0d7e4492970c1d50be20914857820702ee023c0358c9f03063aa4848856925bf0a2c01352cf8d9e1cfa94dd09121620a342bb528b83263bc2696c0651a59469629681628e1f1c3c8d25275848249141225271881a103c0ef526f83b609225e0c4f50a0e2f042174fbfa1623efc1a6526980863d3a922c06b0fe120861328820a47f1a9c3a7522f8bca1a5290dc28d0699485e2af855b0e3148261a690b103b215da902cac1019a2cba901c045078547d63508576a3e701940cf51ef81d23ad2611c1d5087e42641024a95984602ec54a51cf866a08728e6c3b1085146e610391b7854e0d328d9c11b02c546b629680bb02c60acc10646638cc615da369c2590da546963858576a197183c865519983b248028cbc787070521c605d820890430d54410887110da0ccc3c383849a4b010c692518f89fe10a28c6c11b0176058a8bcc609267d458628d936c8b3b0ecc2ce5153902e146c85e936ca2731aac4135123841a082c0ea8282a2031bf43828576a19702940f64fd582be0aea777c277030a07541034eed8cb219742bb4e9f88c24a6a6e8c3e3232d35462948d508f9703b43e54d478da2351a6dac36f263119ce2d086729937015464d440186b610026d8c53b26dd369e2c693ac9b430d6497040318062485a6cac0452331357e1ae8d5e9a7b0db469e4d0b86c2342a6c7c037245d36362cc93849b07144c98d4d7d806a49ba25fc5bd097d21961af933290570e7c43242f78b7220aa02ec05d05ed33ae1588cea893b165c24e4c8b873e322a6bcc04b1d3d35d6297875a9ae301cc89c4d69809645e26b1c375225a486c3b84d5f8a324e0a6adc5190f4a4e0a6abd0ff23a608126a8ca8b0b2a06346a6c11902c5351e144811b278d350e1b0851b0f36421c0ac92ef0f6534fe289810d06c2056269ec539259d34e637e8705270134a629c83690dd24d546944d338a7e0de43b84d078a32341a696c061048534ae27981629a530c541c342cda1061d9c3b184e9059a0cda693c54522461d92691c6cb0eb1347e1208245011e4baa68dd2df057934461aa92da9a17146c0ad4491809212449894d098c6644aa683c0a302b5340e1bd865f0edd340637f91ce88471074211850899e316449de4cef86f6037a675c0fd25311276024849c8ce715ec3394ccd999a33ac0e581b91de133ae78281b11ded33366f78df1036637d2664cdef034e37b265ecee51de206ac6f84c9382522bc24d6c14f02a226b2647c7eb0bd531de03893b698d318ac05f4a7980d645924ebc01b22c1269e087810d134d26b60ba8043004d17ae2bf83ac887f370c634827318ee26b42ca8a8b00a2002c172818d056617ac037843f03964f8c678443f84e631dc2f589ad15160144037843e935b26b46b181c51a3526b60e593a4887f09cc6818d63038a346c2ca8a8b00a2002c9d9813919cd0b9617281cd0396355a172d3d51ac509ce9dd82e50b6a16246668a8b00a2002c0c6804d0a9631fc04f84fd067a09cc65c873324c633244d686710f160f843b983190e2e0f4453c93ad087e06c46498d5f232e356a21fcc8f1a86465c69f42e593ae152c6668a8b18fe0144037807100d20b941398081135a0144026809f087e06c46498cbd043202349028d5e887f10fc69c49d78a9631fc67585b913ad0b9667782e51a7133be0d881b51aad33ae6668a8b00a2002c7a78589031a006c2a58c7f067a0d0c67582f313ae006c2c48347067a0d0c281806b034209142fa80d122b21cdc3524ceb82ea16241a18503056a1cf435293270bd12a2e0218a8a999b152c63f8d35037a35c2664c347067a46fc981918099834e3469c93931a35325e0258ca698ef152c63f4c6981c6370a62ec6871a01247648e8cc91a1124766328ceb18e1038e2a5850709ea0d0c48b8d070b2a329c0ff80470086012c0c4842b057e317462880e3123931763458cb10e6e4822628ccef18e231740db8c64923b141c27a8d07194e012c021842b0016011c0ff817d122e152c8c88d0b18a224746c181cd1b612476634843d123931a666681cd1981247648e8d7d027e33c248ec9190a0e13d4215814d039a247464b4c51923200a49d08c51189a31dc20b843d18e219e4634928a9a1707fc2ca868b279218ea683c54b18fe245c6c481c11a6931666858c5918ba06a463247b780921eda67bcd0719ee31c23bfc77f235934062df822d237533be6778d009a17342c0e081b51a2d342e69e81ab1a3d34266be81c51a3d33260e68cc89a0f341c6a381ab1a55341e0dc81c51a2d34066be81b91a7933de62e81ad18b133be0e681b51a8d33ae0e181cd18b1332663881c11a55331634585b901592a2e2ca82030315152e2a58063029e05340988089099605a22a5c54b151600ec8c28cc4951746142a58cc9007a2a2c6698ce19afa34ac0d48d4699a7334c0e181b71a2d334e68f81ad1a792a2e005803900a200fc28384f524b6334c6708d75192e360c545842b198210f420b80e91461338601e81c319fe04ec6704cd39a1633c409d8d7c9993152c662ccc91afa331465b8d2b035248b46a34cc58a9635f46628d63035e351a664c54b199233146698d39036e355a669c1c9036634f2662c065198933262a58cb71992070c0d6922d1a79332668f81b7245a345a662d1eb00a1)) (q (ReplayFast.packedGroup 6 0x14bc6ba9361056e0aac0fd8162a7b739647f693d383563eb29dac2a728014e4671181ad1c694d269b08168a607043484f52e18716066e0cd87c986e61f22882c5690ade1992847d1f70076005c08f4bed860a2fb20cdc19b04f600a43a28d09071a05a40a6852f1aea4d8430e8201220a0ac40b14f3780fa394a695c5bf0ccd066e1c88371005205a49b0862915da2b040cd8193060a34ac7ee4ed58b7217a2695c02903220684982934923e616e4695819b27a534ae314868e9757028c0ab419b84aa09bc5d540298052066c1b9816c975b0d846834a95838e072c0d88ff08f630d8484742cb9de60b2c76a419b82da00a41c5802906e21ec40c8819b03424d248f985b906e22b04902825527211bee23a86fb0d7e4c0a3d8c02906e250220cdc38d005305b401481d504ea1ec45d6816902a605349ed8a950ab615942df819b0b7244bc9da8f370d1e180c8b282051a56308a79bc63522764b8254ac31902ee09d40ea87f124ea006c9f693f91e6e061454a8204a7f31d2c63053e99cf606fc719513b990242666b981cb1b7931862fa91b885cb0b946388c610392319279bd3e922b11ec60148275175a00a40ea8169029a08fc79b80610f613cde0b4814d03aa4ed43d8c07d0f62320484c4df99c8e39640d98e7a9bcf0a241774bad80521f2613a839080531f249fc802902da250618c91f327fe2b02014c16d27f21f2418c802912822bb25d2ce5900c23c224a0cac1123f01f412a8193280601849028ef08f63391c71981a71cb1039e72c80319e6e04e47b04029a7f20c645768b530f924fe418c8169006201f418f80e703c20a5c0148ac081cf05340c182b501064f7412a8bad00fa32041a6913b03ee46cc5d286ad1bf2039c6f3403183c20a5c0bd834105160a9c10280af016a009c48f894100fa00a612a819328063e4404491eb01060f847558029007e3f7c2c381810f6243f401853a786c2146c9d3540384aa064c71a540183f20d329ffc25527b94ee69dc8e5898d331a410253f982da1f241c853eb9ab2319c0e48c729ab3318c6ac81cd1ac94f4e90293919be24e440e68f04a793218c2f485b50ee92fb618b8beca31b0c640b64fd5a7a6391a74dc5f3106a184a3e4ce9b0f9134ae1598d2a923714a48c647c982da09ec3e481771faa0a249e482f30b86068c00d806b00ca246a9e5cded1be6070c6fa491b8512246c9e585e9030a162c15e53cb92360a249f5872d27460af40fe891892370a2448d93a327d64f2c1a68b4f16a207c42e88e7b209607047eb53eb8512500248dc91d03fa246c78f53c98f923f54144806f222a068c2b4940302d205349ff93cb069a07c49e49162a797362c6de81cd19014c6628d8d3f021a503a7eac7c9034247cc9a485b9240a3c7e6fe8f1f039a3c523e4d40905120bbc3e493cb1faa50145d64fd5a8120a240b687c904f605a40a693a305de4f2c17893eb0e8e1c2c1a68fd503e24c648d986db0b1650349fc935fa6be3b029f5d3eb169d501603e9404a7d72d445aa864927d51f2614482f105de1bf4383870505124e849e58169029a4e8c4eb81310f92009488054198bd2218c2da876ea63f0d8484787ad263d3d5e5a2830502523d5aa04caed1582504ca04541788f61422a0acd0b071203d2a09c19315d95046a06904aa81f4bec84f540da80e06dc0da8e7aa8170dbc97a47c9a16201f464047858f0a1f22a04c3051fed4f2e03193cb0105501e7fb8e4703823e7aa02c3171ccd500e91693cb83064f2aa00d3a122014ffe0c181170575487e030921ea7fb064c1828e36a7f70a2438182f0a76b4ed404153f99b123c541a6806922754fde1b983909a37061468d53f5a60a4d3c3b753f380ca3d329f8c245047e16fc9f7c0650fe14ed68f593b4a7db3bbc32c865d27d23bb29f5c5d1062e412c82a85b30ccd4cce18293331ccd4fa63a4929aa7cf005405f53e586fa05b29f1c7d10f394f8672c91f31fd94f7e29c8db4a7bb01f472c53dba34a02ec1598204a7af46249144eef8c4a3bba8d9c52923654f5628b84190ea54f4e71981ad1cf54f3e1b2830107054f2e01d82baa7930a2c07d82baa78f0a2c15e53c586820b029e1c3550ea14f063658d749fab05347ea834ca77718a469153b99d6a039478453378dd64cda10bc2170ec54d7e0728e66a66747cc7fb4c318c56083260dcac126662d3a54acc1b152a111c61847e18fc24d7a9dbc62722554ece3158206a75b0d4c68352e38a764b8a8cbd19710f54eae27784ff08614b7e0bd92dea75309dc0ea837b0cbe340c93a85c30be14e9e3a990bd1a154c562769314a74b0ce415d53a38e9607641a653a1830a1b3c15e539f9b622cba166c2cd0439215e5a7885715514e7630581d303d1469605d91a4a737064c7794217866a085c1695399a10e1d4a9cbc14f05164242961c6ad258507be08b81eea727188c2ce53919dfe4d247ee538da17a1eca9c5c7bf0f514e26315868ca2d345a4005871aa70b1a6438f877e9fab07dc7ea53638c4a0614105416182c202ec9b1538380de068a967c6db057d044e0898117004d44961bc82890bca44948bf8703259e44d432b865b05e20bcc4eb9159004a04c29b7c6a70e4d473629291cca6cf0ec4216533f85023c22999c64b165d47c62ad91f0a64f0644885531b86820d1c7df531986820af2981c28d0d49) (ReplayFast.packedGroup 6 0x42ea5d6cbad217a45e285dcd0b21761d4aa1cc1c520953a9e0258ea6a86f09e49fb5435801e005c04146cd8d9a15da7d4c0431f51508600f8011017d507e27c842aa827010c02082baa80b0da497b540386a207a2072ceaf01ca3bfa331c6610cc54f9e2fa85bf0cc900a60b68029169d4f768b2806d00c2102a9cfc00b023d4e7615f804705794dee33a900a859b057c166523f802a002c06042b18042004c05e421b8dae149c3af402984360dcc13c8391005205a491f802905624edc2978d75056e058c09b93dca6af149421884ff093d4d56790803d05754d161f08d8ea673159c2f44bdb86220c145ed53339d822104733526f8ad216ec9378026a64f06dc72342b1856205b28c6c1db0162494a43cc0c102c50ac6158821b04f22d3a158c879231a0ac28f6c43920390ac6158816ca0fb0d9483e86eb1d5714ec9aa4bed86d214ec1c187ab25950ac643c82b1071601f45f68b4f969e114c5974beda64e086c681865f1cb2489c5d2c2410486076c842494182522d12158cb5300fa00a443c831f15524c9c5a882b1169e182c9a2894120550ac643c831f02d24c9c5a882b120621ab45f68e5923d62e94033901d08722cba158c21b10f20c7c0b4838b279a4c9c0148aa906be23b415a82b71d5635cc7d68eb51cb242c48f5806100ca090c7f6865d035a2bb415890250db21b148f65327805248fa966c56d0aca1c6291fc2611551486e2c88636a40b01bc12151b5a32e1d9a43cc87902d945a60bc81770481430e2a08774a17346cc08d82cc85632d541588b5094f3091453c8240a11b036c9bd4f21857608740c54eab813a02940b1852d1641306e0309164970b165431b47698dea1da25b3c74b236925062c485e9123f159431b4879a7ee086a434c7492435215e2df87f0909714944254841a3d600e400a80bc8f8b1aa43bc41ef8a5a07ba3ccd1f723d6058a10dc029043605a40b68b67071e0c645548ac112822bb403e8193123e500c8fb91eb02c63aac29680a516411e5637692cc894b21e4252478586a20e1226dd13d0db50b3610e929f05750ac6375830925862cea10fc3792671087615d8599057d086e0b6802904360dd41c8827f02d2086c1ba8391043a35d4365936110321a1c896854109b5086e10e81691aea1b2c0148ac104362e145a8821f06e22bb41848840843705a45609405043a35d436186cb00524edc554825103a60ac45a88b21014a01f418b920501ea1e543cc87c30f42086c0a381910326049c6f38aec856309449b0837111d22d544768b5116422bb43759375014a0c24a0f9169071a403477f90b92016403410c85c31fb908761588029043a0dd410fc27f072108765a9802902d20ac4554821f06be2b0412881d3169e2d5430586490f0a08743dd886110ae42343a9421da80a1d0484187c3059a1d8c10e8aed0dce4c9a3c2c64903a60d7c3a0833906e20af4576817d059a1eec9ce421f96a605a4158886906ea0e4412587850d4e00a41af8ac103a62d3c60d860b240a48fc3e28221043e0dac0c88aed226a379c42f8f211e461644861523f8f7a421c42b8755211b02742898beda3662cea434c2b100522aa45608b53169e2d5412881d3280a0d7c3058649247e218443487c30f7e0884074885685630ac45f68ac100523ab403e828915da064c9994ead857a16549774bed8f0a0ac45f68b529bb714ec8464bed82d200a403e8bed05120af415f92ef008e35e40af858f1bb610b45904ddb814a183c7638ebd1bc606dc9168eac97db01f45608aed03260c1406f9205286921061c6900e8d9f0d7c96d42b182d205343538ac105621644367874706ea5074858824b0d0e037c902876f0d361e140e98b5311da2104590861727024f9c38785c317da4e6c57646cf8562180c560878504a2074c5a98b5506be48fc43087c326ae2cba158c02902d20534367809d1bb61d1c1ba8785014a2c84296816305620d34938842e9eaf49c41a64ddb95821e149cf8b548f0b00a455446cf8f0a1b3c5608b5100fa0c5c7338ec1071a491c01c922d1bce504c7fb47858d9e092c56087850d7e05a4560814d0e8e0dd438090b111da4f9c32b917f27ea04cc57681931ead1e160148aa903a62d5403e9205165e03d43c293568d9f2b041c8833906e21b3c0148aa904a22d445768309201d1b3e353816900521b3ca1b8aa92872441c044807d1bb6057c05b9420a873074c590884116a550de0148b6683db4e2c0f642cd86de1f0c16654359be647cc779543386d20e12a18c091017950be18b807d0291085e1b590830fa2085c19b542d83a6079aa15c4f30a0a10a2a14c70305e5509e4128384a6af0dbc0669356a84b0c5c74454238a4a10a298fc7a70f42050a432c10d263d21061af88651082432aa10c18b0575507e1c68eae970b09741288b84a71b4e348b0541d86ea0e42a0dc1c31fc5503e0509414a81337c477f81c11dc950161b78b54a7ff38dc71081c31c794f9e36785771a02196c3b74b6784aa09845b353918c524d8295dd2bb02914cde28a9336a5fb47ac01c93e69f4b4e447d292fd1c9d4e469c881b9038a3e429fcd22923d6019417c53ed8a2a0d4c99bc10d02b14b860308065047d00a6014816c81cb039472452dd8dd61c9a15cc2b90557080c0b141fb8c524b741c8419b86d64cda014d2e1033600a49e681690e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ceca4a55319ade1a646b6552f856a5252a96c5950d2d30663be92a8982b1ba46e94be38e8e2f8c60c8c150dea374a25dc4bb0e2551963a58749073e5192a95c04303fa1c6a20dc41b075954a66d695279b3e0f9c640552589724acaa91c74b0e9205d41ce859b0aed2dee20a858316f611b27a8c0651ea1293618f94368c1b1834526860f14691836306860b146d0ab615692aaaa430f8c20a8583079600041d6545b8682516aa8fc62b0d255476290932ea8770c0ca1d551b86ea1dc27d4c2b51f51546684893a30cd1501ea0381b5035238caa8bc40d085d54560d48fecaa270f840445511880e0222a87c0f30d0228b2a86c1fd1af121260fe9268906f16c442442df883600cc41b82dea64700dc0c05197a32e4c8aa85d4e1072154260e381c11f4d541e03281a2a73f005c9cf550586760e42a81c52302c5511e40e879b210e342c540809d288d517e143945eaa0321549e154ff86aa099c30593110f091c9e187872690b30dec3b7481390262162a7ec5b707ad53ee2988544a65b360c35a932ca91f01ac88a53cba796523aa7cc36f1a4d0aae0a693b509e60aaa9fdc31b27f52eae28c8baaa24b0c6c89247cb80b61f2aa6ac35329a94b8e1b792e2897f01c425f5169868e10fc30182089a3f45a468f48078a72201a98ec20f263942561f190949ab70d746ad534780e24d1a68dc58b1a354bfe29a92ff0a89532e1cf8177299553de1af8750a9eb007408f54f386ba056aa78c1c9038e06ec71454d586ba53529ccc3552731508e24b9422a9df14d44ea54ed80de45c2a75c0ed2771375607980f11ba953a603883dca9cf005400580bca9cb17142bb5203884e480aa71ce5b07ca3972155c2b3055552eea5d849ea5ff4bfc40d54e186720af2a6fc01d001e0302a6ec0ff023d2a760ba8a9ca9b714bc3af54d988160e741d98576a7d73e948db8d6518c606e469d4d59a7d635628bbd41322ed535e1a0828924e953561b08b7488e70a3423954d3896652b60fe842ca7d74fac0e381cb1afd2a5654a94ac953b05e41034a19953a09ac50c543386aa50caa68c5950c79533e259842ca99b180c21f54cb8b8a4e02894d0ff077644a42cb82c2a32b16448ca863ca993162c2c782bca98f16341e04bff8dd61bd45ff54c586d21f8aa61cddd01e23922693c5351a4d2a5654a94c30366072471b54c3952a38f40d78e5ea983047c79054178516505a7ecc55f1fb152fe31086270785505e1a2828d282d52f62968428a97352e44dc54bba1fe0b0aa5cc9a51abe2712a5bc0a314ad2416132825912094ebe2ca92aea5a3156c9d74b8d8266041250cc9b904be2a72239c6c508e5124e24992d093db27b41358255171927b650c825313d952d69c78dc2a967164c1dd52038b26480aa58c339058152be01d82c0a36b0de438591b4a823019c7a8540d814a02845314fc18e8e0a247e053ffa8225034a5781ad038a4ffaa57ce2503723e4aa56d4ad1fba3f8c0e68e34a95b52b472781b71c9152b60dc81b5200d498e2c79262a94b01a40358de68d9b52943664b63904a0e1a366c6cd16c609844f554ab8ace156c36d542786aa509c9e154a9a95609aca5454ab9376094c4e054a984aa2ad2a53cd1106aa428aa52d4a5152e09644dc54a5849e09944dd4a9d953a09844e054a3857e1a6c967c21d259d27661a8835513c91b3612a824d13b11af635e86cc8fcb0da43f292f4a38335d48e09360a94335e499d8eb30859527e27a9469087d527629386c10eb545be43185b322dd526e189900ea9330d3416b823ea92f0ba487b494192822bb2a4ac5990db9524e76080ef1ccd0366a3b80d90aed21e600e800f10f14a1e00e828f250d4d7e9af8f14a15301848545463801a518aa48c00d0016036aa0cc58f283151162a08772a3eb42848fa850881b3275c01080d8a7974f2c0e69444a91f3b9c78781c527954bb67798ee7035a3c3a8e7c62f0d8e1d6211ac23505f10c1e0c98307239e4bb29abc7e51a794b060dc8fec9a9b14a405a8d4c9ad34b0499d8eb31ad24ae49ab548da3ee00ec00b8122a9171c1c09854899d66061c01e8ddca8db0dc4a36548784323fb2a42c047040943061008280842f420c10b84e925951d568608754a90711d428451498b824522a40c10f213d51fe31588708eab0d6c3aa44b58ace12d2151c2fd05451e4e0068792a8fb02d40b1508d803e0064846547b8b2e1b82a3cc5950c6951de00f801901b10b5617e82d4a19b43346d04bad86c22eb28dac29105e1459e1b491b48ed30db43b486f50252459aa3ad4751cb203bc75a547581e203cc6f4547384e24202a38c56b0ae21992984c6b50a26043c98447698a721da210bc287042d51bea1e90bd1b0551b618e83908d93149c364545f8252517aa35c28f05e5085e3a186eb042d519e2959466a8d3180c86a54678c5a44ae363875e819714ac895875b0c3618b406554658b6e15daa31c00b01b948e60209238a8c3510ca20545f86da1bd48b38d3ca89b1654a26545d832e08faa2dc2e7047d51660ea90af28af081ca2ac04328a7163c0c6545185221af423952438446490aa27c1c5200d513601e818ca8970984a0754498b1617a42b386dca88f180c216544583823baaa21c7ad10da4292a20c51b1b4150fe2dc9244a87b0d6428a811102b150ee1b28382a1770d8428d879b210e) (ReplayFast.packedGroup 6 0x1d243a38175000e022c2c785b313ae15dc0098f4f01aa19941a486710d1208246e284151ae6000c66e81a522a247ac64040d58e961d1434286348117367c06a8415082e022c6d78a8b1945022e6cf80d5082e310400383e51b3e035420b8cbb0b4a105420d86710aaa359c3e28cb5039206cc21c8d811a963cac913808b20ea1c7c6e043e5800e367c06a8415082e48ec2aa874b0e8e55245bc8daf194a352c0fe8d252a5606dc759859919a2360415983e52a89106e91d8747191236bc65285eb217e349206ac0071b3e48ec1e2855501aa322435b8daf08360eac6b28681181a551c205441b991236bc3a3841b0466038220dcd2b1a92160c2aa8747199e42fc9258d250fea328c3f5841a8d6f035491d83c50aaa1ff4606840b007a213c06a923b0ffa001c3c88747217e307469284390d6e32123fec0d52476322433e8dc48f23035400385eb99760eae3a58349067e1d1c33280e10b7e08fa06ac0071b3e48ec2aa83ab19562a2caa48ca30bd632ec64240038b06016c21c80ed08d242543ff87fd000620cc3f587f30f22548406a854f049a184a65ac5a50aaa334464c8cbf0b7e072c0e48c531986489c045911b19b2335c65a871f2506017265dc1a5197634ec0e5954718bd32ee0dc81b32a8e318a655c3ab000e367c91d85550e961d1c34b8b791b7a17ac655952b192206e4aa38c4e995732ec64281b9237a314a2f5c57f078a10e4aa28c090fea102c3f585eb075200d423e8cfd195e057c84743ab8ce20eac34b8dbd0d6f1d1c3a5800716f2367c65486b696f308b4423c5bf0cdd1ade66e95472a790eae6cf86710aaa0eac6de85a50afe2de21d5d23b2a92165400383ab1aaa1adc0dc88468d6f35546b981b318e61c742aa81b3035e35fc045924f1b6e544c67986b71b7132a602d843901d2374264ccccf197e06cc65d43ab8e9206949de896908723372003cdcb1b3e48ec21b83ab000e55446448daf0cf2307491d8d9f078a0eac21b80070aaa55446448daf0cf230442058417194a46f4751954e99131d2c3a29478800f48ec6cf83c5075610dc2aa874b0e9213cc3a2850102ea19c4a9f8a8b0b2a18f4aa481e1000e3224994895b12d2102c20b8c9503923264927808b093e30fc654848112f532266cf8437151648ecaa4874b0e8a165431e81e1000e15542b48c89082e32540e481cb036632646278c91249e022c01e85c3187e32a40c68cab052e4e12644cd9f086e2a2c91d95490e961d142ca863d03c2001c2bf83c50aaa30242058c89075a1facaa64007994635940788006991355242ca8a8b006a00cc6449543192a493c0e48c98aa9b10dc2d585550fea0f2c0268804aa7f48ec6cf868d075710dc3a5874902ea163c1d5857712d2105420b953e8757163c21b85550e961d243a285b92a9a18d4aa88d4b22be1fd4aa787eb1a4a32940198417075630241d685dd08fa161436d8dc0aa9f0d2419f82412a9d554620a86751839553e6a58d670cf6084c5cf554d8b72163c2aa874b06921d2419f81750ce2176caa68415082e31046a58ca51a4a359c12082131729553660e8c0912d2176c2bb554b883203a423455498e961d142ca81ff0c79551e01e884eaa8b016c21c8830aa871d2c3a4874502ea2a2c2ca8ca30aee176c31a553f988237128dec1fd026d106e019841a98832a2c6574c3f882a105c67a8a8b19111f1663a81cb1acd1ade6c88585108a352402f85b102e60e5c27987450e8e140408384811afa127c3f4866b0fe61adc41b915f0b7612846d98717058a0654329864f187e1f1462048458e921d1c2e182e30e290f963fa87eb07c91ade3a487470e261c5425082e3106e3522302c57f0d321c7c2eb882f0fd621148de83af07521adc3028c749e5733446c9805b0afe3caa695c74b0e8e08b4695553d990254ce0dc8d5487cb373c6cf83e519f9493e023924eaa5f36040e68c74aa531fc46aa55139b7a1c7c6e751519aaa06c46b9455587c2544c2aa90ff2a651556a89855507c245442599528a4771414279842b151610a28a8d5130aaa54a491d87d722a148ee8a8858f07c248ec2f785ed0b6654bc545926903fa1a4aa99c5552a5154be28284f32a5e35e4215523ba2a213cc28095331d4e48eaa99c3450da21cf415f552f8a0a13cc315842ea2a34544a89855518e60fac6d151518aaa544c8a845cd908643fa2aac3e10b9a50442aa51498692061c0c685950411366ea3281750b363666a728d49108f06c46b248438a0a13cc64b950d085d17361fa953c8aaf1c743a487470aae54cc6cd45578e3a1c8c38f8d772a5e36622aad46518e61734a9f8c6b2a4616f463c84fb073e05d4279874b0a0a0d2c2cd914918fa539462f83e1096611f487f84131d4e0a5c6bc81e128ca31cc42185550aae19e424a8c7b0e3e1ae442388350c26550a421c1752a7e31ac2cd94e518be548c2de8c7909f60e7c279874b0a0a0d2c8a48c7d28ca31cc0b983e1096611f4a91859f1d4e0a5c24a8c7b0e3e1a6435c88430ef217ccaa1cc750366325c631554198be06cc631553f87de54f66de946582ea163ca32553b805e4a32a72c74b0e920e7ca725139906644e430846058c0a001441355398e921d1ca9bc5c30e2554d63a487470e6a54ca1f2c3e51af954be3a487452a5d54ce2e084b70e2546f62bf83f3237952563a48745056a)) (q (ReplayFast.packedGroup 6 0x16cc16f455387ca015400195230b3e15540d88d491a9e10dc1e587f7100225c42a8c413080643fa2a7c349067e318c62f8c730b66090463c843704262e542ed8b9e87cb001407980ef1ace2a2c64a434b8b92000c06acea706965502002c00519020354001854f2a461adc1f285bf0aa2368c6b081b31a8915461f280030a9e551ca9185bf01aa154421c8c988aa3000c2aa840516150f96301854f01aa0f9434885512a8e155c59845518d6e36a400184052822154206ac0030a9e0014a91859f0aaa1724a3285b30b720354a8885528aaf10e421b8cd48aa731bc6318c7918be17cc21b8213107e457a2a7c0030b9a00142028c80883735ac0d88d4e81ab1a0433a8d650b6635aa002c0032a46001420180d50b7e0ea6a998dbc869701dc1a4834b067e35640e593ea81ab000c00283f70806180c06a950d10860f9434683a887cb19f433a8db2875332bc0b78419183905be6e584371b590356001800507ee100c03b86032a46167c6bc85550692082434880d50d02072c0d88d490b8635647d48da31b6e36cc6dc839700aa160421b85f30d320f2c4bf930081ab000c00284030c061a446bc834904120fdc03b95230b3e3a9c2aa834b067e35846b58d65072e015421b85f30cea15ec1e5897f1ab24fac3fa8fa90b8654c4413400580ee180c00195231d4e166c2aa83490a0a0d2c19f834502ea43fc25985cd2846125415f800528ca53942de86912a1e4faa002c003096612541a285050c0643fca1185cd000a548c2aa833f02de0ea42d985bf0b760be406a869709a6543c5f195131add0ea630183a90d26543a1d4cce9027234120b7c0030c06173400295230aaa05bc1d485b90d22543c6b08d6b086e19d460843a98c060d2419f824110be1a4ca878d611a7632fc6b5843901d6243a0b7c0030a0a180c87f8d7909e610bc05985cd2a4616cc34b90a70755035600184b3092a3a9c1a285050c0643fca1182bf1af2246c00284df063e05ba002c003000a35e428284f30c0610bc06a84b3098a022a0c3c06b01b503560018005099635e428284f30c0610bc045c0bb02d1001687f84c7251d000e2aa81752476000c1f29465000a022c4ac85c523f601cca7282c50af2166406a9191045643b487084a1096e133c0c383a91b2e331c2ab80eb087a29021d4c67d082a54ec3f487ed0fd62134400882f0752106c6e3843d19ad106e20d843d1b92168c8d5441b99aa336438f8672875301f423441879b2236dc6d98ccf1b720e540178415075a17cc2d4843d0d3243f44b3855881ab0f9404591fb00e61714a328003067e0d1406a90ed21c212e425b84c71a1a0bcc09c8cf3008e0acc93b914881ab05d41f2808b29ca16642bc91fb000a519400180770aaa19f406a953b0fd620bc0e58d6d1ab20b8c6b785a30e3e175a06ac00303963572045c3e528ca36f4a998002800b0f94a328003075236bc00281b91a9500161d483e5011636fc03991910009022e00283a91b260f94a328daf0cf205d420d8d4b29ca16646e0807323f617144ac80d5082e3294021855503fa061c8708297097212dc83a8fa30e3e0acc045441b87520f94a328daf0372000a1d4c0d507ca519491d817515161654aa494e50752105c6518c95036632421d4c17507ca1654a72923b2a9251946c88d5d0366350206ad23b01aa364caa4800481ab0f94a328003247605d406a8daf0b2a55246cc42df8362352206ac003005e15fc8a087eb105e0f94001923b0aaa00140e681b92a9236046a594952a6a01cc8c88dc120ea36fc2d1871f0cf2175a002c00507ca519400181751aca359c0dc859529ca34ea002c3e528ca0e7c001923b0e9205d40e581b11b5e352464480d50b8a4ca2001c003000a51946d64005800a0f920f2c43d1995001691d8175000a079435b8c750b2a5524a7295408117022c61f41e5800a0e7c91d85550e960d243a4833f02ea36bc6c88c7315161654aa48ca329ca15dc6b284171a9216f46d9824104260ffc5c940058d6e0b7c1cf85550e961d240ba8c7318f231ac2bd867d0b7a0e5420a85770b3231ec20d81e5189e153c93f882f105a1fac426928d1afa0ea40028c572272154c2d08c5f0366318c0fe8eb3056606dc63345a18b7a47ec03982c521c2128425b86f718f9153e63985a70b46317c63e8073232246046ac41e5882a19f42bd91c90fda1fac41a882f0bae153c2d3861318be0794039919118c5106e38f872518fa54d463342df8aaa17cc33a86b718e631ac2bd85a1082a0b7c631841b189e47243f487ed0fd620d4400882f0c2249fc2f58c530c0a317c11589588c0b31ac1ca8173036e1de463386a9292a31ea2f5c6750bd5106e63584150c8248ec2aa8349067e3494a95855b0b32314c63d843d1812106c870807318be09245cb441b896e133c63e871f183d0b7e35b8c6b082a0e5463985a10af619d43208603073e48ec2aa8349067e1d141a285010496106c16f86911732313c612877f0482010c6ac806d21a6460468f9495020a31f463d82b30c0a1ad45e4477f849619041a4833f048a25645cc821519311ade03388048bd710f4aa54551807a19042aa8349067e3d449108d451996092410c8ab68837083c109895918bd0f960018dac81ab1d2c3a294d0811715fc6be877f0fd615447de40078e9616cc3a386648007367c91d85550e96) (ReplayFast.packedGroup 6 0x1cec72f466b8632470a295c52b265d0fce144837928510fb6a7183ed07e640d2327cfab1f3606c471745698e8a053429790a088ff0a2418c82be87470d549e7434b85120c640c0c37105dd021e1b792fe804b0094009839d010e42840a68d9d0eb60d2c08f818119f50d2e0a6834b27990e4e0a688a70aaa23fa1a5c61109a21ada0c0c481131a155445c4087873a367c00187450e8e0d142b48025002615cc043847d090233f409182bd03020d2c3898dd307261ab44d186e913290e4e3a385730ad21c4c6e9839f1b5a009400d8993094604c468a434b800634dc2b4801b10690606043847d004a004c1ce8d9f090233f4091801b0302133c42141818942000c1a2808708fa0094009839d1b3e120467e8123057a20cc23f8585073e36b43a2856900360e8c1a583e10996193c4cb899f0d5619ac2618dd30b5e1a640c087f5106e54a20c0c39d1b3e000c69b803702e21d142b7856107261fac3d788271b1e0604303841303c218f46e246998b5e0b1417086f71aaa21443fc88368cd71d1c4d085350e8a267c0018d370ad215cc38a8845063235544a881a706aa5312327c4cb00060d1423e802500260e746cf848119fa048c15e847f0e8a1d1c2b485730d5a26644d1864f0dce1c5418c895506d2349a327c003068a0af469b839f0746130c6e99513236220fa1a5c745109a258c3568960810f0e746cf858500060d14043864f106624c415e866b06960f84426434b89420e746cf80031a6e0e7c6d6856907460d2c3f487f3106e3554422911b098519ae4c58747131e15a42b989870e263052327c087073a367c0018d370b0a0e7c6d68747068a15a4012801b0ae60e8c24f864f052e0af408d866b07c2131c1a587130fd21fbc6e987f3107a1a6402e86b91a2a544c09a82e1107f10246aa81ab190119ae3a2884d0d6d193e327866b098e2134495466b8e8e24ec49c85690ae61c4c60a89328c9f000c69b8171073a367c2c2839f1b5a1d1c2b785690726009400d85730536362c41f83e1098e0d2c38987e921fa374c33587f30b5e1a6402e85591a2a04d417082c51aaa017c0ca915f041e193c3378dca907f1d1442689630d5e2582043c39d000634dc00d8013074620fc24f84d510862134495829b1b161cf46de81c5010e3202426c39f1b5a0e7400d8013010a549a421c0031a6e0d1415e873d23fa36f40e28c80907f000c69b83450ad2006c4198931057a20d618d873d1b7a1fc40d68d549067000c69b802500260a5c14f812319f920be1d083a31b9a373c284482d903a421c6c147fd86f24fea3fbc453088a22523e2c43708723be23c8c14d0a4616823bfc275215d1ade4b18555116119de85b8d108ce70dcc8a746138a3e4dda2aac55521ce1846302839f07420e8c2a3854907c636ac6d685088c0b0e742a385491b3e367485045f987c639ca2f5c3f107d641722e6c5cd0f61169e0c98e468af709dc85745558af60d8428d85a70bd6181430885550d6e19ca2aac51b06c217ac30286110bf21552302c4cf09ae13544c88605131118462f585f90c2219dc4c446118bd617e4308836109a2184c43587971a0e2272309c51b0fce184a308c99709a2262a2fcc5eb0bf20d8428d8865132618162379337021a1e9c40584848bf3132c263899710ca26222f5c51b0bd6104c2218605103a184426784c70bf221944bd45eb8a361f1440e87910c22133c3bf45a78af617ac2d386730aaa146c3c8881d0f8b421c540839d0f36342c04e8603085a1f141ce879b1a1602748438a810c0610b444a47c588a225a23c8c5450c2214cc263897a8ce71344339896c8aab26244b785250aa9169e2f5857b0a3651bc2d3881d0d6e1dfc26786110c251dfe35b851b10ca265c2a285331305184630885448d6f135c339886512ed1aa61b483828cef004c0a980210ce602fc1ce889912da028c2f58ec28ce7147c2aa4639888e2602309c89d005224d2308c5330a6225f2302c3610f36421c9ea8d0a8bf325dc22189828be7221422888dc8bd7105c20a93a68b9b42f454045a78f36421c3d884810f6515ee1b08153002600842bd8957112602fc0518d070f5a21b4540839d082a3b0a2d0c7470a7e42822bdc57b0aaa147c4ae853312b515ee28d839d0aaa147c4ae94470a8915561d0839d26ee10ac301809d274d154e2dd868723750b6e16d92228aa317d42fc82448a9f156c2b2863888d3480c24e816288370d7c305850d0ea50f96203858d0ced05ae86a93610a4205aa1a5c037075d012e025800319164e1a002c0891901000e001800505bf101404440d586c2428c5404005800a000c16f834b01aa0f94a328d9b192e36ba1f2c0032a4636946d18c970b7235840d88d4481ab0d2c00182df000a03546d28c970396358206ac00301aa0fdc2e640d582ea000c2cd94e50b9203521a5c00305be00142cd817518ea31bc64b946529ca550463942df800a000ca9182df192e31d41a58d812a5e06d46d785b91a950d2e0018c97000a1734421928f080636bc26a859b249e33d40dc81391a96343c1c7921485bf320400182df2a4616e484c42df8006548c1a582df18c61a0c33d8c730b6631e216fc34b1ae61a0c33d841b00060b7ca91434b8006548c2aa834b0a9e0f942a98d651a7616cc6b5843722be1fdc400855108d1154e2aa80032a460d2c2a7855305bf))) (q (q (ReplayFast.packedGroup 6 0x1c3c88c470d8e1a18da4d6c37703aa09140a6834d051e0a4441380af016a009a22ec45d145a113c513445d88be11742248a3e93474ee4a758dd48c1b18344ee89e30c1227924d0c24512a208fa4cfc463133311445984997938e110c4e24995805228aa05fc015001602fa4c9c2892655264609f813d1e4d093e1278380931f162c86d498d92f61dc24c5d1db0649262629889768e131c343848576930f0da418a92f50f561aa24c2c35526220e124c1c34d0d3e1d6a413c1d5047e42bc27d82048fdf14fca8d46378a821db20acc7ef02b118d629f85210ee225ec3b941118a2a044441344298b6a1a8c2bb43e58a7e0382003c63507ca16cc2b88637000e05e40bd801f069a13d40a685071b8610a4643938f11a9226e5a7889a8c6b0f9431a463784620a0c1ba86668c6b17d42d9866504760dec00380d10b1218d431b872d0d761dc433184fd216118de3ad84ed09ea1dc4858895a8c6b18d431b8201228e42c44ad877109da507a4c0ccb90e66485a418c3e908ca21bc418497f9af24ebc216497da7b2473c86a861d0aed25ee2dd90d50bea04924bcc7031a650e2603683d882b717d42de857681eb03d41c4815a92ef142c2a2497386aa4b6c41283a292e311bc29884a692df1c647e0871292db011490183c30b2e1d7a2fbc5f701261042009c013211125a6009920892cf004c96f496580265272089c01302251af600986bc8197004c06546638026198a4b1c013253525860098fbe92bb004c98d470f80261c3a4adc0131a01255e0098d3892ab004c4d6495180264ef24a3c01319e124ee00993289273004c776493580264402499c0131ac524c6009937e9257004c9ba490f80264e0236ac0130da923fe00990e891db004c86348e78026458a46ec01322b11b0600986c08ebb004c3ae4125802604922bbc0130aed009e009802689371a2c24d48d3892e3f3245fc49722110ac62868535056122e60209264908f1d2c3a38846916b144c996429f807e0ef214ecf4d05e6067a14dc00305363484698829d19c50a6e67c829b053e33b2459c8c3049a2302454c1a7037a317a44bc0031a7634740d58c629113000c4448d2e89e713cc44b8ba70c8e2ea244bc6530c96311a279cc2f173a19246154005800a22a46de8897000634dc39e8089190206ac0de8d551ae60bdc8eb84f319b900164548dbd112e000c69b8da70b7235540d5800491631d243a385b50e2522a60018d37038a001244bcd8b000634dc04486118382320225dc749067e1d1c1a282f105de16d425d45f38ab61c4a279cd9f1b8a1414279842901d60fc420a8a2482af04340ab457380260ddc0ea828904724e5c0a891692826009ca52945c8ac30dd486144fb802616549de439f802626b402840c5801e461a012c26b070d006e13287848027004c1cf85f311da006c0a685230c2200944ad854702de4282012c5f311da006c0a68523018a134426b85610ae61b6c44b84fb004922863568513100d006e00d81668def0d3c37b48958a7e1db2354c3530d5122266b581bd18f121fe1bc8772908b1744837461386e2184a417c31922151e4629a8db48edf3c24a43902e8c730dcc13a85f08c270c648f246058c0a3e9c7da81c71c5518163028e61037a4022302d509037639422d0c50d29ed15a67ea81ab038a3ffa2abc1cd038638ca2aad1930aaa06ec0df81a71fe1155645081a928350e761ba876e8037006c31c439386ba4cda158c7810ea507961a48894803715242a3801a80430fa41fa8e688037006c3a2949f2141006e0098165003600842a380db07264284422855700260e7c0f28da8802717cc476801302ca15a42f988ed0026148c0a6855521420ac43a68561073e15cc1ce80251b3e36b41f185a1128d15a62b4855505621d342f988ed0026148c3c885610ae618444b280250b43134426b86da8ad30da415885550be623b400985230c82184430280250d4e15a443090831162132c469456986aa1d3c9e18603082a144c309895709a225b22aac5f30a8e23b21d0c51308de043c99642b191fe17cc4768013018b151c2b44025804a20ba009c5f311da004c28f85a10c2618ac1ce83a1056210aa009c0c5002615522b7c1bd034e06fc71e401390fe03140b385f311da16842b7856100260e7401085490a8e02fc459863d296a428445480a7111122a61ce8ca5082a327243fc0c502ce17cc47685a1002600842a48547017e21fc45488b384f622ca454c8bf0ade15841ce863d115252d430780a5194a4282459c01b00a242841a48003040903162f988ed0a8e15242d0801b002600843a2930721420314028868721a922c63b3853911cd1556459855512f1229e7c98fa103623892450cfdd035a401a44bc54721411fde04194068e4b3eb4391cfd703663e7a2d0c5a10c7317cc47645a1a20a18e428f8613299a168231cc72312e618e445047238fee25a422d88968e431c8c39290730e42412a392c71f0e4a4162391d05720f61c8c838489d871e4ffa44cd1b90721225600182069127000c1a48275040d221613a867290bf0a247904851a66e043495d484d86fa4a02422c8b50aaa2612421c31f072120fe18c941c906f4e941c8483580063aa2419c62726c1209ea1e87efa5f6121a3d7c1490f421f7c1c146f786160e0a35bc38f1c45149e29392e88d574be439546998e6e) (ReplayFast.packedGroup 6 0x2426484888f02ee004400c807d010624fc0d38e46927f05d47194909910e092c846824b120a483454e817902ea081405d860306ee23ec46a88c90746145c9cc87dc920b039444048af86f60d3206ac36901a9221e1258215115e221a392c1770e4a22f47f681ad204922f60d381bf1ffd229e45381a7037a38da134c649032640020fdc8d9019a230a072c74501ca527c85840e581ca24242b8856b02ee00640118175003e09a41c5838d06e60dc40fd8be3117a51dc33391d1025e24141098c1f1f1204ec7a3490586e6230a072c0e504d20dd4482490b82ee00640ba91eb27b52426008801f121202f45128269071a0852484c26901ca2f8c1c68905944a05a2460c38d02d922be1358261121509a60b680e5803214841348a25115e25249838b9502c603941bb94770e2a47dc4d1471586fa09f2072c26912924edc2909307172a058c457837d181a250c38a8975120a51dc13e801923ee039238ac56b0aea1c54480890911ee230446a86eb014a3b32484c94306fa24fc48480a5064e3b024a4c8af04d22894606894911e20ddc1bd894304e20e1c3ed908312022f2446c494984d22e4c9b088af181a28941bc89490a4215c42b58669128651dc1be8177183e0c8c15b8163218225344614c1f82ee3fdc82a8f150432230a5c9c8af181a09a4512836311ee0c54478890104e20e1c3ed908325ee23624a6c2590edd252e1009360929335d413448af84d205944664269a41a307c45789491726252c134894d1d69252605080a3121634244a4494da41a303460f894f115e252c4a68b930ad6158c2f482850ba234244a480a31d95307e5c9874502f205ec5f1838d293e0d324a5cb930e8a00440bc801902f6307c4a58be3286e51dc1c6808312320d3260fcb931856252e9068b93184a307c4a54c25a41a2e4c0bd817510324edc61282bb1856252e4a48447129530ae1c78be2984b0044011811e983f303429085630aea189c2168c8d0ebd039619380e4982b11ec95e4c1186ee0be2606d51d010927760bb817913b909a60bc817504962f8c102826897c705e40ba820504292f26a0288f0975338ec0d68e70924f48344934ba782ee0e346aa8d5321612e7e0bb817511392e760bd81750575250e18a8942973305dc0bd870705e12e5e0bd817505810446237811093c70e0c3ed90831a7a23224a1c3011285266e0668f1492eb14fc96b495f835a317a492c5130d5a5402456d0d129f50cc64568331261124461b288c8918f46cc0b348b384a23c2244fc52f02c50a6e1c192f90e5109a6134829b110e099c44f4269911e2534134890a867b0cf4492830b127908564598215063e05ec0ba82bd0e6e0854459831f12e922ce4888375120215d4488837506e215ac38a88c706e622cc4af86eb11ed257e0bb8feb0326230a463c21512220dc44638908922705dc0ba8fad2a2a403a463c37106e6244c126817b02ea257c463838b0579257e0ba8fac918f0dc42b58373122609340bb8175118e06b40d493db201e4094204918a918f05dc7f6421592220dcc46188c1118e0dc4464817702ea09340c9817f1f21084e320876f042a084c77e492d92be24b2497c8c70d5e23da488c91102ee05d44978d55034e34da497c177125e225a4bac17702ea15524afc6af12e924460bc817b12220d3245bc1b31c51193e32788b71fd206ac72a472582ee05d43924937914e39240d58fdc925f004400c80829223004400c801f029a02f4028490d926e266c357899c917b18cc54e48b7837a069c7214891802205e40ba801f04f631a454e4381a5c61eac1c0488d91aa45e4478429b84ca09c4488429982ee05e400c801f28e2036c1248377119102160428563002205e4011857502f6257c0b2811d09a61b8c446838f071a0a641a6829b118d223626980230022257c0b2811d02ee00640ba88b7125e223444888bd010601f47018dff0352380245ec01100320e2c04188bc916f134c011801112be059408e80850032278c1c58083116e042c45ec17702f205ec0ba8cc1069a225c4548ce2916f004400c80830ac615d43718023023a22dc43e88bd11221ad448649e38046004408e801901062e5c45b889113c52e5e00880190106042c4f1c17702ea0c344538f31034e3cba0c0c17702f606024afc8c712be233216ac6f505a9257e440830b003205dc008817500fa020c733873d1fa924a61b48900921b01f470548ad93c6360a448c10d021e22b2042c4d7002200640428b970ad613341ee84d30ac60f04011812302ee05d44488929173204344568d750e761cdc9ff489189ae004400c80850ad613341ee84d30ac60f040bb8175021e2e644488b9d1c0e38146ff8e01006e161c74f895f260e05fc4864b9d89ae1334269856300220f0400c856b07ba02140878b9900fa22425cccb9907d60fc479f4b999c0e0f8c7024b9789a6237a5cac011003e4c1c9db80c09727004400f80bd1a1250825bccd8b2161278e43687870ded0cf617e8301124d0a660088023029a28b408e89e3118e008c00c833d025e36240bb817516f20a6467f82c71a2d2de667282c719bd278e464833d867a05dc00c802302f6278a516c011004605ec0ba82bd05761b4408f4a25829a1d1485849e385de522c17849dd86ee092216ac28705a913c630a84f10ee613b486a44f186764354278860093af)) (q (ReplayFast.packedGroup 6 0x4a7c16048ed84da0e1a474d04b1cf606d47ff48e383aa0a3c103857b0fb3010c013461b8c360852273cd83116a21ac27387d912ed237e29088d98e761d6a46ac2fd06022ef2466c62b0efd230e0d881bd1f3923064ca8bc68137076c04d48a3808e514a44dc1d504910ce619c90b28033182400c4887910e042c0878a88910f29ec0868bc4800f001c4434891800e228a447c00713ad056e003815a8e13001c384488d800e25ea440c00712f918d600386349053001c4d64573800e15ca009c00700251fde00394d88ebb001c8fa474f800e2592089c00702251af600386bc8197001c0654725800e2892331c0070cc51c3e003870e8e2b001c4ad46dd800e255a36ac00712751b0600389388ccf001c49a4611800e24ca2bbc007126115d6003892a8ae3001c487456b800e1b522b4c00711fd158e00388ec867b001c4144299800e1b02134c0070eb904960038124842b001c2bb4027800e009a0fdcc57031505ee0de8e4682eb06c471940e5999206c40de8ee2800f001c0ba821503c205ec072890a82ef06bc0dd8e2082eb05d4072825f04c2223a0bac0070e4a244c39e8177000e05d49ed87250ad6158c20485ec83030dbc845417b800e2f8a0bccfd102f23ff40d58e7482f307140d68e3e825f3edc73181ab1fe90366760841920a10216a038ff71f7606ac733402383523ffa00fd04b1fee06b47dd40198a2e2612008c5691faa3e7c0dc8fd6800f2204042812f0032007c06d890111b203641aa824b025e24a41c287db2106001c01182790022006429d84510ece23a432089dd010601f418889e31cce238c2668326825f001c011817902ee197c1bd82490032007c06d40d9920a23ea011c023010b23340c0838f02ee004400c81750fed008e4268177002200640ba8023025e001c1bd8747119a32349064023920a226c011800701b207ec0bd826902ea34d42b8856b0ac615d46468963241a021436e892712a6253c3578fda84d3008c0038377119a05dc0ba8f9f0022006404183111c663eec0dc83270e7a3f5a0bdc89b0046001c0bb8011003205ec0ba826905323fdca03922923ee45d45ce833c853315ac2b18177002200640ba808314ee15a2134c0070ad6158c0bb8011003205d40d481ab035a09a41bb8611010615a42f48739197202145cb8e8521d6387c16782988c2315ac2b180192096399c2f491f7173a0212134c1ab000e03640fd80110032020c2b8856b0ac605dc0ba856918fe17a44b1808483f705dc0088019179235540d58c8681b30a14011c56b0ac6004400c838f02ca020c51685e9173d001e01185710ad6230c003866701b22e9c0fd8923032625120fdc26911e106061c78d8916f1008e4618282800f001c06c88c30e2a24141258181004603640bb8011003205d449e812f871e31f444840238496241438a88c301b2001c0c088cd0032008c1c78891174e04bc6c482c71a25060647d920d12220d541c287dd210e060428b851303f6184448d88de8c230d5444641fb810a24bc3a788d50c0602ec63d418186aa0e143ee9087241a2614a1386030d4e31ec0af80bb172e021448691791259001e0b688c302ee05d41c7838d112213f43b98c5919a6001c67040d9830203640b44181829a060464681fb071e2de43088bc883f703640b641819182036646191cb03022e640b288cd0aea158c2b8856b01b222040fd88f7062a3c525ccc5710ad615d42b180d9241a23341c68c8903f622020c0c8c3010a0c6c5ce8283010a0c6c00c838d03022e648b84c8d829a42c2461c8810aea158c2b8856b01b2004400c8083118601f40bb81751faa391c6fe868904323a0a645c07d1bf928b651680848e2b22042ba85630ae215ac06c8715071a07ec644ccdb19ba42c2643c08319011c5638a88cc990b1abca134b79871a2de2308c0110032020c30848c98c12145c1b4898484d305dc4648269118531f60418c5898f705e40ba820a8edb4c149a7876c98eb1a542fa869685d70bac173834c80bb105c1f18d8f23420172635c28f269531a62cd924e8dfb1bf414882f290ab143435788550fcd317e2c585890ebd316e007800b02690b5e17082d702092d8e1af826716c61d4a62bc0032801055e28a815698a70ce4a2d4c4185fa517a214c17b085130fe01d9228905f0dc441743f386360fca617c587264522ae19d88aa8bef10842fb4c2b8c3e4662612c0031a31307e0018c5a981b000c68e4bc9800634da5cac2ff25a92e4e01c93f8953b0ddca4c430786d60c1a512c5c324dd05860a68160933b053c943498d8686505a4aec33929ad25360ff94d28f2b0c243ca494980064ed24a1c35f219524861b78dda922b548c94b49098b12346a45dc003236d22ae1a4895c914715043848770910f15041ba888691170a443524887931a44b243ed0ab0c6602ec8d2929322451c061ba87008ce70754a3f40e5910e15c42b58177049619cc4848a9d0c0610fc448887d01ca18a4333888b28ee084e12582131e460844800487d849605e40ba820510fa02ec0b288d511021164474489182f205ec3a38375069921f643e89211122228c12e899c90fb092c0bc8175040a027454e8603274e22ac43e889104ba22ea484c673122a242249fc74506992456129826b11152426339891504aa223a339c88702ee05e400c81750496242433991650409) (q (ReplayFast.packedGroup 6 0x361a46acbb511aa2ef45ee4aa7954e2cfa5fdcb9b0ee52ed646a8bb4977f04b40958026976b0c541858bb4977b0c3c5d94bbb97762ef460286b517f52eee5fe8bbf0d5a2eea14ac2950ace1fc2614c6eb13a130764e48d831379304e52886b51409235618488d498230a2417c461f8c62187c10a48e791ce009a604c08900e92926286850b14912fae49a80de97c719bc347497b92f623a25ecc0ed23dd2f36201842c892310ac248842e890f1ab42434bc988c6114422c8c1c8bc7117c2288c128bbb17742f1821489cf043c2734bc588c6114461a4ba78ab61b8a5cfd37d1855239e4739252973b117c228845918112de65bc8214973300ec44f4b978246009c057889e96f311d43524b63801a048c44f487d926a21f25a6c451165528b60578a2c968b18bc3704aff851e24fa56ac1d504ee0812183c6eb060d0b460c982d08ac34c149a78560957f0b6c0cc88938daa224a553c6b50d5a2b6a0bdc17b1f3d23e616d8a250d820902475c83d11d6254c0b289cb168a4edc47c4a898e1e340a38ac0170016048a1cec7150cb60e72475c95302ca23ac4e549e382723cf2065c52f019523ae47589e31885255e360869292a720f44ab93b712a529ee0cc8c1094ef09f434a4957968e2bfc4ab883d139609c453b8d09169a2cb48818aa694ef2bfc4e58271107a255c0b683951a12037c055933e89e3197c27892d709da340c37f86f914ee15d48954a778e2a2162534c28f234528b605a8026819729a41bd814d0e8a4f040658d7526c21aec363854f0cc625848bf8ceb052a537c44f40cb9aea519c06586bb145929a68e7888127b228b633186ff10b1278e2298c288c3b18bc30e821493bb30045ff8bd893af311c6228bea935b157c9264985817e45924bec533165925ee0e6932691c7238c5a6483d907a2d2a47ec08927fd20f641e89ad1276272c47e898513c62a9c4bd8b4906aa09943c287dd210e4b6c5968b39089a1344587497b92f6272a41ec9cb11fa24ec4d6897d13ba275c90647778a76459a35cc6b9107a1dda512c749221d275e4f1893506aa275c1c287db21062d1c5a69405165927764e5898592ea2d1c2298b2c855b059c0a680bb234a0d34156820a92fb24ec47e89ad13ba272c1be897d02ce27744e58a2504d6053413b89e3163e145c4c28603169a2d2459681e520fa3214575823915a928964e5826b04ee27744f189cb06aa0e143ed9083163e11545a68b2d161e14ec3b38641245d25f64f189d712f9278e1b48b4c93bb25d44abc957139525f61aa83850fba421c4be8b4693af09c45a3495792ae2d1a4d6c93b11fa2afc4e5836712f62cb42268b0f1692134418a94a7167125ee26b897a8297052c89c4009829600222acc14b0ab11dde0a587768ef3052c3bc477b82961dea4cac7ab25c525f68bc8b1e92af116c58f493b91fa24ec534897d09ae255a4bec9cb12f72c3c2268b2c92db48dc098496584f218ac0ea89450d261a5c103865d0b1e17b2493c27b124d19fe33f8dba92b70224498495789a22d244328b388c33180c21f85890f92075489786390c3216e492282150e920b6a4a9cb1f1396111c596494f821604345e64945949a09e431581d5119a515c34b494384f6507249ec25103a6250a49dc8fd02ca2bfa49cc0f11d1924d613b8672926702ec618493180fa09bc72c48cf84ea233a1d8c3b109bd21561878854925f21a44b7492d84f6210a495c07d01e924a61448d42924f18ac883490b84aa3c22481c255251523f64798b4491f3116458f48f39396114459648eb88c62d1a472ca3d1cb1238e5a486eb15d5238630994ed105d236e36a88e285cf1bfc44a413585ce040409a48d786520bd23c0c7810fcd234696d90d112ed04d60378134919f0c7c9fb48cb86aa4b2c3d5943a918b09eca3648ad8bc21a5a452c6d108fd222e39f85df11160852441c6bd0e7e177ca288214902b0de438587748fc7195c278433186160cc2386c5b50dae17a2058c0b1016e009a36bc58b0b12536a305c60b16c514a613287e2843711c429484c70dae086c08d91b323a6127a14cd3611aea185414c865b0e191e5628688ad0fcd052e3ca814a8fab1a9c85547959106114446d47278f422402384c6e90e4d1276297896d113e012424e83c30b26536a0a5c14b11d512ae13a866a894b103410a414b8296234446d844d1105120e1eb92e50cb622521cdc0452a050e66291814d0a7a35d49b085910c2a1c2444a865b0aea15ac89e85f708221e4c44f4397821e1eba1cac37b0c69052e1ca88830996135c0a5839b072e0e6447c890311ca23f418a89050c6a232c1b1837b02521bb446284ab04b220543c387d506fe0cb43ca439989ae23e40a58369099623941cd83970a721ba425292f4872b135c268814b11c2120c47c414b9106052c46788a507320d8426888e1072a13ae97d9336872b146c1ca839b12150e6613488fc8297235c46788fd114a240c0a584d111c1052e28d814b0e820e6c1cc8d3f0f4613ac29d88da91af236c47993b7088e235a479c8db08a623ca452c1651149248e18a88ec9227054c0b34911862a1aa2487c06723d5243618a94a6803309c400c4483872a0e6c356851309063442485c10d090924161bc8634920301f4186814889131224272848a91ff2b0c0668b3091f7057ca42812291ef07dc45d48f18512) (ReplayFast.packedGroup 6 0x12a2255c4ab13792ffe5ff86e917b93226343936098fb1bb457a4c7b8252324c3748af498532b143298b32983b01f4182814697fb05fc5f5c2611f591d662c985970eb12f26380816c977b0ddc8ae4bb5a3ee4d525d3c9a5014e26e2539c9a9014a29ca4fbc65d13ed091e00182468dcb0c343724b9982fe2ab247cc1d515aa45a4618800311f12e2695f87e69593357c05381ec957f12e48fc40078a5e001a22cc38f1e29110e2218b1b08a22712221c4590886271a527c0a5296d292e2998535166d29266a18a70947f2b442738b2a93c7278c2084a11871e02124fbc5db0d2927a684192e3138d278e2ff834c932f2aec3238ac889e331ec4ea41fb8b2a07ea072c0e5197911765da845c85470d6415140cb89e2032a1cec5650739263e1b8915c91b70d4492b42d586da0b523c8c02311e50fee1fd92608e5b1cb44c7414b8b02052a0f2c1e523710b5609482d48e430d9c1b48ac88d530d9c561456b8ad61d6a339c1d703b210422b0c3010d51093e1a8824e8a4f28fc4f88649148911c6518860f13bd063e0c780470086227a0c8c0391731008e2a192810322008c22bc27506e60e440ea86728047008c4cb424783aa236a106c43f191245a20c8d28103220834293827b0046150c123866b0992158423887470a8244b40b481612365091e0c8820d0a4e008c390845717fa091a390c4c904191bee4fb86eb13d115864e9850d09c22752123c545103a421c12344578a1a274a123c9d1137a4d344e9420d841a4a040c8827b0046150c123866b0ac205a49c884568ac34a040c8827b125a008c9dd8a4906c61bec10689d525fe19045c442478a8605a401181912722292410694ef0a8a2074843824689c327449b989be88af2924a7785451036420c4dd89d529f24b8c6148a0c848f30744e9420d83224a042a0912d112218941ba8771226a09eca0e87010e8e150c10683248427150489a876c8323008c2708247004629240c8913517fa26ec2a2881b2106273c3c8844f14890646940802314222924109934f0ac206844f194ab0b720644390844f1481064610981a10b724a040c88543279a008c1c7838b064a05a422b89bb235a095c4a493e1204a281e0e28fac93172e9c39f42138046084c270cd0908ad084e10982478046131c22e421380461384940824707220dd407080df042626ea123c023149228442708543279a4a04503921f131619ac1239343042627a44fb937313f5262e5038a110046262ca4691a508ad281e2a193cd1422138494080231492115c5258a070cd6091c9a189e3089e27c40438a44940f18fc5de898b140e4694451864e9497008c27092811422115c1c58543279a37e40088a4b129246b40b44a4b8c7e2ef45039031039641c2270d281071e284427084c70bde022447444e19422008c940838f0a86138464881ff03fa293c2028a4a949f07f40ff88e90806292e21684569423008c267845c810f192404349e39422293c9b98a4a931704844d3863f177a281c7a442aba1fe355c103408b8dae179a011d2810a86008c04589e305562fac4c542aba502022c13a8c8d06e61f244f181d50046150c5e4816905560c9455f80232502022c3e489e304ea0dcc64681d51792150c0b482ab0c72197436a94590d2d12be0e581b11ffd0aae3e4837304ea075477784af05561b0453c8ad49887072c0de8fd697932894434832493c74a0404587c904ea07542a18bc90ce705a48d280bb18850b6e0ea81990ce60b6a4c5c7c906e609d489788850b7e19cc0ea93cd02d22a744c591a48c3b1d149b0852f0c39224632b88908117037c63e89e30a86022c49c4ca383424c142dc868e993f192c62549e3a50209ec4cf476f93c63dc2109c2130edd30ce1da840a975f30cc5d786531895327636a81e498c3019488a4bd797ae2b1244cc5571cf518764c1861c895f079444c420d830a08340b484af02c1091e070874706ea0e44123832503b23182448c375112132667728f05035a3bc264ac3711449291e5238bd981e603b46fe493997b224e4784424781c22e6c1234c91810a461400f48db832e236c1cf834c905309d444281971051323621f809f1913180c64f48db8522066446d4c878d622d02642d3710bd113b6276919a88eb11d42114beb97d605a2635ca2d02be04ae0958c6a98fb11642288b1a98f72cdc0668ac88413515c104497b9fda40940d68fac8ce71d2430f81e4804719cc752401f803e008c0db81c31f3d23a6474897b1cce06e47fb402380463f5a62bc27503aa4bcc3bf4c478ab63a8261ac14f21f119ce2678672916f01f445b4be38d2a31d43374b9d819a2caa339d281186a09ec3398391067651fc5ce4673a50230d413d870117c619cc5ce4be3a50209ec5ce862b234a51fc499924f03b249442ad8be2916f3e942b788b71c41310e1028c31249d30d62678bb4986308242ca820497af033459942a3850e042c1514bd397ae2f4c1d38bd098272bec0668ab4980b150496b4b898d2a1a4c2ec86d4940313bc8c740c7a312031a3d5c36506ce2e22369c7ab0da51c4638882f4889327fc2248a00948f3c240758e589407281c6098a4691cf239c0598026934f269c4d8810b140528d625993130415115e22b844f088628d222bca3f08ae28c25fec533138d22be3a381d5115d2ef65288a4709ce28125dac46308be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33d2043c54305d60a24221852b063e128410d88a51a8e238428786e729f6021ca7c8a491039086e2a182eb05120dc4221852b063e128437894fb010e206c40e8d432106086c20d8a7127be29aa20dc289063e4e841b8814d234a4e8c33388e0843753ec40e9087043612145ad841b15611216a7d881d210e206c84193df11de2aac24294f685d71d1c44182ea911f4a04676888f000d246e13d892d067651fc0b448f395e612a45b0488f894204cc011831f197626fc3a9c45115cd086e59e841b1549008e221854301ee223c01180f70a860c6414490b902d1008e22180f70a86223c01180f70a8605a4250813308864edc2a1811b04361434a7d8525103a0d7c84387510ea61a9c30183b1239a137a10dcaf316ba2abc47989d2804703dc10d850d29f62d34144881d0632350c40c90871236008c144850d22d61a9ca7b8524969b12840998b4d1237110c48d8ea499e304a418487fc969b1434a7d881d210e2d345ab841b15592d3628694fb103a421c5a68aab153626e4094830904ba1ff25a6c41b15de273c479c129061209443fe421b843603da447c91b02d1086e40c821a8ffb3d841c78f7081ef128407b4007800e23ca326c5d90d121a2c9008214896312c4329864b16b512c66788b3680471ff45354007a50233b40038023111d113e34986950bb215c2011c54302d22d3467c84430a56113c29a8545103a421ca7c86e70046053429684b103de0c7c29294f70d4e193267cc70119eb2754679c451166d2d36221852b133d223e221852b0e022d34227c4c90de1001e9408ced089e001a22ec57120fd113e6768443276e113c4cf86d9004614941af850d1496151440d908311a2223c263845d138e117c585445da5c627542268b18889f008c22193b70a860dd42a08771288a1b9c448845d0a4a113c36cc9d10a671144599452593721144551444f889e267a22ec5250db20edc86e811b02d1113e1af83172586223a003cea5000e008c2278532810f2d640438b60889f113c263845c99e3192459845339556118c4dc444f8436113c5988463138d113e1af8533089e2d5c4688b3c84372d642278b34800f086c678850b000d33c659e84631391001e0038b4d9496151440d9083169a2cc40438b36969b4b8c2278b5a8a1f14342878a6e933f2cd422889d2911f2d344e44843955e02844e947fd94ae106c53746f18a1a142c5a044fd933e0fce4e7844f138d0bae1f9821f0ffa223c27e82ea8d731bc435c41cf8ba2073a383d3b7088512c61b88289099e1c1c64f80050962184a326c73f0c9a133c2ec8f4f108602240d08a10997704a465d4883a26a220a14ec29d069533b64dd8ce988a22aea5e5c1f903ee10b24c8c46317951dbe4c8876e9787155451e8a948893112422f84511785338e032801e99c3387c733813b1c19337e04292b711d1127e301909a876313fc29283b1093d27765ff89dc99bb1bb450b46b386124b72326c73f1e9e5382242c36f0a1a4bfc32694f90dde1a9c3599317020e1212509c6e90dea284a64fc5051ead30de64f8c3683af075c9294bcb88a22f2a66dc6e91a4d1af6381917f0e7e195c32d86bc99b306e477144a5885a44341db84a499af335c66c81b7039a38fa66ccffd036a39d266bd0471cc206e47f94c9582fe2aa25cac07102612b96554817f15ad2b264ac93fe924716ec10a47cda9662b92183c34f0f9a0e0a0cdc19b04ae0c1a355c92306261aaa54ec1d30dd224824c2c35d15910cf698a842d067a1dc22a7c54f019d1e2618c8289299217a476a85b5105d1b5e36b8862857b2e543b241598a2a0a247e282bd020e1a9c0ac432d865a1e2247cc01700165302449c34d046e0be243bc30110ed063e2979335031d21de1b4935690eb4dc488948118a721ba4408909c860f1924183448788de121a33bc3690cee4bd23e9c53726b91f1e2ef86c08dff197c68186ff24e90c1e43b87c710ea1f4c183420d84f608340ea837311f232544c28a79153a19744494cd58bbe189434b4cd38e1e34ca65fd49124412f563618574873315d486a42e78cb60b9a14cc29907311f363e682a496d71c3c3ba4aff85120b02572d28f041518be317858b0ebd2a261948bbd064d25c60ea837715fd1aae2e886aa8e9f4d8431093910a5e1f8c0a6874706f225c4544874e92e31f8c2b587f98ab61fe2447c3190e0651b48bf92430bfa32fa3fcc65b111d12a629a836d0dea12a42728d268de704a457244a99a7a04a42544559a7c63072242c46f29f620744048485103e1e8440d880f210653e497186e70de647942ac81270ff225c464d81428d974eec3654a0b941602845b54bd184f219aa494c31b12512d8e1b0860f03a62b223fdc11302c50f1e5ea83c717a11d3e447865b133a1d3c2ba8a250ff62d8c0ef4ae182522b82441c70322fe449418d86570cb6220c26c424d849a50b2668c40b0b8a0bd4667c2f1051e04c2665d15b05851b2e3658d2306360a247564cc98d6a5202663c12915e52a263f18a890c424352661c65f22fe4ea265fcb9b0cd216fc4174a8d86323f1253ec129137d253e9b0852f0eb616441ce857686d7253c53e810f15190b461b582d0997b0c249854cbb860a3dc265ac5bb125d32be0ed8bbc85430cd41504caba2da51ac0914ca5986a048a648cc8d15e90b4618282d0991b04a460e44a98dea) (ReplayFast.packedGroup 6 0x24d429680f713922a940b18bfc8e031bc41b7868f2502001c27e8279088624d429680f728da1bfe55689d102c62e645f543b1a39a4d9c84b83b08df301f41308e588de34a0400384fd04f21c1c22189350a5a03dc557816310591b8e0b180890d6f01f40bf8e328ad3236417a4235846a28921b7c4430a5a03dc00386b709ce0dbc49a928104f215a4371893b0de2058c26481931706206c5f546f183261434525878116bd1b8e286879529f6207c3d086e303263242371c00704f2064ca368b5e8d6f0dbc0c9870716c10dbe1b785688cbf05fc7124569832627522a0c0bb10fa18cc3bf44518be2114453c81970332003456a8c31106914960ea8377144a1b04228c27703aa0ddc51285f10332091c36a820686df064c5e2400799da3a942a0856908a2001c32f836f11d61494568868f09922cca347c50d0a6a1e02292c007147d0dbe2a084fd0ad20dbc221800708a2128434792810a4a2b446b486b68d1f197c2a0800708a22b443788b2a8cbf13f422193b7133d0dbe1b784510f22197c2868cdb0f22150c2548ae702da2314599465f88a21c1c59a45698a82064c6794541832627541b7854113a6143439392fe8a83110c41984fc8a671b8c4e4421f934a087c52c44f792e2274a25fc26504e22aaa231cc1313810fce57089528327064c940439d82521ff2168c9470e45087e0668a648327064c10f846303260fca10fc999139d064e1ba85431d4a14cc1ce87010326330c46280df02664fd42218927097e13620c9c53306ea0e740c98d030cbe09e499894370dfe1be439981dd042a1a3c311844283273a94299870111d60dd44a780f70a86110c2968163043e4fd42a0819319d20b4435b8a9a832726ec2b48193137d087e27b821e8a671c1c2998ea5128609ec22191a50c5624cc928869690ab03dc4de453381ee14cca1b83250a66301422182791a06150c385821b09bd14ce07b85330a8326f42288ad08a673a941ba88b30a821dc4373890312f62154299497b9d4a22cc1ba85410ee21b9c4818b5d12f625c64b88ac692f744d407b80df061e0c9478a490393a621544e848b381be23ac48188b308a22e843ca8ba2916714cc187879512e23c54228838f11662e024b8c0cd1669240e4e9879513a11ade130817f00fa25c448186b692e305fc186896780fa3894481d21f00ad058e75992b902c51d4e66e8a528e4f194c4e347038e4e1e9a371cb9d15791af603181308ad305fc4dc4559819a240a168c2870252156416844f7a2fe0c74a3686890d7912fe0eb8927234a15a41eb8c08843f0dd41ce870122fe087c18e870328da195c343868909ee222c371931509b212fc9c19247236a1fda22bc4570ea517c613b85f092af0f5c9728567131523ee0bf8a568dfb23ec60386ed17bd1b8e8f286fd0dc615c42cb84ec8eb3196c34a44b189621d64561448b8a26122a326c5df0c9924be3b089dc8f9b4a443e6492d86ee4d6a243c513090d23ee2508bfe853320cc14c48f58a2a4c0a456c623115923ce0018fc891a3144c66446198d0a18623fcc5650ff122660a78970873b156c1ce41d78166075a42cc8fb024118760a6861c90731d244c1482d93a61c945f5481b82fe2f3a3acc4b1132d0eee9db875907751d4e5398a7e8327064c7cf42a18542079a392c17f15b91bc641689888db32b7496d8ada89171ad46c1914d09151b3e1b48b368d73170490946558a4e194c32389f48ca31ba463e46078a0e327a2b5c52f26c218542b545e3949e503455045a9891a108a2abc5571132399a2abc55728723eea2abc1c10aae3f5a2c0d0db25dd14c603492048a57054465744e1892a14aa22fc72503b624ba22bc0a3141503de2a1816d01ee001c221854308ad083e91f889e81ef03dc221414b86ee065c60840f7a50213f400382790cd613f40038a4d0db23a9407b811b236607bc22f850d09fa001c13c8373149a052c32f8c05283a14c442c8a7905f6151437392170682207c0c5878326de0b020a5c14b01ee3a9457a8ab113aa083c47581330ca9083e4ea84c70bc5052e07b847d08be143427e8297000e293429a8545103a421c0a58aad11ea2bc41af94f706da0ac459992ff1a4e160430386510d71052e22f850d0a6a151440d908309fa001c52684e125921d4a07bcea508be13f40038a4d029603dc5af8ab106be2d0c52588d081ef301407b88ea8297117c28684fd000e29342098671041e14d427085451036207484190870d9e2cfc55688f515e20d7ca7b836d05624bfc69386070b52052a367d2c915d21b3c54d445f89fa4edc0038279149a2d7455789d308be301441f8b4b02662bcc32ac26119e1117e27e93b713a6001c5268b5d04f219ac5b088f315e64dcc37884c708be2c5a0a5c14b1072114432a48f391e62d2a0f6c35d03da53ca298c53112f9246e0628f2091df41fc33248bd84c22aaa447d0051c9a073480c4883862e0c14578476f979a17ba391c97b0ede1c8a210c4210d191dbe45e897a8a5735e424b82c285d74a3c17544ef89de4c3a287c50f18864fa2287d025140e3962257c03d295d12166fc84af2582409220dc76f19c10bae02482c0859b47b4784421b93ee15c44568956810f259c1664023905601d2003c443250233b400380230a560c7c2508543111e0a241758087123605a46a381ef0de23c8447086e729f2)) (q (ReplayFast.packedGroup 6 0x2b8c26688eb02520c041be8133162e032c46f8d0904b60a047ad42e785ce2c5c4198b1285cf0d543a084cd11d6134c4bc8ae306020d9429f813324da2c4c4e18b0d25ae0b9c2898ab707ae2c2c06f8259019a0dfc76d8cb30fb610d43e9401992f22b8c1b28b1716262c2400c89c28da71b4c97148d98a72253a3b1d47316151d0e4e1845316150ef6341906c866f13141de42ff85fe2f8460b42ff8dd21bb45f242d3a01e1a0c825429d84ea5164068858914a50a1e14483710539085e375836d0e860bfc14390830fa2085c19b876305a620b446c81d126a52a3e036927a8d632b643588c490d6a30ea3c8c82d019a1e42543c2cf1db11e0604c834c841f1b244198715041d12a62548780854743341514a7f814a206a254c4a90f4a4edc40d84470f2112a625489ce94e709dc8724a539daa18e24dbcc4b188a2fba4d9d075123719d448d49a982522b9a2f9c55f0be51ac635786b1187925862d089608bf30c343fe4357984a30340d88c1e8543407c33a902082f72b640bf8aaa82eb05ec9ed81a702e905761ab82a102b90f360f085f9079a02845434417882e472492c846c92af2b6408589568bf3293c1e6432d936a26dc4d889a9065a26ca2f5c5eb0bf239ba526c63f0242269c525ca031e91292631f8121134e280c79d475b8eb6435441c8b4481230244013417b82f63fb230dc62d0c351d560878754947f3e0c73d81391e8928ae18883171805287e50f904d0cfa412250fc6750cf2411a509c5ab009d277631889dc9417282c6fa8ef703563baa505ca0b1bde06b46f64a0b838a3362503ca071ff206ac7e34a07838a06e47ca45fb8bf610ba4fac4391bf927761d9917c809f013c21c8f2d116b0fac45a49cda3e2267e92084d7258d26661ff925491af304446b499785820a241934991864e3f04194498b880617ba4bdc37916d518be290862e804325ec1f7802093130c4418b830517b9260e81c84171d791bfe37f90fe92fb1bcc58f45978b2e4a12323cba10c8e2ec24bdc97b07e20f8c738497b9cd60fac82d49778a7e0cec0ea81d917f64a9a4abcad9021e2a3a4a7c315128f1ba44a0c369232d24ee1b882890e8a148486a866b293e44fc13f492f98a2263a493d02b0cfa409248fc6490c962fa237ec92f0dfa300248dc6812059240e89891ff0fdd0cb6184832c90a754749b481228e07042c38187b08d670c543f2432d8dd60db435686b325860cb442948ef86e20c7414488e11236479246cc82d04f2217625487a489eb030c0538ec6898f00a43d242a18f521e9c3df87cf0541115e2ad891e873f14a42634343a1de23ba0a7c12915dd047608e83730722047421f8603068e053c8b4820718360e7c034806b12060acc1a18ce519ce06c462a434398fe04e4689414f82a2036c08e800b00d6018463f8b7f1981047613a8279241608ac13a8279023a0dcc0a7834310ba002c9ce8bb51fa631420a7c14f0a0e053427a8343221610fc301885d00162ed462c8d79293e10c4306807d18ca3134182845690bb213c46c414f829a0d0c8bb411d84f209d4115834302a20dcc08e920b214e0bba08ec27904ea482c0a7814d2192524442e8061023a106a481ccc11206002c1cf405180a20e7c490c347087e180c60549039982514c9e848d998b23d3c62848c5868a000c15d47699dce0e3c772475585fa0a1c35a8754866b1bd43298921066a1da2460c27b276522d621c8466916716342c986968c1318242e648818d0219ec341906a880f3e5c0d88e28807f101c01f83c090ab0fc442a46378c6e0f5a003c007192921f600388c09063001c4184855800e2dea426c007128120d60038bda8f97001c3e5482d800e2b02233c00708cd11b6003846c88d7001c235481f800e2cea40ec0071621206e0038b209027001c57647fd800e2b5a3f0c00716a11e9600389cc8f2b001c5544465800e11923c8c007165d1e060038b528ea7001c5aa474b800e28aa393c007178d1c1e0038b7c8e0301c4031840a8dff134494746f9a73e45c2378c6c111560912371c519014603d236cc6ed213a204c65e468f8b1248c22d0c7490e9608522a2cfe51ca206d4804435386a61e949f6454384ae094c50f45358a4222021bdc37b254d14be2c785e88a5314a456986ad15b914a63578c868a1b39240778eae8a1703ac77f44fd800e2b92127c7e1049d139e07680f31be5137e3428208898f2a9c5ae44a9800e2d3a224c51329fd110e1eb85b712ad0dbe297814d1aea4d849b885f706dd0ec6688914d090d00a60038028842f0bfc10b436fa27a15d2158ca130ea5064e23788b481ef074c49040079d4a150c0b680f706de139c00388eb098e1122003c0070326110c27e893501ee0dbc54c870715ba2b7c29a850d0a8a207484385a10d4e0d7c158860304f2139c2a184a109522b2ca3683b109bd139e27380070326110c27e893506de03dc3478adf15a62a6429a83690a160d44294468f89ce001c0c9844309fa24d41b780f7159a2b7c5698a990e0e09e429a897715ba20741af908705621b64301910701121be227ec4e701ee0dbc4c844e790aa0dbe42684e70dc623ac2648007088613f494086f106de1a3c13c89350a5a03dc37f46e389ce1c041b786f10d1e001c27e8443126a14b407b8c41137e2bc454d84d50dc5139e37884e72502001c27e82790886) (ReplayFast.packedGroup 6 0x4cbc40c8b15161a04340ac4141962e050458a881d0f5a21b40a18b0b0036298454086030fde1b9c3d3878304be25d455b83170e52172434b838f01be270c04480cd1e3d050e40e8143098a032c58b8acf0f5a21b400d8a610f661a9c0a08b150f4e1e8417f847f020e0566a1789c28287050458a801b14c22c5c4328b0c8283032c567881d02821e9c40587a10036298458b83610442134c180831f05fa2c34237801b14c204344e1808900fa0a940a1828908fe056409388f9277e000c1a590f7050d0c06586846f063e006c53082fd1386022403e82a506e20a2423f8159277e23ca17ec66b15c632344e142d58142270a152c4a124d60c02110c01b14c21a9c3688302828320f4266881c81970e0c152822101961eb443687a30fa2420c00d8a61162e2c4c587814116320b549ef881715c62adc54f831d0f910506152881d0f4e0884587801b14c2042c3d0897915c649ac4e182fd00fa05021c1c2a504421e9c405881d0036298498686c90d4e2c3c181c8f516190a96110881d0f4e2c541528b1704d22c643c1930d0d4e1c2458742a58f5a21b400d90a514c1088614b8221103a0eec3d387a11202270a110c4c51039032e110881d0cce006c53094430195088611080cb0e9a20f406587a7101623445864221903a133400d8a6101961eb443690a51629032e40e801b14c20d643d387cf162e4c3498381010d4e2c54187810b054a05fc54f401980322bda00dc01915ee059440e40198e860c0c55b920d27ca006c589830301be006458a80cb06aa0d9c1be814d062a529c1c187db0f86270c5868b0b04b2131406684831e2e3c5421b822103a22642065cb13241a189c4198b168033483400d93e50196006c5898101162e00649f243339ab60ccc4c2430380364f944ba825f8e862c4a00dcb1900360c0c4ed8369070a289c29d876510f61e1c12f878480370e141818369153e2c2c755801a870b0c0c1b493e506fa270c54f8b0b003614ec3ed9083070a2b8c9658d3d162a13344a9438593860e1458586d3156e0da429d8303153e006c3ed90830ece0e8c21a8cbf10422c24132807d062210dc224831b1cb239cca50822b230616dc008444986220c0c54f838506fa2c5437484cf159e0ca4a50865e886b022464543a386d22c2c29d89c306062a7c00d87db210610f43b343858c2a2c5a181c615162e10d456783030fb6420c1c28ae31a7a4f941be8953099e1aea1c2c08913860c4403e831b162a15d4267431b8636399a181c37d060629840a68355000a0da41c283a30aee27b2181c44915c615849f2837d08922b8c3ed90831a7a254c18186bb899a2c52181c35506d24f941be83031196529c5f6853912a61314607444993860da49f2837d0d760a243638b1512221f6c3ee90830f36421c97a8d0b0f622a043d98953013a041c30186a7098a0b04a6784488d8f1aec1aa800506d20df418d89290fba0e14125857313d91aee21a8ace8d3318ac34b44358c2a2c5c4e18435156e1b4c5854435a41e29841988b0d086a2c4c1b486f70fba421c9f289351612145c3f3866789a62c5230ac6150c4f2c2c4e18447161118569db8435162515de11c8ae2886b1854313843513b615dc313826d06aa420451346278c4e2c5c1aa87628c4f1854684867106fa0a144ad46159612116c4e145779a1228ba2bac35511b1133e14b887d06d20c54a53837d12a6131458642ff8e3a0bfc099871724da3e3a234c78b047111269d68b08886b236c51343bb82ca221a1b2c10d263e4cda180cae302660c14709425b8bc62e9c4e241018e9a19c425488df0201063e1ec8015002e3052080c74d0ce212a426984d7077604043a686710952135c983951d06ca1d1412d93b702ce05346ba818f0e6e1a5413e843519d60c0221ac27d031e05343a2889f29be4a64180d0f711f9096e3a68671020212a426984d7099a4c1ca8e90d7261a4edc99d873702ca022412d80211ae223f212dc121018604cc936888704b63a3a107c30d060a2eca080c3cd0c4e18a408083650c42185433384350d9615dc2ec8301113e537c1078d7502ca133439d813108910c0636583cd0c5204043108615086a15dc2ec820f02ca199c1b28301099a45c4224c69505ea0fb60cc827c86030f3408086211aea1aec4114101886a134c3658121079a188430a84350892189c31484d30cce1b2c18093b10186135c26694b301120fb4a36838d0202008412d88871d2504064ac82f505e201c4080813086030c0413c816688930f3430a86290c4e32c418043ed92a652cc39f86a702424cec04483ed134e38340408a6113fe044451443ed81121124061807d11fa1a646ee8d7107da096a224c311061a2edc22a8bb8886b05a41e6816d063a188430a866728da1a2c39f86bb0aea1d5c365862926760e34364862706ca11a41078799086a133c22485c500421d2c38386b70e4d112655f85c6886b334426c43cda1aa14849a443658e9a19c425483650d0a1cdc9424365a61a0d9434390d686cb1aec363873b260e547463a88dd17850c06a36816684b70f3453a40198e9a006429f92d7099a25e4936825a85cf3b647b287cb1ecd096e1aa8ae306020d944e18ab704b20dfc3ef87a11839032e4bc8ae306020d9426684d311d604a417380cb07461f7c3d08145020e46945868449153d032e173867112f2))) (q (q (ReplayFast.packedGroup 6 0x51c5a1836928661f6c841824f167e4bd459c84cb0b4d093e0a38b4300322bf40528b4106aa2724135881f049e133459c887715d20da4188807d09ae1ebc04481070636469456994a10d6e2a920a3c01915fa272440f824f062201f40528b4106aa096c1358975157a0d9c1bf87df0f4205240a38107024e0c4c59f897905962ba46468b38862725d48d2827d0a7e053428f871d2936039c19383290112461414483791a661fe44568c750c0e153a127c01902cd029612d80a5276e2c72052c01915fa096c0808b3f0626207c9838aa50a42272413580a514ce51a419940a5903e096c9838aa51392029400c8afd02022cfc189826b26c2180c1278abd12ea2d0c6948b390996115212dcb3d0d22272200cc81f02ca0e745a086bb167e272403e8019154a0984a4f825b167a0c5c53380a10a66482c99945339262210475a425b903e4c3486b85910c06148455289c9276e059458e825b14ce261428c835d01ea07440e980c9157a0dcc13c883913410e764e48019154a01f435d881f073a2cf42ac8b390d5a2d0c0b2897514ce14cca2546ad903e1d3459f89c902ca299c9c69161073e1e8c841940b1a7a2af45e88ae88ab3207c4e48019154a098435d8b3f062e01f426580891cce0e3c72c439d80322a944e486ad103d00662ac8b3d139200645a08d0908b62c7200cc6bb167e207c0b28a6728c22b4c35d8b3f0ab22cf42e889c904de0c5c40f86c515d200642658b3902660e72362c3190f12412a2acc9c900fa207c983827b1682059453383610d8a44c43f7894312ea195c8df8b2b01be14cc55e855904aa2ba46f886e319a602244568b1c8d8b207c0b28a67260e2d0413d89c900fa1aec59f8b4328c22b4c3358ae90dd61b1412a8abd21762cac43992d88d8b3964819808909961c5a35dc81f1392135c2d3c44d165500664e4807d058a006404489311cf609d496285a715791ab60b2915314cd1a462298b2a8d1f16f4a7446678d162124216465f92b24b148f980208cab1254010464b86c20d7c52b46498d36248a323c019139d17562e785d48baf32d43b945d580322d5a2a1c3a70a8627aa2e9c539128d0f861f085d688cf0f84233446d87c211b2235c3e108d50ebe1f083ae875b0f841d643cb87c20f2a1e4c3e1079100662e9801880f701ec00c445588aa0062226c44d0031112e22580188883110400c446188c200621f8c3f100310fbe1f7801887d70fac00c43e987d200621f3c3e700310f8e1f1801887eb0fd400c45cf8baa00621d1c5cf0031091e13b824686070c0c1d1400187d200020e7c351039d0a1e18c82868c531a244cf46278d122732027c3eb009d18561f58a12882f0fbc20b45eb81d622d22f3c02f10a9150e12a85428b2f1a14347452f8b7214ba01fc58d007d15de98684c685ff0bfc3af4575aa3a131a2b5c3771125091e1bb82468ac328440ba454f8b421d72293c5a112c513a64a9826910790b2e2668bc88593402433e9006858f0b2c1648edf058e3c4a164c2c9150d0b2e1658efa89c7435441e42178b1e4baa065c0cb09c613a43a8821710c1102e20589ce8a1b278c284407f80fe0062285c6f501ed139e45084870d5a144c195880b10ce1d42267c691139e0a8644082a10cf219f481344999e0a03ac727447589ce142c724446581da37aa21ac50d01e6530a1b7c021254a1a520fac52118be151c6ba8737086a07d41fe85b70bce15ac1b783fd0b6e540c38a90f283eb10d46ba873726c205942908c5f0e8a1194204847503e90ae663d8e1283eb17a42a78ed526e20ae40fa43a784d60e9a0fac175010a0a0c0fa8a8888eb4d84314868b0bb615ac95b86e50652399c80781bd1f75119621a849d0893006404485ea886b35d49b085470e8a126424985f72a05097600c86e50652022412e440b8caa149c32589fa87772f5c4e843a784de09545c843a3a09219ec80343938c8e192461b4385862a051a1c1c5c50b7200821b6c25d00310c0e341830286b3394c0d58fe6860719e480543019f96165c1df42ff8a42131a000c46510621ffc0008c8e85fb22cc1e142d58562272a15ec623057a15c215fc9f721c10af62d09482854b11d42b8425f9b42042c95d425da6d6396c1f59034846b03b40788e888103020400c422191660f0210ec07124f5073e13287e48337260c20a8eb68043102c010801882b31a7c11a4155874e00620a1c5390dd24b4a0a0c48d1401032e1b682bc80371ab498c401980322074065801b14c2050458b9441159e1ec40838d3f161a134c58a814316321fbc89885bb06ea1d1c685809d06c2270c68380a116122a7c0aa828906321c2c10e896901120c5c03e8c6482ab1fbc0aa84d3098a46720aac7ef226216ec1ba87470d8a0a3416082bf24c60e3c34c91692a31050e3b080cb003629840a08b171a7e2c34a208acf1a1620740a18b131386028454f827b098a19ac17f414382822c5c065801b14c251045678d0b013a050c55b83731386454c54f82750f9207543bf9169129208120a1c9c304ba050c0cd8ae28287050458b801b14c2032ca208acf0f62041c1448319151a350c0be87b9062e01f40e741418196006c5308141159e2064586810d07262a7c6848b091756270a0a0c0cb003629841ac8da1021614640aa8b091a120b5454f40cb81962b3c40e81410a421e9c3d0801b14c2) (ReplayFast.packedGroup 6 0xe3c89886870fde0dd40ae827b026e06de32b87470a3e2f040f6882b069a00846bc93ff05d24c120aec0a7003603243d2827b04f229140b291310fde189c343865702ba29042e781b7226a1c3c0e9824d09b9074e4d789df146211c427a41b78192006c13c87a5014e2914898862702ba29042e78641141a0e3c98e415d8f4a1fbc1ba897927ea283404480810e6a4ff2053c0a7003603244e3813788822712053c761003603243d2827b04f205941c780891376271c04081e70ca63a0a00dc0c90f4a09ec13c824b0036059405390d70c0626e44dd81d3138a26144d240a784f203243d280df071e059400d84d104f6092c26587a51396135c053813713c228cc4d88b6313e5029e0618a51146e27944da84f7014e509209bc9a5021a34fc3d3880b090e274200dc0c90f4a13449db84cb09ae05944e589d113a6269400d89c881ef0314a73896c8193001c0b280c8819b04a406689a8819303dc09b800704f24edc13d838f071a057434581b7019221045458ac90041032610f897101924364303828b01124d7c0108557062e20aca5082af0e7e0eea145c4d109ae006443283ba836f1a2c6bc82df0aad057613c827b026e001c0db876101ee0e3c0f3838d0192057428f868d061a1634145842f09de103493886070852100c044935f060a0c5c1dd85d90c9a1cdc445828d15950a2e003827904f604dc0db876103ce1a3414582ca861b09ec09b800704f206dc3b081e70d1a0a2c21682cb9082539c88a8560851735e433341e78c4e1a1c0f38d79059610b20f3c51f03ce10bc216840d0cde16fc9ff840511f9079e42094e722f64ffa0dbc0f7026e001c28f93b704f609e44b884f100fa1d1c0b2837522621fbc10f864b0c4e1a1c32d8657178207b41a686a3042a093400c8851060a0c5c1dd897915ce03360668ab281ef001c0b2815d026e001c28f93b704f609e412580df01ee1d1c1ba91310fde0e3c31386870cb6195c5e081b703da0d343518215049a00640f38a6f108614541ae892a849b131426883b70112120c01041e783ce296c52c8fc127ea2974182939a83db49c406b842e83cf503c8b0810d00fe1e9c26b84cb101607b4243883c836f2abc54c8a5700fa505404e833d085e10b43038d7909c20a2c66540f7826e001c9db827b04f203dc41e84cd098a006426581b7155e2ab44328a56836f09342268b3481ef04dc13c80df02ba4edc13d824b094206dc0f38add16c22cd45638aaf01ee1b9c37a88ef15e5079e0ae8313061a079c52d430d862609e413d8137276e037c0db84a104960c7c18694e7063a0a1c18d431d826603148b8885e861b09e413d8137276e037c0db83130942092c186831b83ce29645328a710a162972189c27b0c9609e409b93b701be06dc250815d04962a6454b8aa314ae2ac403e851b01ea02741868a9b060a0cd2186c137000e147c13d827906e20a2447786070dba10ba0dbc24b036e07b418b8458849b079c52c8a651b6229c20f6caad14da079e03e944a82c735e49398a8b21b105760b1835b02ba04dc13d8007052e52849db827902ca0e3c0f381ed0d5e0c3c1268fb9098a18fa0f6cac5155a07b4536424d84f209ec09b800702c605941c781e7052e5284187896683cf1c0c47d41b7958e2abc5ae8b61153a2cd20b1c13704f60a5ca5093b704f2092c557830d0e4a037c27b876882bb001c0b2827b026e4edc0ae8163052e528414b8a6f155e210c579810b02fe0c3418e8f2924723a720b1c137000e13340ae93b704f60a5ca5082c5026620f409481e7155d05760b181b7026e001c266815d02664edc41e824d025204dc13d82972942079a126c35b02fe05940f68a5c83cf05fc186838f1e9506de09b8007099a05740998163276e20f413d8297294209e4559817f00fa04a40f38e0e82bb058c0038279049605940db8a5902fe0c34085851b014205720dbc00702ca0c740b18137099a09ec14b94a1049606dc47d807d061a38940f3c37f00ad06de0e9835b0a360284a7987a90f7e05fc0f34163800e09ec0b2870314ad001e0db827b000e09ec0db8169026e14b41c7829702c609e403e830d1c4a487c3c88ee683db0284126938b22c106de26387fc826f09ec18d8137149e030c03e81ed1af20c4c13c838f1bba377c20a8de30d16378401081b712b23762189c27b03da35e4189831b026e293c0618a3d196e4ac401e8089100a48b4380838f0696135c441819a83db01f40f6827b063604dc52780c31bae0ccc1bfc279243d0cce0f6827b063604dc52780c3062601f46eb80890996015a189c13702d107b618d844703da09e455d41ed8636115413c831b026e09ec0618a4f066601f41c781ed1bba070c18b8de10d161a242f290d71bca44c4614831283db293c90f81ed1d12070c0d48e8b18c23a1a0f6ca4f019a299412585191546074c0f686030c1e435c59a433384f600a427e413784f6059426384fd02ca09ec263838f0f2a29fc2fc807d29123a7409b8e2486370c6c0b2881a863709ec2f18b1b04f2037c03e827b01860c6c066824b071e3a2418b8a63164a50540808b26863709e455c431394e22d8468587a90f7e24f455842cbaa1a010c939840f0179096e409882d01024ff2127c0890041051e1ee8020814b1964293401980322c744e484471655006600c8afd1392207c0528b4104d6)) (q (ReplayFast.packedGroup 6 0x1974512884f22ca1b54360806d28b2081c2cd8020819721740b6802903b20c944a180ca83b305a4182885d03b218ac30184c910ba19c4254802910261ff440d801906b6145c3aa425b8d2a08260ad802083b30c140b6885d0052001c883825b062617642ef87330e7208241a081d916f10c4e0b6885d000e1a5a12dc16d0112217400394371946096a182c16d00fa2174003884d02660c1488380891c3d0c16099884d11d6217433884a90c060c4c26a8304862701f4014808909b23544707885d02da001c03e8e11005217e40df83c71c310c1601487fd08020062065c81300521ff43f0875310ba19c425480cb02d903fe0948c9315ea2bcc2738ae881fb01b487a40d78082048c655916d01fe03f4177953905da142487b91a30bfe035a17fc4651c2109ee89793e71109025e13d83ca811f025c04790d8858b006c0b342a3862626e413189ce82230e4c5d7410b8c360bfa063c10b0f4a0d840638111054626fc37583092586131400c42a3937e272c3b0871705aa04a40998f8e8223031c4e8410b8222273c00d866b018e27444de90a510d61e5c151810b13750a8e00d866b137a274485289e910c1042e0a989c50216183c10689b88217054c2e694b9021612aa088c9c5088a271a063c1110546273c4e280c70d920b14083810b114a26f2063c0c7137d04461828153134e1e9415189cf138a0b1498686a7063e272c00c811113790c7e26687a4860b0a8c4e789c50aea006408682c48547031c00d82a30cd626fa151c2a30202031c0a989c5134e14441828a0f13fa28540aa86b5091220343d69440860b006ca3642a389a61e92063c7a509a600640a982a3021a031a162c60913a5031e16287a5060a031c09484cd1395031e18f847d138a14448948155018d144626b87a4818f3ce40638f62854714443d289c50a324c3435382a3137914464de89c50a320a8c35a89d28733154c14187ef01c10d3e52086e91489083610687c886171a445eb43078a420e620f6c7e3024905c68e0863a805b0d3c087830b06d214e437b9167060e25040f687dd0c8619140b8802d0dde202484f84890a22161c3bc87e9075a0202362c06d00410bae17583c28a3b14742688497091a1254a5d44c19ae21302286c4190a191afe75780e91dfd063e0c7856707ad1aee916801e841f0c4410746b785aa40322a1c54304da273a357c51f24491ab6230845516451a464b88c130cff529c00c4431a2ca43d4218431b8636280a333c6af171119361f88e808c970e8c1c387df0f061cac353930c8c17144c3054641932e0ca2303c5d71cce0fac1fa9045238e412a2f3d4b11821179670483e91c0d178e2f183f107de397a2f1ce5b07ea40da2ebce6707e240ea2d3c3f11ee90e061aa83808b032d849928b5c8ab3448486f82f08a6708b466f452da5ca492495990b48a4f149c1f183eb1cdd149e73983f120b9142e92492e50ee910663c08508836f06dc4eb419b930610640cd44fd8bae1dc227ac10d021e296a260c34b098220ba065c6eb0d5e0d6c065435786ae22a444b44efa99a2f021dec6810779131e0ea837704723292243c27506e607548978a79023a5244857820511764bc2238c43f0cfe249a235c3ff07fa4ffa22cc43708723c42228c8e509fa3eb2227c37703aa1142130c2610f290dbe07986810bcd0abe2d584370cf60aba135c0eb01da395a11ac37703aa4b820d9ceef0a4902960b680a509ae262419381b304d608d4052426b81e6399a0d9c0f10366029211ac83509ae26220d9c409036608d475d8061100a06fc74e41b3881203b460d80391e1e48b40d98ef2814b09ac0528455089a2fca052c4411432092c1b78089014a0c8421a83c98176059a052c24b0d32547c2d980a50bda0c9c48440a58496547c34c85b301122f6466a80a4878f1cf470940a58f1652a411e80a486df11ac1358989106a0224125807f099a254c1e48bd907120dbc34c81af060a50fc1e38e3a86df022423583c917b2262422c82fb04961b34238836f0abe0a34977436f889e1f1c1b744718e6e1afc1b743c984d611341e4446b931220d4266895308b20bec269912900fe09ac04481af060a2f4c71c91fb078e39a222cc26b041d0dbe1b7869511661b02220c26b04de2c021e4c26f17e90ede5ea8576873b334c32b887e872f1a5434b8699249252cc010437f9ae2008219ec1db03aa02f219ac6a30e250cce137825504c22da218dc6b104e22eea0dbc9b7036e1ba45f8431384d609bc1308b70861b011401042af855e0f2a165c05b087209ec1e442c78a7a212a157c86f08d50a2e21b800084f721bc233427982be4e7a126c00b0781087e16e91da83db0d3c1cb41e78be616020e9c5d11f0506de37689b682bb41cc33c9078819342a49f840a7916642fa00dc0c904f2006c0e9815d13e2029c22089ee814f03243d280a704f2074c0ae89fb22621a1c31387ef06ea006c13d8089071e06da0e9c01b01921e9413d827903a609a489887ef0c4e022406f84f71056079a0e9c0a7003603245228a55276e110451c415d82ba03243d286892262029c4ea415d82ba029c00d80c904f609e40e984411472037c27881ed011200846bc838f279507b604489590f4a282c00194a102c6141c938882b2a4a0e3c4c782c7142d079e0108d79279646fc50541d3803603243d2808904f2) (q (ReplayFast.packedGroup 6 0xe5c26584d112a611448ec843488a318fc0998a0314fa3db21cbc00700260594045832311aa0c0410181d50a4605341cb80bb10e200142a38491083a175a1cbc1d505570aac2eb408b8602022c1cb81d501760f761028047058d0e5e00381d5011601242698715099a059426b8301040601a4293913307ba0e5c62391d9215d022e0038013099a04cc26b84d30602080c8d284510e7a0e5c51f80e70d5a022a228c007099a0c6e099841a8603001c101801302ca0c8418084cd0266106c00380130602135c2698165041e0c8410181d50e2a012418d85e28093001c26b84d30912012405d8a348637001c26684d70fae44cc293430186020c6c45180070636004c13b83010bde132c099816512a613441078321040649dc00381d50416034406793590b6a524c0b5431b800e004c13b83010bde132c09981650642080c20d4301800e0594009820f0642080c18084d10c0d0c0600381650026083c1908277040607549ff80031d4e07fc0fe842d2a06066c38a8793008e2c8c0138a1f046230d2101c00700260594190808909a21024a469503040607f400f4203800e0224268948d00d2135c0b284cb12a6102400993d706421554003832311aa540c101869706023d6c164814e860318fc18d8f6d209e1a040a742719eea417c251905a831f019c93d408b8d06273a034c01300d2022c0c781918936001a0c7c0070322059419188d5072a4c1c4a981330e2e05ac0a380890106134438a894b2a05051e38b8133028e3dbc8068ae104e2053a0a3c1330dfa06dc63d82711eb5022e0b280690a82022c003814d028e134424e81f50041051e0a3825c82d70ac453e8f6e81170594045806900260ff41918a9502ca022c034801307fa0c8c9b081ff27fd022e003801302ca01a419188d50a824c1c0a3816b0116178a0b5c147064623542db85e2828f001c24e8d4d060101a6255800700d214d42b2854126d21d14291814d099a151c0c74069800e15049b4849d261a135c39b824e8027001c0ea8377002615040a393690a6a12740348191292209242d985bd004101a60038147002614d4382936926c222641bb81d50a46214c5cb9503040208fc0348568828f001c009889906ee05340ea893f02ca051c2289503145a01a4629820102d511460038377029a0754009814711324c1c29184510dae092495484c50eb511460a3801302ca1b9419481d506ee11440038c3f11a613442f14451800e148c0a6875a828f001c009837703aa148c0a6814728fa04643ad4147800e004c983816506520bd438681d506ee148c0a3884f111a09220a3c0070a460534986861d0eb6170432a4013800e004c0b281470dca0ca4a8180af0a4651f40a68451091a2efc388448d800e004ca81814d02ca148ca3e80af028e0ca43728451000e0534457828f0a7e1d1c0ea8377144a05949ac816108f61344246850b04b911460ea8377144a362c7fb834d051e12a422892292552399c62981fd03563eea228c37705ea106c389884f08a112a60038bbf0836126e2658088828f001c266800712f2004c8d2950303aa0ddc0b28147093651641258277095227144e789c113a623244ea449b8936165c12044ab89ae001a0a3c007028e135c0444147802646940ea8489028d12a6254844708b62cc2254cb23094b114c58d4489800e134c26b87cc828f001c0099503000e008426b814700da14b20a3c37703aa0534516828f000a0d32042c241151e08fa009c00700260214005803b0092051c200873d09ae0f640104401899a001a0a3c007009200ec0a384cd0189051e00582f523f21c1406dc0070e62135c0a3408586ee053406d840101090ebe86783ae81b7001c0a6848901b6004a244c00700260ddc269834522da1cd417c447d89a6001a200c00709a6004a104cc1f12be31ca06dc4d3098d004e0a681d506ee28940b28013001a002c05a804700760124200820b08fa18c406d824901a2082223ec329188e033c9ff44518b760922009c16506520ddc0a68013010b131c8b6834505dd004e0b28329010a053405d801308a20bd461f844f08cb1b943034451817605340ea8377144a16ec30f84a4858f075497990ae8027001c194837703aa0924427845101f645b400992a9081e0b1c89b800488a30ddc17a82ef068a131c1f086b9089e125c293444f89a2001a1f0c4c5000d02160038165065205340ea8377144a476420083e105ea0bbc1a284c7089e09242628007109e0ca49ac80850be60632227c00702ca1b9419484512246228c753844e88a3001c0b286e50652165c9188593089f134404485e2880317c436086250af50f868b68c3f02ca1b9419483e10bde125c2f143e1800e13448b6416582ca001e00387a4878f19e48174393864e403a0d4c5ad086e017c04b417782ee3eb40d4893682ef229c0e38176835306a40e08e3486b71554a268a94863f2a2c9348696862738ac0d88f98860b39641fa83eb204a53f480e4261886e10e480581a51dfd094e40183e0840f44cc005926683b33a041f5906882db47cc4fb93ee82d338c40d38e4481973f7c0d58e4a8053094c1c0400782da01f4065802910ba001c13084508197076442e816d000e032c0b493cd040e1e44485882c840f0dc422781d5105219745128c9c83b305b40658371279a00a442e800701be524422781d518ae) (ReplayFast.packedGroup 6 0x1a5c45986950c06474c21f89a329220efc06d87490d82037a1c4c25f0432082c24a8345089e022423e85ef0b1a471400d85650b6616e434991d313460e241dc94630c3218f21c4c603087e499c06d834926a2037a12fc21904160f8424a8345107a125c227808908fa0e2412f85190bde471400d85b30d26180c8e9843f1c3e031493380db2a3e146a28cc47d092a125c10c83e1068a20f41c4825f089e022428c852d1c32191c29cc01b0d2914b61c4844f01120f84062852d18e231dc1f48c6c8a3311f424a849704320f841a2883d0712097c22780890a320314347852d18da0fa4638452d8712082c10c844f011214b43238e7a8a5b006c34b853923a618ac06d851b9372307c63181e3189d146670c83e92492385a12fc165068a29f423f89d1137a26944e983170a36097a1c4c44f0101086610c8497092a11f40b391a51af219041c444e1a6fa131a265c54709960fac73d421984320f8422790ff010202240088e7b1ae2132e1f4854688cb39741f48e5e8433125c24a844f011211f410c90ff0c82132c232421988fa125c24a821907120ca4320950d118d0e26227847d092a125c04482cf0c0e3a9c98b8988859f02241618464843311f422785ef0b1a17b42d980892a3e086427084648433113c23e858d0bda16cc2f7951f1af2125424b864083b3492434a4195867e22c42a0417982f20f8c1f88e4c82f3392c1f5901082831a0472c40f9876610b2029c05303b1031e0229267298e0504212407b93aa274c06389a480a7193410c852d21da418c2a48ffd02e6014c0d8807b02f2335c80f84b318d254341f08f431d8e0f5c959838924924b942cf8f7f1e32146483a82cf01f202340ca45498782418a296c2191cda39d41e0c58d29fa43ec00583e1078108661fa8e6d04320f8425985c921da05e210ccd711c7e093423e84951cfe0e246fb95251056492470d90751cfa0b3c38f8219087a2f9c2968ba0849b0f641eb855b04990a7e202829e8a7f14fc3324547a0ce0fd473945418652304419345018652179c1934125852a0492247c5030a02123a29fc3e706f64a82247c48f21e114f61f18f768a7322cc1df45358dca0ca42f1452387d23dd2290ce1507de386228fc2b11f4a230c2b78e30826f113409b451d87c2447228ccffd1e320864835451791fe273a0cac77b0f6a0652288cfe503563942285c46d09d349649a24313862606f40d38e3e89b32bec2298b008897112c22689ce82a307ec0a890ac89af25cc4df44d58b22436a047d4ab23d1001e047800687330e640034307860e001a269c6af000d13463178006899b192c00344cb8a3a001a0b1c163000d0e761ce800683eb07d400344c9a4e6001a263ccd3000d1316274800689871bfc00344a98c52001a24dc627000d12464ee8006891b25dc00344899276001a241c903000d0dee1bd800688ef18d400343e7912a001a1f2c483000d0f764828006872b0e5400342998532001a1ded2a7000d0e6e4ba8006872f1fbc003437f87ca001a1a2d30d000d0d0ea818006866f34cc0034323a60e001a190d19d000d09a61348006863744c40034301a1b2001a176c53d000d0b5e265800685a714fc00342c78a92001a155c523000d0a56290800683f7147c003403d8c0610fc3918485007a4bc414481fa84bb001c43f85f519a5087e1de8926841f262419382d28417151c0034203800e16fc28f89510bf608520a3d21321be090a08cc67b1d05045602a80fb886e16ac04b40db8b524c4a05ac0070a3e16cc11d907f0cd10246003851f0b660d0a024cf7b1ebe1f2c76f404781f6087c0208090805b001c3eb839b298d003e0038523029a07540b28013028e1e640079503234a51f4516802d06ee0a3c1a6850105ae362c372800709ae0012016c0070fe2156c1c183bf09a20f0a007c007009205940238329001e051c291879912a6004c0ea814d016a0ddc0cc82ed186a28b445f81190a8e464413b911f0c3a1b942eb949309a2273c50189bd0032275401689c0816b01240b28147002607540a687f10ace4aac87b91d907b901260b28047029a0d1419f8114808f001c29181470f32003c00981d5008e135c024873d06fd011e003801302ca080c107819906ee003c0a391710a461e640ea84d309ae0124023834501b60bca023c0070026003c6b883770a46051c3cc81d5029a131c61a80b5008e04641058cc50041080e0038523028e1e64007801303aa134c26b80491ae2097410183830fe109766bd8c6707ce35da101c00706ee148c0a38799002607540a68c35098e28b408c8047041633142f14147800e051c38a8165002601cc00b8203117e134412e4203800e051c2698714828f004c032806f02ca065c190841a801f001c00981650a46003ca8191a528fa051c26584cd066e09720a3d1fb00e631aa007c007001e131438a400f800e003c00981650a4605343cc8a2d023209dc11484cd000e07541948115052a066426281232212011c10580cf0dca132c2f1411983aa0b1c08c8858822b0ca40ea834d0dca362a007c00700260534007801708ee045407d82030996051a101c0070a7a170c2e284c2828f1fc400284c68117254c0a3816a80d3280c82b40138406004c0b281d50602022c46a832300d2469415580070646132c18d4069800e004c0b2808b06462354180820300d2))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc1cb837507360b4c3a3803f05ae0b1c27e871906821a8420c850d0c56077a057c165089e04e42278165024200fc1348093072e13541cf8f48813b0b5c86f409385a602bc2f0839d007e024c17d819b1311024e16980af0bc20e7416b8133073600fc33880d901260c9c7b4840308123d8c709836f0b0600bc20a8f5b075a1a2413e87ed1ed6078474d409381b20b4c05785e1073a0b5c099839b258a113c3a3803f00360c6c1ba8269072e059419086570e5a1a8c06f86a1058e10241fe807500a2142407a809d012606140ab8145020e269c08187d90581061603e82fe82af1e7c3cd801902ae269207ac0af05a6100c3a3842d0a19036616b82d3015e17841ce844f073600fc26280d9013a0614193826902ca29f409480cd15e600645598a5d0a2601f412a836101e9061626282d3015e17841ce844f073600fc0c2819b803650720c2ca7d02522b8464980a500322acc1b38353294e29749b08af281b30e6c06f84c505a602bc2f0839d007e0364193801b14fa10244d140d985a602bc2f0839d0bb600fc06c91e726be29f206cc42d03361bca057c39b030a02bc06f82c501b24d7c202842d03362ae44cd8b1a85b33d8c74a8f6519523b6206cc2c50d1a1a5c1cd80df015e061416b84c50036196c32b844f007e03640fd84d3276e10b407c816707ee1014263813308a21fec0d0807481b30b14057818501b22712162c697007e0c4400d8293862e2c0a0b0c0e901d637a2057c69700360e6c057827c8207157c23c8293098e2e32057c1850d2e0b5c262801b0d1a0b4c227839b0e8e00fc19181fd058a053415580bb01be4a240b080af002e4cf423d8337077a44f44c4876d06c65384228830b25d902be15580bb015e47443cc8a2d0206106a0c2c1850d2e00fc1cd801b0e8e0c9c13e8337122e0b620c2c2fb0d2e0b5c00d82d3089e0e6c3a3803f06520c9c13e83cd073a0cdc1718491030a4d8c37383470ce6146ca1a933d077d146e06f8a0b08c70eec27b84630a33249400c44d7a67a1432162c2c50d2d0ebe2c383af185d13065948677164d12c64e089d10cee272208dca070235129601f93b7011d0e0639094a716662b145af82590701125ea538c38892700644e989c109ae274223ec7170b761c4c35182ee827b04f409b80a3889a00fc4e3847d16362ccc22a80a302ae21943d38b3510160d1416b86a711ea2cb223ec9c7163611542278018889b111453243b7876e0f32222c445138e0b5c221444582ca2bec1268445039f23ac4e3844d166a0c8c5518b33062a073a226c35511b22cca222c9c7163612ac22a424d888a09345988445049a116c4e34445964612944e24401862a182a126c445088e273a08dcba91c4d00fe01f873d0956100423e811b09260ee4126824e87730fc41f78e7a849f39bc1fa9060823700fc255873d023500fe2558089007d04e627a8018807f1004255813929fa00fc2934139807e04e42558401049e00846b889532a4a0ee409492e505ea2b9c2268a7c849f10044cc84ab007e093a0a7c14f168d124e200899888cb0fbc7c1444388aa2c6a1eac3d50a463dca1f1c14d0df104f609b8c2108aa291208dc089099500fe1f1803f027a12ac265403f88fa1f5c01f811b08350e2623d8424827b100423e84ab049904e6255840108fa04e4126849307c60e2425583b907c612ac23e8443068a15d439b85e3027604f42308e0507de3822230c1650241110e24b801b080212ac41e8443029e118453e44438956100409c847d0982110a09cc3e30956149c1f1838908ca12ac23e84b307c60e2409c866d02ca04849e3915a892f0f8c1c484ab08fa0594249849702720084090866d0966542a24bc3e3092612ac2008d711529124e20084ab29fa0f8c1c484ab0a4e11963eb841a87c712ac04443d98a7a3df21eac3ef07c63de21c4c40109564514200811b095604cc1b883890a4d046e20080c5095611f4a63811a877f0b1c2844205881a103c10a83d5004d02ae05589ca83cb037c056c20506e6047413a81d514f216cc0f2945909be02b425580d083cb075413a8373119e1f2406881e4840b037ca488c5704ea075410280030efe180c1b98c230f910e360998a7d05aa102c7c343058bde113c14e916f1a1251241cf84b120ed061e91281871345027e21f892109de027c30186970c1904e609c8304827f11941f583f5207904e61c68139027e0fac7b2438d860a119409d8e1907d2385a182c5e5060a0fac7a0430587ea179212fc28511360a0a0ecc01b0d2d046e08d9525243a132a08dd525049d036e22783e10112036c08d825f004207641c7838d060a0ee41c4cb9502660a3c9a3430581b6097c2278089023607641c785e3003611f409e830483b30f84227808901b6097c010847d03b20e221dcc52107ea169a1c4c081060b175473d42bba76e4ba4061411b8236097e1f0844f29fa113c06d84488237036c227808908fa0f8401085351ae2097c2f189890512059c8d9811b21720aec0fe8a9484bf113c04480db004220ac227847d0112036c29a8167023646cc0a6832705120f84010820b010200141eb92b307b2159453d801504be46942088493295219040fe830484bf09f43668e5884330c5c1888a2081b7113c044825f00fe0e2473d844f01120864105825f0712036c23e844d08c24ad206dc44f0036) (ReplayFast.packedGroup 6 0x7ce1c7812683d7024c29c801b0b7a086c5f141e987fa05420e8c26f04c626e20c6c1fb042a11742f4417da9ce057c32040a182a20ff448780a1008605440fd803f01b60b5c86f817d20fe06340498323271216f410a866f0b3a3bbc31f418d820a4ffc67b803f024e0e3c0f98a89050505f6100862b024f0d4c1a341058752082206ac1fb042a187ca8b4043808602861fb81508087054417682110542156c1e783d300862a2c180840f249e17142e085bd0572000c0be83c503f600fc1ff81051b1a528415387fb01420d1429c8b84814300fc18084f9089e180c21f855b05f60c9c4bd8183000a4edc34a824b04fa20f45448a7b0a6e0744093818d0142295ca6a81e903d61f9406a8b8683d72e0c03e836483d32ddc5b78b7310222dd2050c35b03d6500c0f480a106be2a121adc7bb0f82203c3cb84a709ca11bc9b68a91150634a4549418d937206343dd87bd101e1f74253838708de28720c6d40303d226ac1b08a22830715dc22b410595160c0420784ff0c0610fc102854d0c66041419483270306252416e925d004d04161cb8639107a037466689a309e2145c1dd840b0dd22112021d24f085a1324500804312aa103c0c6818b004e0a9c47b810505ba04ca150c15105720bb41088003042a16542648507007e0ffc16b90e124260a8486f835b17962214544435b8b2a10b438082d7007e5284a738165064e052c2f98093050a1212150c15105da0ae410a8595085a0b5c90990e107fe256415094e702ca09f424242a18b2a0ae41028699199a19a41508516857307ec15c42ed83f616dc1fc858f042a0ae6206907f15160c0213cc2b91cc908460a883ff05ae437c474420583fe52b20a8c205073a0544876941111d105460a8838f04f105461ce820506b643b4a088151007e20aca9282f51312178a0a8c03f005a0bb41ce8003064e0ca410884bd02a2059c0f78bbe84230e74102835b06520acc15a832728220f84876882b06ea037c1d38ccd0776173c0408e6b1c7a39e47048e4f0422120407689f2874f253413e439d840a43b4044801086eb0ddc2a04279811208148768484840b16dc13c858f040909e601f85ec840b0d6c87d800b002e53f491e90ed06ea32b4264842d007e08142f7858b00360f8441582790a020b3a1bac3db21da05d21adc35b06ea0fec1c9d0ed00210dd606d84b286c70e9c2a1435b807e471a1a9cfa50ade1a0c2034347916e273a185c30b29e23eb40e081c31c9d0c2e1858e251f5a072c7d9430b8616397c0df8e48861706f4a2742c5858a0a6e0a7829a858b046412841e5a2ca0794a73429f8efa524408f429b8e2e06dc70e42998b221922128c3c7204908ee2af9338839f16d42f4849b063617ca088c39f0c9d02be08884f30dda1ba40db891f171501fe1d38239054500160028b3701b601fc00d83530e3a02bc18d839709ba224441580c791661122051c9a9165901fe57d81cf01460e6c0498353062a059c41980df018e20ac1f2833707ce0f843d59235068e01fc3488dfc818f028c049808901460e6c0b3809305a61d1c12883e70996053411d85270fae031c1a1425181460e6c0b381cf10660d4c18a809305a61b9c14c85c90a4e1ca43eb858d10b646941ce87870f560e1c14d825113b10a6604984ca839f271c14c81cf089e110a14cc00517f22fcc50d809308a9073e0b383530e3a0c540e780930736137406f8299226a1eac1a3807f0d220b1414f8dfc839f0d4c18a8167000a309c3678497000a0d6c6ba814d06a61c74051874f05320f940fa813311d613744d4849507a9028e59b80058ec20d4c38e8005039e2cb4374898715f6006c0518b3528c22b4433581330e2e26a47c740a3a76e028a0e7c9c7000a0d4c1f082d70032219459a93b7088500b606d84dc800b29940b283530e3a2bec00283e1039d00164e38afb06d20d4c18a8363061623ac16b807f088a0b1404482ab05ae00140a6802d099612b407e841f02c237f2162c2ab05ae00140a680890a4e39bc2eb83b9097212b487d80fd148e37f434482c50d210d8e0a9883308990d6e0498b3686a700fc599434794762434521430b862a174c1aa8b3485ff005489342c5807e43b4415806d216a0c9a132ca7326f203041a1425184a22db412c8b6484a309941288b8e84d3134464290aa842710e476c41ed9fde40140d88e5c83c352fc62d8f811ea6071470e41dfa406113c8e9419b807e1b94227948d02ce227c01f863f073e415a07ad2d11fb21c4a049c03f015e03d41948092822f0eec18a8c12812703d4049839b05a6045c343865b0d0a0d6c10990df22aa068401085930739045e05780930736045c13e862b0335045e169887f07ce03d401f80af0dca113c34a85db05ae045c2628451014a403a0a2c43d1e19045e14a81ec81eb02bc049803f01ea077c0cd814515164d0408b834283bf0e6c16986230c560e7413e86cd13120e4a0a2c0f50556053416b80af0126113c1cd803f033609f40a283b703ea1d620a2c2d30e8e3f648ca92d1028a1c641bc887f0512267426b419b85ae13141cd80af01260b4c227803f064618941ce813313120c9c24980df02ae0eec27b801918260c2c4b983671565055e76c897d088e26a20a2c337077a0c9ca70410388460f0a07ac0af02cd03666498b48815f006c057883f0636196c32b80930c06)) (q (ReplayFast.packedGroup 6 0x57673181cb037a06c48248fb70a5e3fd201cc98902ba00e405289cf04da282450d844f143a28844e782d712a614dc09486d88073001c02184131c92401402a819f0072402a0cfc043200a001c724841305ae067c20181db200615e42c79217005e0eb40bb900d0fd209842d787f31935067e724805506162a5480384fb04c20b24418415d9312001c02183631c924014045900b23e24c144318a94811701542098039886e16ac03e8096803f0c4414940078322007c02e8007286a022401c80db080a082c23d808b22aa057400d8699115a4abc391415d8116455490f8093007e07ec0b3814d10664df4337855b02ba1a6495786cd0aaa326417d81c308c5057613e8687017610b2045c539271229da02ed3b7107900e6a88817e803f46140c88089000e010c0fd8413007e036c2029435243e1af423d820b003e00e4277805d139e145c1998f051dae069c0a791f109c2038202ec4ef03f6074412891f101c24df42638483041d00e600f8007032202248c28405041600fc02e803903f647c4070848d0116120c308907f098d022e0b3820f04ba21c202ec0070322461401f80db01121014105801f00ba50d423d921f008607ec4e78517120e2e7c045816706c628ac05d91a519321afc248924e8117104c0458b9b072e0382045c08b034e3c12045c25515850176684921f00ca541c0cf917b100a47dca558aff00ae469401c851701161ac40df8f1a8073094413782571375007e003819101124614202820b286a1af490f80db007e010c141827f071e05941028d09211e015c41e8039085a12441cc8611003e4fcc12281d302ba070c02e41d38a2e017201cc27f040a00e435d41c387761ba427841a79e0e3c041458f02805b00fc016417f807e176c2f0818c82f73ba40d3813b8f8a3bd421e8ffa800f022416b90a9000e50d435e817b011200fc06d8409080a038c11a801b04ea0844032822d044620148f591f70636015ca9b83010a0a10b418d83730086104c09d89cb107a0d1431692ad168e114c05181d3185904ee122805d01d2273c4dc817f0276070c2e8816b1f46281209dc271268a1fb44008467087210f4832405d80ba070c768813b1db901767898f0b1db2017478642458486070c74a8eb909463afa121cec91d2e128c7624211846a001c13a8089081205ec108897f003d08d60038089081200fca1a86bd02f6010c121803923d648b411a8953000a0e6c122868d0462084e23e82f51312097c1098263894610e4789425f9eca31ec8214245873615c434385c706724cac38b4243811210142168167000e32dc044840902f607ec6718798846b0f24142417b800e0e3c0bd421182ca2102071c50701c613220bdc03f064e001c48b8211033205ea108c03f06520c9c144837701120b5c2028211050a0e6c2b88713172610b2108d0910c3e50aa0bdc007011210142ad821102f608149574211807e07a60f4832882f700fc19385650ab6131c194828906ee022416b895301b60bec1258077109e48a453d86e70b76059c12f88330db61904083814982921e743d090830fbe05ec581858128662d7a0bdc1490f3a420c06d817b0413006458284e7160d05ee06d803f0a32160201ec0031d4e4e5c6bc400785be001c01e408b92ae1ac479a403d8112022c10d803d02f60dcc0ea912f25c247ac413417b83a222f44e7403d8112010c8c282d7286a022c35e821b01b6082401e901320323c147ae8439014619aca26948d00ae059479980370b0e0dac4d3813b12ae128c8038e9f2046489c7f1403d81160dcc8c28089007e0b5c1048551286a1af401e8d2d04860914897880523ee015c108921b278a09440bd421186360d1430d82512a0a1cbc0cc81b7029e3d7a01ed185011608241b9803d068a34241c88d8d05a100f61d5808b06e64614044803f01b60b5c104854b286a11ec0fd816504220b4c1cb86630a120c842ca85f70cd6015c0e1803d244e1afc524421184f64312104c373085a00e48f592e102ca0cf2045c0890086461416b803f0826022c2168c1b23d60134380821b041208d41519025043e4074418821108723c02108c2cd00010826193898903d6401c80190051dfe0b2421c800083d7254c0528a7d05cd022e8c281eb01160184402872283e73f8421b8fe6811746140f5803f01160c9c1bb803c811707ac1218089230a0b5c01f8555275e165440282350c56198c38089890e2e022a0f5c1fb00ca1e640b341e983de059a0edc6c10cc602420a8c2d309564f22003c0072109028670e8f7b01d61852023c24306ee09041a081db214e29ea021c15107ee054402380a103d2010c18091470a0a07ac2e2803f07fe11ac0f983270652424c09341eb82a2011c21680a103d2010c30f809d07fe11ac0f9821083d316dc1fc8301085a10342ee80ce814305441fe815107ee05440238043085a532c1ff8010808f243c05081eb041209f40a88263012600fc0f4804301b60fdc16b90df19ee4ffc082832706520ddc14493b705424e4c360868d007e024c1fb82d706ee0a249db82a127261b0486f85710b820f4c53d8047278a4f7412442a1a1be1b6ca5585f321c21c0417c420982a207ac0f480a100860b5c86f820884c7054402180a103d207ac1ff828505ae437c0934211850a082650c8fa483d7243c0a881e903d6010c16b90df27fe) (ReplayFast.packedGroup 6 0x16a02fc83d05aa280c53e8f8a805f00fc1cb80d30bde0b5c003804308261e2401789cb05aa04cc53e8f7b1f0e045470e402f871e00fc2f782d700fa1e241cb8003000e00bc02dc133007e20f44418278805f0f3417b8560800700fc003858f01f2262c2f785e905ae000c42482050196062c9758457068a03146c6841a8007163c01f80f90bd216d42f788630a5e02bc003800300b6032c83a805f0a8a004ca2a926904ae09bc1cb86390f121bec4fd40038b1e00fc07c85e90b6a17bc431852f131602bc545817703f218cc16b843f000600fc003802f02f2011c1b14179907a036c01f8165072e18e406f89a3071a273c4c78257134e279c4fc819313e505de2c7803f01f217a42da85ef05ae14bc05780070312062c01782a303a20e5c3c481b118b60a6a07cc0db000e010c03c84b30a4d02be06d8603015e21240658079299d032e01f876e815f180c2c7803f000e032c4c585ef0bd214bc431805f085a0b5c2da868128aa49a448d815d072e1e2431c82d5015e3cda065c58f007e3f0c03cc40302fd017e2c7803f000e262c2f785e90a5e218c21682d70b6a0574a2a9269072e1e2431c81b701be06c44e7826b1bf5016e2c78003007e001c21f805305ae100c0bf842d0a5e218c65c884928aa49a483a81f702f200bc02f826f00b60b5202fc2d7007e06dc02dc98f02b900be02f81b100be00fc21f80070086104c33880cb00b603e480d8fe500a6407c02a898b0b1e218c2169015204e3ea401780fb2052161474f405b807e001c021841300b62a542f7807d00f2067c0da8fe101f63f9a07cc595007e001c02180f9031235e46c680210306033a07cc59501b600fc00381f902ee03442f78cb905ae05e407c863900fa272c06f840b1e0e070c81640f98b2a493c193832901f225220bcc31b132105de30f859f03f22a2c0038043082600848ab90191d6212cc753894901de03ec0279021199a16ec11e80e1072e2642065c0070b92121202fc0db000e3944545805f0966100c242405f8086001c726802100be05fc0bc405f9c6a017c01f84130bde05dc729947501f500de338802102ee00fc2f78fad00a2032c2c39345006e1fa43f98511019e167c0d28e4d1c6a3a7c0d441a583563f840f98c9a82ef00fc06888631ca23f942c793d282bb010c0038021007202e40238363085a010c0038021007202e40098329064e05d42c79269249e23dc07cc2dd01cd02e628382730991022e3408312808f00e4003801306520c9c1bb8357051242440218021008e10b49348174808f004c19380070072010c010858901a2033c65c804680a30d647d6403980260c9c1948289000e0a0c142837701721e2c91580390a0a0c0410084c880730a0c1bb82892456262c0824013800e00e40288283050a02e400983b301f2314404540f985060ddc14285e90b6a442c06ac00f02cd022e9ff810504723a9a009c03900a20a0c14280b90116001c021844f0042038c25d823900261b94134807d149102e61bb822d045606640cb8c2b03ae187c10a80f9076602e407184c9004e14145344051811600e40038043082603540bb81a502ba06640cb8051034e3b5429780cf076618140df8fad038201e40dd41a5800e010c209805b0b7e065c02881a700b60694068852f080618140d781bf837a071c1b78fae835f3eb4a0481c1200a400c27485ea82ef001c0d8826f02ee016c0d28475038207347d6852f093105de0d8826f000e010c0ae8199032e01440bb81a78042245418541778a5e033c3028fad03824dea0aec377152a05dc49682410b1e16d445540d5811601f400381a70282022c021841302ba067c06a81b503e5067e0f68055037505760e381ed033e05720d3c1410072001c0218413034e3b5488a948f009a06bc372847506c606ee80280fb201506be14494c8834f050404580070086104c010830b034e0d8c447805503620c0c36f81cd01de03ec81041a7879235e20a0c0070086113c02d91f106fe0b5c8bd884710c6080c00b802105ca0e22045c039000e010c22781fb01161b9451580d5034e0b5c0d7805b0b7e05048f891bb10c6087a0a0c08b0dca07ec0038043089e00e406a81a705ae06bc02d85bf1456050419b80d321de087a0a0c08b0dca07ec0038043089e00e406a81a705ae06bc02d85bf145654dc33087f701a214bc0a08604835f0a24141822d0462089c17882ef0b7622344b783e32945069e51586e5034e0a0c142846918de10dc63c41a7834e10dc33d8e4c834f394c0dd81c9035e38b473b852f1c810356188831717ed022e0038e6680b72a5494e81768073001c0218413131200e41418285011608cc11681a701aa016c6f98e37087216c404b83cb26be1fd40fe87eb27fe389420193451cdd035600382d7046208b406a93ff01a612a490b83bc81ab010c003822d034e0b5c119841303fa08140ff849101aa4d7c4c586630ac6167c4e78cd705aa013c33e8f1c834f39747f781ab03723ec481e858f0951022e01c82851312001c021808b1cba41040d381b180fa273a0d3c6790cea40f481f81ff05ee3ec40d58fee81172624003808b1ccd016e02f805b1c6e08ac6f9408b9312104c02a807d0116069c22c8f11012e0b2c2cf85af09421c6482941a79312361401c828505060754003822b045e04bc0ff82ac833f0abc03c805f1c6d))) (q (q (ReplayFast.packedGroup 6 0x3df402a84031f0600dc209803901de03ac0798e991dc23d840ef8f850cfa20c421b8c831f1100e601b83b307ee10142018c330826387c1058f7d00aa3e0c2d2844f1a26345407d804f1f123b8401c81031f0a072c33e8f610466273c04984b5000500e601b803908f2000a01cc4ff08063e0c1fb8f7d0b4a00dc20984051c3e015407d8f8904160b1c22782d71a264cf423d8f8f0ace15b489e853f1f1a19c42be871f04a611b201bc4051c3e100c7c184c3038a3d52013c4eb11e9004e34d8320800f001c04980030e92159c1858329064e0a349db801305c20b8c34c8be30d2a027c2b540139f4a001c0b389331431001e001823b0ace004c01b8039007a012c1da8d791d4e014495081a1000e009c1b1840b205d014616b8003051a1d242b3805105ca069c2b988af00de01ac4c4871708ea07ac35b4051864e328490c82db0087140c352403d813a008201cc037000608ec28740378026000c11d8283050a08a4111803701aa21a421f849f22e624740cb8326806f157c0fd82051a4a325c753842f0a0e21a2009c013050a000c3a4823b050600e42af8d2503aa07ec16b8953006e0ed47538ca7051a10bc2838a89177a23cc45789890e2e04cc117935f02d500e60ea8cf715124ffa01bc1d500061d24010820501c62a24235402785a62052009c00304761212003c0df0792268a001c0070086000c0108003000e004c01b8039004e22740828d791d4e07c418c892e804f004c01c8371006e011c1d982d7000600fc00380272a6e54e417482e306361c3c10185fd1a4a24741a64027802600e41b88037008e0ecc0038003008630cc01e822b044606640cb822d0fee1034300896b084e026c013828f12c100f60098397007200dc00d8047000e000c0218c3304fe038461587f7033a475406f801b04fe0dc4001800711ce0a3c479838f0aad00e600980370036011c16b803f000e0c841cb803904ea3424070883d071a01f41c7805a807300e4009803f008e0b5c1908397006e006c0038043082609fc115822d026600f44e58a7d05623e1c0508ede807b004c01c8037003609fc6bc803f008e0b5c19083970006036c00381fb00fa082c1c7891d00b61d141e6834521ee10744c6947a8073004c01f804705ae0c841cb80370036001c0018043007209d46bc920b27fd00e613f80e11856171c3fb40378026011c1d982d70006036c01f8007006e024c02e821b0a724edc34c80df25ce076436d8d79084e25444d18111105e147a01bc007000644ec0238013008630cc01b803901b600f43db81fb04160594a6e91a70846109442b8187099d00f633584608073001c001850f0026001c01f80db0006011c16b8037227600e41d98d791d4e342441e86db08fe0c841cb803d054e01441b984872122254423881b118fd014601f80e1071a01f4162403d807e0b5c19083971a1220f4003805b0f9201f40a0838c807304cc037813506e20b840989171061600f47538489259d00de00380030909004e0098167006e46946bc4037800e00fc0018037008e00e42874013807e011c01b801300720ecc92780070006143a01bc0470766000c01f800700860014028803727fe041467b811b064e0ca421c8a0b01be1b045de82250d2900de001805f0d2a017c0288003006d017e02383b300061b044a882030d2e0f2413e4051808e0ecc6bc805100be0f24101405f80064e22028c003000e059c8d2924f11d100de01f80070d1a00dc1938556808f000c0038043099500de00d862b07da15c2017c989064e04fa001c0db007e001c0218003005e001403c8047003600dca6391c5292216e42d980e5087a05ec0284047805e01e406d84a5000600fc01b94c70fae07a41674037805e01e402180070a4d00be01f85ef131600bc01c80b900260c9c001800700fe02bc069805f036200dc1718383019e26ca01bc03f0072001c0218413008e022c1b18603006d02be01f85ef131600bc009832706f205442c480af02b9022e0458fad0a2219d402840af85c60cda03fc03f0bde00bc00983270dce0cdc02f81b1007e034c2f782d7005e254c4c580390172004c003807d069e01fc151867b06c607544448a8880ff00fc06985ef005e00e44c58003000e010c7d681ab03e60e0c067902f0cea40aa02fc03f01a617bc01780130652262c01c80b9064e000c00384131cde39647198c81023201fc285402f807e17bc16b898b0006036c003804303f6104c02f878906420e5c069802f015e0e0c32f9117287e033c889810b12ba14c427182c1020e03fc065818505a9032e4d981b11c3902be01f80af036e0b54137807d1ca619d401b40af815e230c0b440af9f5a3fac0d58e5680bf017c01f80db10ea0d14017898b0006001c0b281210ac20e0c06780cb03ca291c06d803f139e280c4d381d11e69017e02f8397007e0c1202fc03f01b617bc16b898b0006001c2da818d019e1c4c2ae80cb063605945cd9277053a1584a7380f72302106a017c03f0bde0b5c003802f064216d40e787890e2609d418d838f0a6500be1c7803f0bde0b5c06d802f1316038c00381fb00be0dc405782f505ee032c27680d7083502be017803f01b621d41a28397015e033c1828456815f00bc01f85ef05ae05941cb80cb060a03da02fc03f01b600bc43a85ef05ae001c1a2839701b600fc099805f00fa) (ReplayFast.packedGroup 6 0xddc0cb899322160a2409681e68057104c338806726be3c547608e670c0e0234015878f08d9019e044840500ce10b4343804a805f036c01f83290dca01a4017935e80d300fc31f806880b7007c17d932b131101360be82c3009900e601f805b003e320ca4889350556036c01c868d1e9e531c2528431085a05f445c82ce8073016c641868d05ae30644a982ab007200fc641801f044a016c900822b045e42a4a488935029a00141cd8f4f0bb601e42f085a1069a2a244348a2508521b9412f8437025d016e00f822b045e52443458ca7041642a402d803785ae00da02dc03f0c46185c85482ab029a00b460c80390042107400193ff0ace153c2a0403981fa01b41fb9165085500be0cd808880530584746402585561fea00fc05b005e007c4ea803f0432020200fc05b007e00bc00f8029160e016c01f801f0052016c0b38025106600fc0178b610702036c5a140298052016c0b38025106600fc01780df000a00e400184b526422ad201cc53b0072022c1978ac70ca609640c0408b8eee194c56340398702036c00c402980b6059c0128833007e00bc00284f1087610f427b80291826045c01c4029800a016c0b3802f007e13c40128833005100e61aa9166804b001401c803f00b6007c040844715f200943ed908325c62ae2040c05b1382016c00294a9137626541c34039805e0014594844713a900a600f84f7138200a44dd402f80b61e2c88880df0e8e024c01f802d226a00bc41584ad07ce48cc17f805b0126037c01f802d226a00bc41583e70cb626241938089010200e42f140818126037c02d911105a600fc0169135005e20ac1f3923300160ef419d865b0e8e1e2c25680db054a12cc11091e3107500be4c4832701260224017804b06da196c8e2405b8036016c049831b072e20ac01680c71121016e02d806b85ae010202dc1650036037c01f80db005a016c035801b148e24e420488410d324bf2035c83d149a19ac040405b858e059400d80df0576016c4d189cb00d60e441b88081826601fe53e800880d70f34301843f0c420d149db8323005a0b1c06d820b007e0e2c6c6807f064a1b8489e806b144901fe4e583cd0c420d1401f801b076e19ac36185db0e2e0ac453e81e104b5016e00d83cd0c0610fc3108345276e0c8c3a2802d058e036c105803f02ca50d4204908f255e2f8c2b3937108f620dc284805b00d702649b24061864e262438b813304f201f40b5405f8032274c4ea89c10cee274202ec31f0686085ca9692ea80b70a5408090d50c061d141a2838b087e450c3704059964a130457c4055829e114c051405386ba1a9c0134051a8aa23dc934404f8772093a026c6e50097001422c8145208100ce12182710066078c52b8851075d011e4fa8e728083022401bc03700820fd41f78e6f0b92132c02384b30725011e1f083d6808300dc1fa85c9099617142b383ef1cde011c87f8010806f020473d80370b6e01040274037810239ec02680511ce653f40408e7b009a01447399183010239ec01f85ef00961a1474180371bf9012e0408e7b009a00fc2f780511ce6012c7378053082a12dc02a8637027901569528689148e2712028c3c5009f00b428e8526809b00fc04080391cf501062b380028073000c2af85ec806f10f4002403585a621fa004c0091eee00d401b80391efa0faca888e1e807300dc01a800907823dda01bc03500123ddc7c183f507d2387c9308f7c806b002401b8f76801300d400483a507e20f641ed8e1e806b00e470f800907fa3df40208f89007e00d41d2804d08723b840278f6106de03447c2404f8d1208cc05a404d80823e2402a8035082600241d28005012202d41bd804d1eaa4d143f487ed0fe620041e584670bd616c40798ee11eb208ac7b0404d80823e243b594190011010602a80350826002421b85ab01f6326c07980ef0fea3d8474c87eb10924d147aa40398812002201ac04f00121024044804e80131194004804f07fe00240278f831efa09343388005007210dc21c8e991f123b840288f610466487a004cf83074a002401a8e99085a0c0407780f101d2103c70f8f611dc232dc03080dd1eaa08ac0d68f58806b002423282d71f0615fc01c867d0d0619e47c28f611f1208040208f27006a31747ac8e9f1efa2a3c0c78ee101d6387a020c15f089e00f602094f501790026004803d0071002623282d708263e0c1d28e99085a0c0401991c9082e014420787e90fda19e47b0878d10023e2462e844f08ce3d640b98059009a016c770808d015200240848153273e3c9a02dc0610d89016693d8f7d0872172c770403d9f061a0c7b086791f1219f47c2867108ca080401e841305ae0174a738c5d24f610cc7ac8f7d1dc216c402c805a80bb3e0c33e8f850ce219e47c486831ec2080401e8465074a01744d6800280bb3e0c33e8f850ce219e47c486831ec2080401e84130bea18b46ba82991f1e168c62e93dd1eb23b8402c805b1efa16f429f815a80b710e404b403988ca3e0c1d282d700b600e470f405b80ba104c7c1846507fe3df402d800080bb119402783ff049a00147be805b8872306c77040518d0603c420b404f9c3e01f470f83f1074a271420a8f8505ae0934002804f1f0600e601090df0071013e1fe86851efa10dc7c4404ba23a0f84103403d82e2030a01cc1b91eb100de2028e1f07ee)) (q (ReplayFast.packedGroup 6 0x14016821b002a36340078017807e007c1cd8717000e006c0998005276e20f416a8a7d1ebe38740de8f52801f001c00d8165001e539c8b28a46802b0a3400282c10d4a13fc0b14011803e50dc003400d807e001c00d866b01b6059409c8007003619ac00680db000a4edc31f816502420e7c003801b1e6a03b40798ed32152382a006c0db000e00149db816514990016008800d000e059406d803f003600143358121134e005431f8a4a802b036c00f800700360014335803f06e61d1414a83cd068a188430186e1087e1a7c34e820b0a190016008800d003e001c0b2839b00f650dc003801f007e006c0028325076e27dc09b4011803e001c1b981650036030c05f81d50f920834243885722ca08fa007c007003651d2006c007003651d4003801b001742a449c400782ce002c00381370009002e008800b007e003c194801f064e003413b8007073601c41e983d1247e052c4a991b3240e35d400a4011807e003c19383290512007c00682770016001c15582d721c2438c53d802b1729003e005803f001e0b5c00f837721be004460c821d06721562008d0df003e0ddc1cd88d722ea170419a400f801600fc00f839b24220b5c0308952801b002c00f800d001e002c01f801f073601c41e9807307a2051c018837708fa235a007c00b007e001c00f832706520ddc00783d300e60f44042895303aa48fc1db91b30029003e005801f001b0b5c15f400b807e001c155814d003e0b5c008800b002e007400783290f3200348b28021004a06ca006c9f705561fec8d9800d0a560bf401185a0804300fc0078329003a017400f82d70022053400b828916ce0aac005879913ee001c8b28025022610440608641008a008410585e1227a1bc2012c9f707364de429585a1014e008e2f08020801f007c00e89f7007e0b5c008800b0046007c0088017004a00dc0078953000e0aac01782f301b60a441838014806f05348f29171063a231494a4023803e00744fb803f05ae005c1cd85f3240e0cd42d080230ae64bba011c03f003e0e6c16b801d13ee481c6ba83350e26005c008800b000e053400780f50d26008c8ba82371449008e155802e803b00fc16b80170022002c00f839b04ee008c00e83290dca012c344822d004a17cc23e8189018a020c9ff4025999e235a00ec01f04ee005c008800705560e6c3cc801d004a00be098802ba2e221e2012c289029a001400f88d7045a05bc87b401d829a17cc00e8113004a23c4060925f06190076006801d08bd008e01f82d7002e00440058007029a007c1cd94910efa42a4112822b1832459446b83430be6008c19482a923b646cc15b82eb032a0082011cde701b6048a00bc953000e001400f839b064e2624099871702d6097c00b90a900c1005e21c81568023053400f833b067e0ddc5448989006208bc118804a8017036c0088007003e00ac13b923f04960b5c4a9803f000a0e6c33880172152008c005832713121c5c12f8263080a0b62005c0652152001c91f800b003e0e6c1a188d7020e523437385f30512062c02d8068804701948548007003e09dc91f8d75113e32248f083392656008a00bc00705ae00fc0a6801703ea1274010401792a600560038005003e0e6c02f8019088e0162008c007003e00ac13b923f002e0b5c4a9803f18321af406d80151912004200ac007247e0aac00b80db041601bc35e8c19002a254c0a6801f04920ce41a481dd0a1a10442478d75002300a4008402b803e00fc16b8031032e001c00a802f0cb210444fb839b01b600dc01588d6806f001c00582fd003e00fc16b8031032e005c00a814d0d7a1c042f085251e9e05d2018c953003e0e6c193898902661c5c0b580a5201a31ec7ad402f803e27dc005801505ae254c01f800707361a4c696802f26ca00c419389890e2e05ac93a8023086a075438d4031832e09041a081dd05f200ae105802a805f3064062853122e20992015c2ab029a17cc2a74007800e064401b80068023007c1cd805e800f0044002802b005e00b400390a924220b32003c011006200fc0034031803e24d402e402f803e24d450c402b803e24d450c8011005a100c1fe9185000a3964166802b18321a1421691d9006100ae817843720390046105801080470c9c4c4804a802300ac05b80db007e007c01c918d029a0044116922d0452088c011868b235e52f42828a8900820ff403c804b10d21b92011c2ab029a1a342108d950706008415e83de802300ac01f8039003e0534002839b00220224202924724220b5c4a980230d0e089c11894bd0a0a2a241094023a422461401580b701060aac8ec80db007e00e4419801f126a053434684210c46329c26d804c802300ac011802f00720014008868907fa3ba402381ab027500be692855f0005008e01580b7007e00e400f893500463d3c6bc804e804700b48ec80b701b6007c8c68833126a008c058812b064e0b3c043863e8047036c01182cf2352023c0274023805a007c1938329177e008c0a5402b807e007c01c918d049620cc49a8153005e00941a1810700560bec19382b30552065c033814b0dce01a416b84b7181101a600f839b12a601a403b814880d300b403a83fd0021019e00f8327032e467c096927d23be019c0164029805205840778dfc80cf000c00886a508061a2c9d5402b81b6007c1cd802b1312) (q (ReplayFast.packedGroup 6 0x22000c0db00020dc40018165001a00440078319151a5294009800b000d004e0fe94e6801f0064001805d001e3cf4008838f0001004600c80110cd60002006c001001a19ac00c8011801e011c001800b1c19003602e8001001a0e3c00c800f0006002c7018043008a3a448b28ece801f00040b284f4801b00fc02e800106e2000c005847f06320a24462800d2956528c179882f2706011c63290f6801b0004001847f151a166418c88c50512059400583cd0d8607fc006800f131e0144a099430801f002c4aa8050801b00fc1b8809500524ab2001c003001a036c090400d82ca0002001c00102ca01ac016844f00d60034159800106324e7c0018397004246040058001071e019a006c06b005a0004227939f22e2003c006803c801f00fc035802d0002113c9cf91710016003c008834b11c219ac1439539292e08ac0254011807e000c1cb801f242e004c35192ee801f4e7c8b88001001b1f24143800c801702242278001001e02240088017072e002c23f82d70005002e00a8001001e0d1400c8165001614a48c2801a802f005400c8001001e0d140b2800b230a005c294801b802a17448384017807e00440c8800f000211fc001801f259a485c18d85670d464fbc25782c1109e062c442804c802350d40088000801f022416b800e802300ec0b2811e801f0224227803f0002004400983710d36003c00b834b063254dc18d925b0721005e0008011001e004c031927d100a2a32007c03f26e2003a008c1911f9e00fc0088001072e064400183710c2649e431f9371079a180c2c8821505220bcc17c838f00ca068c5c9843f00360162008c44f0111003e01f863f24f20492006c0170007000c00a803f0ca2238a005c0150056219401b400181b60054489800f003200040058023004a00ac01b800d003a0534486804f05120da402d802f115e0042012c015062a23b43ee90871a22012459340238002017a005c0150002006400789130a52008c5828a5f159a2be4087848b074201840aa40018032003c48980010016296c537833114bd002e00a800f000214a400c800b0047008c01b83310061008e355801480170054007800100322c1456680330a260e84187866711d60b5c1d14001802a0064007891300ba00045378a5f0056009c6884001802a00048d281070032003c03589530016009409983b1198e0022005c015000202ec007806b001612444a991a5020e006401a8023041234a41d88b60806b00d402a85fd098d000600a8019001e244c0008a5714de297c200802a803b005401b803312e600e2000c05700020074029815f0046039a000c1ef00d6002c2098409080a0ffc00a801d0046407480b9025109e0b342e8800080af01ac7e7806b00d200748ee805680d330640034027904a23b2007c027001d018616b88ea80bf00cc0248af8804f009c030405d862e0052013c069002a34241ca802700ba0f7423b8315070e1f7c67787a11e1201ac055804500be0e12034c0151a12244c02e806b12a634a453880111aea1a9c3554055829a3f02014c11d2729001e0148006800b001c002805480cf00140934061800a136400340238046001a02fc0cd000d005e002801680bb001425f800680b7001435440599272001a02bca47000d014ea3a800680a34d7c003404f9042001a026c0051735012e48c80068093116c003404780fa001a022c0eb000d010e0778006807300145774037800a2d62019c005160100c60028ad8805f0014555402b800a29aa013c005050100560028015007e2d5a012c13307e6002200ac007007e114c5994007800a09344e38031002a009c0038395005626e40198005139e274c2008018800f00144e78031005626e41338027002a009418a8477099a0de4003402b802a342401880270e8e00fc1be8025138e274c01980190926219419889a5137a053411c4025805e113c4dd8367004a274a00ac005005600fc4e8803f00620b5c4e580371372113c1be801513aa12c418a89d30faa050a01bc005139e099c1a889d10d662752018c031138100ce002844f089500c601f89d10062272c017844f02ca00644d2886513a634241a28053137100c616b802f800a00ae22589c6800f0b5c0034027807e2742012c3150cfd006e1bb801a800700fc0014023800a1102010c0051301004e01f8012803f00fc190401d800a0a1200dc69b02b1005e01f8482802b27041b489d4802300145ad400f800a0932006c0051645002e01f84dc80071c5c00580d90006272c575830920b20e3c81980ed01e603c47928e8518363b32001c717001603640948af502ca04a452e8003068a1a9c020844f0032145408680270656201a001c1650252297453e8af310ca518400c8acb08e6000c002814e80072eb4001897c801704cc0044007826601fc4e54005803e0e6c003801b06e600140058699119a07543e489452a3e259405680b3047e230426f821b05ae091c15a82a700a21c5c021400b80d6001c00d800d003e0dcc01f8005276e036c0b2839b107a04cc38b800f00ee02248548841019205b45d2818f115a25fca82805705f60c9414b800b13720b5453e832d06ba3d7c0249185229600ca005c0070036003c0b288410015003e003801b001a007c06d8165001e00f4a1b92a3002e0a7c4d1400f801a00fc0088325000e006c00f839b0e2e) (ReplayFast.packedGroup 0 0x2010416b8133000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31843 : (runProg 6 (evenMask 217) (s31843,get4 s31843 0) p31843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h40 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R (R Z7629 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1137,(R (R Z4830 u72 72) u103 103),Z1137,Z1137⟩,⟨Z1854,Z5742,Z1854,Z1854⟩,⟨Z2731,Z6751,Z2731,Z2731⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1251 u72 72),Z5139,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2156,(R (R Z6028 u64 64) u128 128),Z2156,Z2156⟩,⟨(R u40 Z2856 40),(R (R Z6877 u64 64) u128 128),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4250 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1419 12),(R (R Z5264 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2323 109),Z6242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z7108,Z3031,Z3031⟩⟩,⟨⟨Z908,(R Z4636 u103 103),Z908,Z908⟩,⟨(R Z1628 u64 64),(R Z5486 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2527 49),Z6516,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3331,Z7386,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7674,(R u65 Z30 65)⟩,⟨Z1172,(R Z4856 u72 72),Z1172,Z1172⟩,⟨Z1960,(R Z5795 u103 103),Z1960,Z1960⟩,⟨Z2771,Z6793,Z2771,Z2771⟩⟩,⟨⟨Z261,(R Z4036 u72 72),Z261,Z261⟩,⟨Z1328,(R (R Z5213 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4414,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5280 u15 15) u79 79),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),Z6360,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3056,(R (R Z7166 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R Z984 u84 84),Z4728,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5563 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6578,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,Z7501,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7701,(R u65 Z66 65)⟩,⟨Z1196,(R (R Z4880 u72 72) u103 103),Z1196,Z1196⟩,⟨(R u40 Z2031 40),Z5852,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2787,Z6814,Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4194 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1358 u94 94),(R (R Z5230 u15 15) u79 79),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨Z2978,(R (R Z6991 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4496,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6412,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7259,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z4773 u15 15) u72 72) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1762,Z5608,Z1762,Z1762⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3533,Z7526,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R (R Z7758 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u20 Z1213 20),(R (R Z5063 u15 15) u79 79),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u40 Z2049 40),Z5982,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2828,Z6834,Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4227 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1394,(R (R Z5247 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6178,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2996,(R (R Z7067 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z712 80),Z4580,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1510 29),(R (R Z5312 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6460,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R (R Z7342 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1095,(R Z4806 u72 72),Z1095,Z1095⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨Z2666,Z6725,Z2666,Z2666⟩,⟨Z3617,Z7569,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7638,(R u1 Z18 1)⟩,⟨(R Z1145 u94 94),(R Z4838 u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u108 Z1864 108),(R Z5753 u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2748,Z6758,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z3992 u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z5150,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2160 u44 44),Z6036,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2873,Z6890,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z460 12),Z4322,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1423 12),(R (R Z5268 u15 15) u79 79),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2328 109),Z6258,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3037,(R (R Z7117 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R Z931 u84 84),Z4656,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5524 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,(R (R Z7394 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3771,Z7679,Z35⟩,⟨Z1179,(R Z4861 u72 72),Z1179,Z1179⟩,⟨(R Z1971 u104 104),(R Z5823 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,Z6800,Z2775,Z2775⟩⟩,⟨⟨Z269,Z4132,Z269,Z269⟩,⟨Z1336,(R (R Z5217 u15 15) u79 79),Z1336,Z1336⟩,⟨(R Z2212 u44 44),Z6092,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2947,(R (R Z6958 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u12 Z522 12),Z4430,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5284 u15 15) u79 79),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2362 109),Z6368,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7204,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u20 Z991 20),(R Z4756 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1733,Z5576,Z1733,Z1733⟩,⟨(R u49 Z2586 49),Z6588,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3455,Z7508,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,Z7719,(R u65 Z70 65)⟩,⟨Z1200,(R Z4887 u72 72),Z1200,Z1200⟩,⟨(R u40 Z2035 40),Z5869,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2796,Z6818,Z2796,Z2796⟩⟩,⟨⟨Z300,(R (R Z4206 u15 15) u79 79),Z300,Z300⟩,⟨Z1369,(R (R Z5234 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u108 Z2271 108),Z6134,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2984,Z7025,Z2984,Z2984⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4518,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R (R Z5300 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6428,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7291 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z1007 20),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1787,Z5621,Z1787,Z1787⟩,⟨Z2628,Z6696,Z2628,Z2628⟩,⟨Z3542,Z7534,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R (R Z7790 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1217,(R (R Z5067 u15 15) u79 79),Z1217,Z1217⟩,⟨(R u40 Z2053 40),Z5990,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2836 u103 103),Z6839,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4234 u15 15) u79 79),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1401,(R (R Z5251 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u45 Z2305 45),Z6188,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3005,Z7086,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4592 u103 103),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1557 29),Z5427,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z6478,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,Z7348,Z3237,Z3237⟩⟩,⟨⟨Z1117,(R Z4814 u72 72),Z1117,Z1117⟩,⟨(R u40 Z1824 40),(R Z5686 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2676 u84 84),(R (R Z6730 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3632,Z7575,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7643,(R u65 Z22 65)⟩,⟨Z1154,(R Z4845 u72 72),Z1154,Z1154⟩,⟨(R Z1920 u103 103),(R Z5764 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2755,Z6767,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),(R Z4010 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5175,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R Z2889 u104 104),Z6906,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z478,Z4354,Z478,Z478⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z5272 u15 15) u79 79),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2334 45),Z6278,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,Z7124,Z3044,Z3044⟩⟩,⟨⟨Z936,Z4676,Z936,Z936⟩,⟨(R (R Z1654 u94 94) u128 128),Z5538,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2553 113),Z6548,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,Z7489,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R (R Z7686 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1183,(R (R Z4868 u72 72) u103 103),Z1183,Z1183⟩,⟨Z1975,(R Z5828 u103 103),Z1975,Z1975⟩,⟨Z2779,Z6804,Z2779,Z2779⟩⟩,⟨⟨Z282,Z4152,Z282,Z282⟩,⟨Z1343,(R (R Z5221 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u108 Z2219 108),Z6102,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2962,Z6976,Z2962,Z2962⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4444,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6392,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3086 108),Z7227,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u20 Z995 20),(R Z4761 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1749,Z5585,Z1749,Z1749⟩,⟨(R u49 Z2591 49),Z6658,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,Z7513,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3856,(R (R Z7726 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1204,(R Z4901 u72 72),Z1204,Z1204⟩,⟨(R u40 Z2039 40),Z5958,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2804,Z6824,Z2804,Z2804⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4215 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1381,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1381,Z1381⟩,⟨(R u108 Z2279 108),Z6152,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2988,Z7047,Z2988,Z2988⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4544,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5304 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z6442,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3181 u64 64),Z7314,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1042,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1042,Z1042⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨(R u20 Z2646 20),(R (R Z6710 u64 64) u128 128),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R (R Z7841 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1221,(R (R Z5072 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6850,Z2840,Z2840⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4238 u15 15) u79 79),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1408,(R (R Z5255 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6210,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,Z7095,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4605,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5460,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3260 u128 128),(R (R Z7352 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1122,(R (R Z4818 u72 72) u103 103),Z1122,Z1122⟩,⟨(R u40 Z1831 40),Z5704,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2680 u84 84),Z6736,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3639,Z7582,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7654,(R u65 Z26 65)⟩,⟨Z1167,(R Z4849 u72 72),Z1167,Z1167⟩,⟨(R u40 Z1940 40),Z5787,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2764,Z6773,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),(R Z4024 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,(R (R Z5209 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u108 Z2178 108),Z6060,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u49 Z2895 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,Z4388,Z503,Z503⟩,⟨Z1440,(R (R Z5276 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z6352,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3049,Z7158,Z3049,Z3049⟩⟩,⟨⟨Z980,Z4704,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5555,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3394,Z7496,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,Z7692,(R u65 Z62 65)⟩,⟨Z1192,(R Z4875 u72 72),Z1192,Z1192⟩,⟨(R u40 Z1984 40),(R Z5837 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2783,Z6808,Z2783,Z2783⟩⟩,⟨⟨Z292,Z4164,Z292,Z292⟩,⟨Z1353,(R (R Z5226 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u108 Z2224 108),Z6118,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2970,Z6983,Z2970,Z2970⟩⟩,⟨⟨(R u12 Z567 12),Z4460,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1489 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6402,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,Z7238,Z3093,Z3093⟩⟩,⟨⟨(R u20 Z999 20),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1756,Z5599,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3509,Z7519,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R (R Z7732 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1209,(R (R Z5059 u15 15) u79 79),Z1209,Z1209⟩,⟨(R u40 Z2045 40),Z5974,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2817,(R (R Z6828 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z4222 u15 15) u79 79) u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1390,(R (R Z5243 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6164,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2992,Z7057,Z2992,Z2992⟩⟩,⟨⟨(R Z694 u16 16),(R Z4558 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5308 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6452,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7331 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4802 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),Z5657,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2659,Z6718,Z2659,Z2659⟩,⟨Z3613,(R (R Z7560 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3885,(R (R Z7851 u64 64) u128 128),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1236,(R Z5107 u103 103),Z1236,Z1236⟩,⟨(R u109 Z2128 109),Z6016,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2846 40),Z6871,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4243 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R (R Z5259 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,Z7103,Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6498,Z2522,Z2522⟩,⟨Z3318,Z7364,Z3318,Z3318⟩⟩,⟨⟨Z1128,(R Z4824 u72 72),Z1128,Z1128⟩,⟨Z1847,(R Z5731 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z6745,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3649,Z7599,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,Z7633,(R u1 Z4 1)⟩,⟨Z1140,(R Z4831 u72 72),Z1140,Z1140⟩,⟨(R u108 Z1858 108),Z5747,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2734,Z6753,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5141,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2157 u44 44),Z6030,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u40 Z2859 40),(R (R Z6880 u64 64) u128 128),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4251 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1420,(R (R Z5265 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u109 Z2324 109),Z6246,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,Z7109,Z3032,Z3032⟩⟩,⟨⟨Z926,(R Z4640 u103 103),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5493,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6518,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3333,(R (R Z7387 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7676,(R u65 Z31 65)⟩,⟨Z1175,(R Z4857 u72 72),Z1175,Z1175⟩,⟨Z1967,Z5807,Z1967,Z1967⟩,⟨Z2772,Z6794,Z2772,Z2772⟩⟩,⟨⟨Z262,(R Z4042 u72 72),Z262,Z262⟩,⟨Z1330,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1330,Z1330⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6953,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4418,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1462 u76 76),(R (R Z5281 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2359 109),Z6362,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3061,(R (R Z7169 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z985 u84 84),Z4732,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3451,Z7502,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,Z7703,(R u65 Z67 65)⟩,⟨Z1197,(R (R Z4881 u72 72) u103 103),Z1197,Z1197⟩,⟨(R u40 Z2032 40),Z5853,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2789,Z6815,Z2789,Z2789⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4198 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1359 u94 94),(R (R Z5231 u15 15) u79 79),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2241,Z6128,Z2241,Z2241⟩,⟨Z2979,(R (R Z7000 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4502,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6414,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7278,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1763,(R Z5609 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,Z7527,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R (R Z7762 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u20 Z1214 20),(R (R Z5064 u15 15) u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u40 Z2050 40),Z5984,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2831,Z6835,Z2831,Z2831⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4230 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1395,(R (R Z5248 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,Z7082,Z2997,Z2997⟩⟩,⟨⟨(R Z722 u94 94),Z4584,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3233 u64 64),Z7343,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1107,(R Z4809 u72 72),Z1107,Z1107⟩,⟨(R u40 Z1819 40),Z5669,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2668,Z6726,Z2668,Z2668⟩,⟨Z3618,Z7572,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7639,(R u65 Z19 65)⟩,⟨(R Z1146 u94 94),(R Z4840 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1867 u104 104),Z5754,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2749,Z6761,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z3994 u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z5161,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2162 u44 44),Z6038,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2879,Z6895,Z2879,Z2879⟩⟩,⟨⟨(R u12 Z471 12),Z4326,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2330 45),Z6270,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3038,Z7118,Z3038,Z3038⟩⟩,⟨⟨(R Z932 u84 84),Z4664,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1638 80),Z5531,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,Z7395,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R (R Z7681 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1180,(R Z4863 u72 72),Z1180,Z1180⟩,⟨(R Z1972 u104 104),(R Z5824 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,Z6801,Z2776,Z2776⟩⟩,⟨⟨Z270,Z4134,Z270,Z270⟩,⟨Z1337,(R (R Z5218 u15 15) u79 79),Z1337,Z1337⟩,⟨(R Z2213 u44 44),Z6096,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2952,Z6959,Z2952,Z2952⟩⟩,⟨⟨Z554,Z4432,Z554,Z554⟩,⟨(R u29 Z1468 29),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6378,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7206,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u20 Z992 20),(R Z4757 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1734,Z5577,Z1734,Z1734⟩,⟨(R u49 Z2587 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3456,Z7509,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R (R Z7722 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1201,(R Z4898 u72 72),Z1201,Z1201⟩,⟨(R u40 Z2036 40),Z5870,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2797,Z6819,Z2797,Z2797⟩⟩,⟨⟨Z303,(R (R Z4207 u15 15) u79 79),Z303,Z303⟩,⟨Z1370,(R (R Z5235 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u108 Z2273 108),Z6136,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2985,(R (R Z7026 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4522 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z6432,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7309,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z1008 20),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1788,(R Z5628 u103 103),Z1788,Z1788⟩,⟨(R u20 Z2643 20),(R (R Z6700 u64 64) u128 128),(R u20 Z2643 20),(R u20 Z2643 20)⟩,⟨Z3547,Z7535,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,Z7833,(R u65 Z126 65)⟩,⟨(R u20 Z1218 20),(R (R Z5069 u15 15) u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u40 Z2055 40),Z5992,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2837 u103 103),Z6842,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4235 u15 15) u79 79),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1403,(R (R Z5252 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z6190,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3006,Z7089,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4593,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z5445,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6480,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3255,Z7349,Z3255,Z3255⟩⟩,⟨⟨Z1118,(R Z4815 u72 72),Z1118,Z1118⟩,⟨(R u40 Z1825 40),Z5694,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2677 u84 84),Z6732,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3633,Z7576,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7646,(R u65 Z23 65)⟩,⟨Z1155,(R Z4846 u72 72),Z1155,Z1155⟩,⟨Z1924,(R Z5767 u103 103),Z1924,Z1924⟩,⟨Z2757,Z6768,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),(R Z4012 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5177,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2174 108),Z6054,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z491,Z4374,Z491,Z491⟩,⟨(R u20 Z1431 20),(R (R Z5273 u15 15) u79 79),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2335 45),(R (R Z6290 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3046,Z7126,Z3046,Z3046⟩⟩,⟨⟨(R u20 Z941 20),Z4684,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1659,Z5542,Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R (R Z7687 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1184,(R Z4869 u72 72),Z1184,Z1184⟩,⟨(R Z1976 u104 104),(R Z5832 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2780,(R (R Z6805 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z283,Z4156,Z283,Z283⟩,⟨Z1347,(R (R Z5223 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u108 Z2220 108),Z6105,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2963,Z6978,Z2963,Z2963⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4448,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),(R (R (R Z5289 u15 15) u79 79) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2384 45),Z6394,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3087,Z7232,Z3087,Z3087⟩⟩,⟨⟨(R u20 Z996 20),(R Z4765 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,Z7728,(R u1 Z91 1)⟩,⟨(R u20 Z1206 20),(R Z4902 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u40 Z2040 40),Z5960,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2807,Z6825,Z2807,Z2807⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z4216 u15 15) u79 79),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1382,(R (R Z5240 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u108 Z2280 108),Z6154,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2989,Z7050,Z2989,Z2989⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u29 Z1503 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2499 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3182 u64 64),Z7318,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1801,Z5654,Z1801,Z1801⟩,⟨(R u20 Z2647 20),(R (R Z6712 u64 64) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3575,Z7554,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R (R Z7842 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1225,Z5090,Z1225,Z1225⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,(R (R Z6855 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4239 u15 15) u79 79),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1409,(R (R Z5256 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z6212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3016,Z7096,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5461,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3261 u128 128),Z7353,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1124,(R Z4819 u72 72),Z1124,Z1124⟩,⟨Z1834,(R Z5717 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6737,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,Z7655,(R u65 Z27 65)⟩,⟨Z1169,(R (R Z4851 u72 72) u103 103),Z1169,Z1169⟩,⟨Z1943,(R Z5791 u103 103),Z1943,Z1943⟩,⟨Z2768,Z6774,Z2768,Z2768⟩⟩,⟨⟨Z244,(R Z4030 u72 72),Z244,Z244⟩,⟨Z1322,(R (R Z5210 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z6947,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,(R Z4390 u103 103),Z504,Z504⟩,⟨Z1443,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1443,Z1443⟩,⟨(R u45 Z2339 45),Z6354,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3050,Z7160,Z3050,Z3050⟩⟩,⟨⟨Z981,Z4710,Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3397,Z7498,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R (R Z7696 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1193,(R (R Z4876 u72 72) u103 103),Z1193,Z1193⟩,⟨(R u40 Z1986 40),Z5847,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2784,Z6809,Z2784,Z2784⟩⟩,⟨⟨Z293,Z4174,Z293,Z293⟩,⟨(R Z1354 u94 94),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2225 108),Z6120,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2973,Z6986,Z2973,Z2973⟩⟩,⟨⟨(R u12 Z568 12),Z4468,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1490 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),Z6404,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u108 Z3094 108),Z7245,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u20 Z1000 20),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨(R u113 Z2612 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3527,(R (R Z7521 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,Z7735,(R u1 Z101 1)⟩,⟨Z1210,(R (R Z5060 u15 15) u79 79),Z1210,Z1210⟩,⟨(R u40 Z2046 40),Z5976,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2818,Z6829,Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z4223 u15 15) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1391,(R (R Z5244 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6166 u64 64) u128 128),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2993,Z7059,Z2993,Z2993⟩⟩,⟨⟨(R Z695 u16 16),(R Z4560 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5309 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6454,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7332,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4803 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),Z5658,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,Z6719,Z2660,Z2660⟩,⟨Z3614,(R (R Z7565 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3886,(R (R Z7852 u64 64) u128 128),(R u20 Z157 20)⟩,⟨Z1242,Z5117,Z1242,Z1242⟩,⟨Z2133,Z6020,Z2133,Z2133⟩,⟨(R u40 Z2850 40),(R (R Z6873 u64 64) u128 128),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4246 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,Z7105,Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5465 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6500,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z7368,Z3319,Z3319⟩⟩,⟨⟨Z1131,(R Z4825 u72 72),Z1131,Z1131⟩,⟨Z1848,Z5735,Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6746,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3651,Z7601,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z7634,(R u1 Z6 1)⟩,⟨(R Z1142 u94 94),(R Z4835 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u108 Z1859 108),Z5750,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2742,Z6754,Z2742,Z2742⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z3984 u15 15) u72 72) u79 79),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5146,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2158 u44 44),Z6032,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2867,(R (R Z6883 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z455,Z4314,Z455,Z455⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5266 u15 15) u79 79),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2325 109),Z6248,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3034,Z7112,Z3034,Z3034⟩⟩,⟨⟨Z927,(R Z4644 u103 103),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),Z5499,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R (R Z7391 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R (R Z7677 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1177,(R Z4859 u72 72),Z1177,Z1177⟩,⟨Z1968,Z5812,Z1968,Z1968⟩,⟨Z2773,Z6795,Z2773,Z2773⟩⟩,⟨⟨Z263,(R (R Z4123 u15 15) u79 79),Z263,Z263⟩,⟨Z1333,(R (R Z5215 u15 15) u79 79),Z1333,Z1333⟩,⟨(R Z2210 u44 44),Z6084,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2942,Z6954,Z2942,Z2942⟩⟩,⟨⟨(R Z511 u76 76),Z4422,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5282 u15 15) u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2360 109),Z6364,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,(R (R Z7172 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4751 u15 15) u72 72) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6584,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3452,Z7506,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R (R Z7704 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1198,(R (R Z4882 u72 72) u103 103),Z1198,Z1198⟩,⟨(R u40 Z2033 40),Z5857,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2792,Z6816,Z2792,Z2792⟩⟩,⟨⟨Z298,(R (R Z4199 u15 15) u79 79),Z298,Z298⟩,⟨Z1360,(R (R Z5232 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u108 Z2269 108),Z6130,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2982,Z7003,Z2982,Z2982⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4510,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1495 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6416,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7282 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3538,(R (R Z7530 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,Z7783,(R u65 Z117 65)⟩,⟨Z1215,(R (R (R Z5065 u15 15) u79 79) u103 103),Z1215,Z1215⟩,⟨(R u40 Z2051 40),Z5986,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R Z2834 u103 103),Z6837,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z354,(R (R Z4231 u15 15) u79 79),Z354,Z354⟩,⟨Z1396,(R (R Z5249 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z6182,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2998,Z7083,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z819 80),Z4588,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),(R Z5423 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),Z7344,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1111,(R Z4811 u72 72),Z1111,Z1111⟩,⟨Z1821,Z5671,Z1821,Z1821⟩,⟨Z2671,Z6727,Z2671,Z2671⟩,⟨Z3619,Z7573,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7641,(R u65 Z20 65)⟩,⟨(R Z1147 u94 94),(R (R Z4841 u72 72) u103 103),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1905 109),Z5757,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R (R Z6763 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),(R Z3998 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z5172,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2164 108),Z6046,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6900 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z472 12),Z4330,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5270 u15 15) u79 79),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2332 45),Z6272,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,Z7119,Z3042,Z3042⟩⟩,⟨⟨(R Z933 u84 84),Z4668,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1640 80),Z5532,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2551 113),Z6534,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R (R Z7396 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7683,(R u1 Z38 1)⟩,⟨Z1181,(R Z4864 u72 72),Z1181,Z1181⟩,⟨(R Z1973 u104 104),(R Z5825 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2777,Z6802,Z2777,Z2777⟩⟩,⟨⟨Z273,Z4138,Z273,Z273⟩,⟨Z1341,(R (R Z5219 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u108 Z2217 108),(R (R Z6098 u64 64) u128 128),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2958,Z6966,Z2958,Z2958⟩⟩,⟨⟨Z558,Z4434,Z558,Z558⟩,⟨(R u29 Z1469 29),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),Z6386,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3080,Z7209,Z3080,Z3080⟩⟩,⟨⟨(R u20 Z993 20),(R Z4758 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1735,Z5578,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,(R (R Z7511 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3850,Z7723,Z88⟩,⟨(R u20 Z1202 20),(R Z4899 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u40 Z2037 40),Z5954,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2802,Z6820,Z2802,Z2802⟩⟩,⟨⟨Z310,(R (R Z4210 u15 15) u79 79),Z310,Z310⟩,⟨Z1375,(R (R Z5236 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u108 Z2274 108),Z6146,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2986,(R (R Z7036 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4538,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5302 u15 15) u79 79),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2491 49),Z6434,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3158,Z7310,Z3158,Z3158⟩⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1789,Z5632,Z1789,Z1789⟩,⟨(R u20 Z2644 20),(R (R Z6706 u64 64) u128 128),(R u20 Z2644 20),(R u20 Z2644 20)⟩,⟨Z3564,Z7537,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R (R Z7836 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u20 Z1219 20),(R (R Z5070 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u40 Z2056 40),Z5994,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R Z2838 u103 103),Z6843,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4236 u15 15) u79 79),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1404,(R (R Z5253 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6192,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3009,Z7091,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4596,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1566 29),(R Z5456 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6484,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3258 u128 128),Z7350,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1119,(R Z4816 u72 72),Z1119,Z1119⟩,⟨Z1828,Z5699,Z1828,Z1828⟩,⟨(R Z2678 u84 84),Z6734,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3635,(R (R Z7577 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,Z7647,(R u65 Z24 65)⟩,⟨Z1158,(R Z4847 u72 72),Z1158,Z1158⟩,⟨(R u40 Z1936 40),Z5776,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2762,Z6769,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),(R Z4016 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5183,Z1304,Z1304⟩,⟨(R u108 Z2176 108),Z6056,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z2891 u104 104) u128 128),Z6921,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z492,Z4378,Z492,Z492⟩,⟨(R u12 Z1432 12),(R (R Z5274 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2336 45),(R (R Z6292 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3047,(R (R Z7127 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z962,Z4688,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5543 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6554,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,Z7492,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z7688,(R u1 Z44 1)⟩,⟨Z1186,(R Z4872 u72 72),Z1186,Z1186⟩,⟨(R u40 Z1978 40),(R Z5834 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2781,Z6806,Z2781,Z2781⟩⟩,⟨⟨Z290,(R Z4160 u103 103),Z290,Z290⟩,⟨Z1348,(R (R Z5224 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u108 Z2222 108),Z6108,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2965,(R (R Z6981 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z4452,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u108 Z3088 108),Z7235,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u20 Z997 20),(R Z4766 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1751,Z5595,Z1751,Z1751⟩,⟨(R u113 Z2603 113),Z6662,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,Z7517,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R (R Z7729 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u20 Z1207 20),(R Z4903 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 Z2043 40),Z5962,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2810,Z6826,Z2810,Z2810⟩⟩,⟨⟨Z323,(R (R Z4218 u15 15) u79 79),Z323,Z323⟩,⟨Z1383,(R (R Z5241 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u108 Z2282 108),Z6156,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2990,Z7055,Z2990,Z2990⟩⟩,⟨⟨(R Z692 u16 16),Z4548,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2500 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3183,(R (R Z7319 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,(R Z5655 u103 103),Z1811,Z1811⟩,⟨(R u20 Z2648 20),Z6713,(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3579,Z7555,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3883,(R (R Z7848 u64 64) u128 128),Z139⟩,⟨Z1229,Z5092,Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z6012,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u40 Z2843 40),Z6869,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4241 u15 15) u79 79),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1410,(R (R Z5257 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z6216,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z7098,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4610,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5462,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z6494,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,Z7356,Z3263,Z3263⟩⟩,⟨⟨Z1125,(R Z4822 u72 72),Z1125,Z1125⟩,⟨(R u40 Z1837 40),(R Z5728 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2708 113),Z6742,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3644,Z7584,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R (R Z7659 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1170,(R Z4852 u72 72),Z1170,Z1170⟩,⟨Z1956,(R Z5792 u103 103),Z1956,Z1956⟩,⟨Z2769,Z6777,Z2769,Z2769⟩⟩,⟨⟨Z247,(R Z4032 u72 72),Z247,Z247⟩,⟨Z1323,(R (R Z5211 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2182,Z6064,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z6948,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4392 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1446,(R (R Z5278 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u109 Z2356 109),Z6356,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,Z7161,Z3052,Z3052⟩⟩,⟨⟨Z982,Z4714,Z982,Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R (R Z6566 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3432,Z7499,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7699,(R u65 Z64 65)⟩,⟨Z1194,(R (R Z4877 u72 72) u103 103),Z1194,Z1194⟩,⟨(R u40 Z1987 40),Z5848,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2785,Z6812,Z2785,Z2785⟩⟩,⟨⟨(R Z294 u72 72),Z4182,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1355 u94 94),(R (R Z5228 u15 15) u79 79),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨Z2975,Z6987,Z2975,Z2975⟩⟩,⟨⟨(R u12 Z573 12),Z4470,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1491 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6406,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u108 Z3098 108),(R (R Z7247 u64 64) u128 128),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1760,Z5605,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3528,Z7522,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R (R Z7740 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1211,(R (R Z5061 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u40 Z2047 40),Z5978,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2820,Z6830,Z2820,Z2820⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4224 u15 15) u79 79) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1392,(R (R Z5245 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u108 (R Z2292 u76 76) 108),(R (R Z6168 u64 64) u128 128),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2994,Z7062,Z2994,Z2994⟩⟩,⟨⟨Z696,Z4572,Z696,Z696⟩,⟨(R u29 Z1508 29),(R (R Z5310 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6456,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7337,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4804 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5660,Z1815,Z1815⟩,⟨Z2662,Z6720,Z2662,Z2662⟩,⟨Z3615,Z7567,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z3978 u72 72),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5121,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u40 Z2852 40),Z6874,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4247 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R (R Z5261 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2321 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3029,(R (R Z7106 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z883,(R Z4628 u103 103),Z883,Z883⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6510,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7369 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨Z1133,(R Z4826 u72 72),Z1133,Z1133⟩,⟨(R u108 Z1852 108),Z5736,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2720 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3689,Z7618,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,Z7637,(R u1 Z8 1)⟩,⟨(R Z1143 u94 94),(R Z4836 u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1860,Z5751,Z1860,Z1860⟩,⟨Z2743,Z6755,Z2743,Z2743⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3990 u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z5148,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),Z6034,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2870,Z6888,Z2870,Z2870⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨(R u20 Z1422 20),(R (R Z5267 u15 15) u79 79),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2326 109),Z6250,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3035,Z7114,Z3035,Z3035⟩⟩,⟨⟨(R Z930 u84 84),Z4652,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5506,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,Z7393,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,Z7678,(R u65 Z34 65)⟩,⟨Z1178,(R (R Z4860 u72 72) u103 103),Z1178,Z1178⟩,⟨Z1969,(R Z5822 u103 103),Z1969,Z1969⟩,⟨Z2774,Z6797,Z2774,Z2774⟩⟩,⟨⟨Z267,(R (R Z4124 u15 15) u79 79),Z267,Z267⟩,⟨Z1335,(R (R Z5216 u15 15) u79 79),Z1335,Z1335⟩,⟨(R Z2211 u44 44),Z6086,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2946,Z6955,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4426,Z512,Z512⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5283 u15 15) u79 79),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2361 109),Z6366,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u20 Z990 20),(R Z4755 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1723,Z5573,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z6586,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,Z7507,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3845,Z7718,(R u65 Z69 65)⟩,⟨Z1199,(R Z4886 u72 72),Z1199,Z1199⟩,⟨(R u40 Z2034 40),Z5859,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2795,(R (R Z6817 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4202 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1368,(R (R Z5233 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u108 Z2270 108),Z6132,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2983,Z7022,Z2983,Z2983⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4516,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6426,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7289 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z1006 20),(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1770,Z5612,Z1770,Z1770⟩,⟨Z2626,Z6692,Z2626,Z2626⟩,⟨Z3540,Z7533,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R (R Z7786 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1216,(R (R Z5066 u15 15) u79 79),Z1216,Z1216⟩,⟨(R u40 Z2052 40),Z5988,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2835,(R (R Z6838 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z356,(R (R Z4232 u15 15) u79 79),Z356,Z356⟩,⟨Z1400,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1400,Z1400⟩,⟨(R u45 Z2302 45),Z6186,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4589 u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6476,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),Z7347,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1116,(R Z4813 u72 72),Z1116,Z1116⟩,⟨Z1822,(R Z5684 u103 103),Z1822,Z1822⟩,⟨Z2675,Z6728,Z2675,Z2675⟩,⟨Z3620,Z7574,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R (R Z7642 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1148,(R Z4842 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z5761 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6765,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),(R Z4006 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5174,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2165 108),Z6050,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2888 u128 128),Z6901,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z475 12),Z4348,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1429 12),(R (R Z5271 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2333 45),Z6276,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3043,Z7122,Z3043,Z3043⟩⟩,⟨⟨Z934,Z4672,Z934,Z934⟩,⟨(R u80 Z1649 80),(R Z5534 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2552 113),Z6546,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3380,(R (R Z7397 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R (R Z7684 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1182,(R Z4866 u72 72),Z1182,Z1182⟩,⟨(R Z1974 u104 104),(R Z5827 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2778,Z6803,Z2778,Z2778⟩⟩,⟨⟨Z281,Z4146,Z281,Z281⟩,⟨Z1342,(R (R Z5220 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u108 Z2218 108),(R (R Z6100 u64 64) u128 128),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2959,Z6971,Z2959,Z2959⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4442,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),Z6388,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3082,Z7216,Z3082,Z3082⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4760 u72 72) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,Z5581,Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3489,Z7512,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,Z7724,(R u1 Z89 1)⟩,⟨Z1203,(R Z4900 u72 72),Z1203,Z1203⟩,⟨(R u40 Z2038 40),Z5956,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2803,Z6823,Z2803,Z2803⟩⟩,⟨⟨Z316,(R (R Z4211 u15 15) u79 79),Z316,Z316⟩,⟨Z1380,(R (R Z5237 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u108 Z2276 108),Z6148,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2987,Z7042,Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4542,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5303 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z6436,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3180 u64 64),Z7311,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u20 Z1015 20),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1799,Z5637,Z1799,Z1799⟩,⟨Z2645,(R (R Z6708 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3566,(R (R Z7538 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,Z7838,(R u65 Z128 65)⟩,⟨(R u20 Z1220 20),(R (R Z5071 u15 15) u79 79),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u45 Z2084 45),Z5996,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),(R (R Z6847 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4237 u15 15) u79 79),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1407,(R (R Z5254 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,(R (R Z7094 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4604,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),Z5457,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6488,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3259 u128 128),Z7351,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1121,(R Z4817 u72 72),Z1121,Z1121⟩,⟨(R u40 Z1830 40),Z5702,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2679 u84 84),Z6735,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3637,Z7579,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R (R Z7651 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1161,(R Z4848 u72 72),Z1161,Z1161⟩,⟨(R u40 Z1937 40),Z5778,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2763,Z6770,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4020 u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R Z5208 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u108 Z2177 108),Z6058,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2892 u104 104) u128 128),Z6926,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z502,Z4386,Z502,Z502⟩,⟨(R u20 (R u12 Z1433 12) 20),(R (R Z5275 u15 15) u79 79),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u45 Z2337 45),Z6350,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,(R (R Z7144 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z979,Z4700,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6556,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3393,Z7495,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z7691,(R u1 Z45 1)⟩,⟨Z1187,(R Z4874 u72 72),Z1187,Z1187⟩,⟨(R u40 Z1983 40),(R Z5836 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2782,Z6807,Z2782,Z2782⟩⟩,⟨⟨Z291,Z4162,Z291,Z291⟩,⟨Z1349,(R (R Z5225 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u108 Z2223 108),Z6114,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2967,Z6982,Z2967,Z2967⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4454,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1483 29),(R (R (R Z5291 u15 15) u79 79) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2393 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u108 Z3092 108),(R (R Z7237 u64 64) u128 128),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u20 Z998 20),(R Z4767 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1755,Z5598,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6664,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R (R Z7731 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u20 Z1208 20),(R (R Z5058 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 Z2044 40),Z5964,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2815,Z6827,Z2815,Z2815⟩⟩,⟨⟨(R Z325 u15 15),(R (R Z4219 u15 15) u79 79),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1388,(R (R Z5242 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u108 Z2285 108),Z6160,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2991,Z7056,Z2991,Z2991⟩⟩,⟨⟨(R Z693 u16 16),Z4556,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5307 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2502 49),Z6450,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3201,Z7321,Z3201,Z3201⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4799 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),Z5656,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2649,Z6717,Z2649,Z2649⟩,⟨Z3589,(R (R Z7556 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R (R Z7850 u64 64) u128 128),Z141⟩,⟨Z1231,Z5106,Z1231,Z1231⟩,⟨(R u109 Z2122 109),Z6014,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,Z6870,Z2844,Z2844⟩⟩,⟨⟨Z406,(R (R Z4242 u15 15) u79 79),Z406,Z406⟩,⟨Z1411,(R (R Z5258 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z6218,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3023,Z7101,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4612,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5463,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6496,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R (R Z7361 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1127,(R Z4823 u72 72),Z1127,Z1127⟩,⟨(R u108 Z1846 108),(R Z5729 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2713 113),Z6743,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3645,(R (R Z7587 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,Z7673,(R u65 Z29 65)⟩,⟨Z1171,(R Z4855 u72 72),Z1171,Z1171⟩,⟨Z1957,(R Z5793 u103 103),Z1957,Z1957⟩,⟨Z2770,(R (R Z6778 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z255,(R Z4034 u72 72),Z255,Z255⟩,⟨Z1327,(R (R Z5212 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2187,Z6066,Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6949,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4404,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1452,(R (R Z5279 u15 15) u79 79),Z1452,Z1452⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3054,(R (R Z7162 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z983 u84 84),Z4724,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5562 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R Z6568 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3433,(R (R Z7500 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,Z7700,(R u65 Z65 65)⟩,⟨Z1195,(R (R Z4879 u72 72) u103 103),Z1195,Z1195⟩,⟨Z1996,Z5851,Z1996,Z1996⟩,⟨Z2786,Z6813,Z2786,Z2786⟩⟩,⟨⟨(R Z295 u72 72),Z4184,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1356 u94 94),(R (R Z5229 u15 15) u79 79),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2233,Z6124,Z2233,Z2233⟩,⟨Z2976,Z6990,Z2976,Z2976⟩⟩,⟨⟨(R u12 Z579 12),Z4478,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),(R (R Z5295 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6410,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3100 u128 128),Z7248,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u20 Z1002 20),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1761,Z5606,Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3531,Z7525,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,Z7757,(R u1 Z104 1)⟩,⟨(R u20 Z1212 20),(R (R Z5062 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u40 Z2048 40),Z5980,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2822,Z6833,Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4226 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1393,(R (R Z5246 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6170,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2995,Z7066,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z708 80),Z4574,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),(R (R Z5311 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6458,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3209 u94 94),Z7341,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1091,(R (R Z4805 u72 72) u103 103),Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5662,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6721,Z2665,Z2665⟩,⟨Z3616,Z7568,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3980 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5129,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2153,(R (R Z6026 u64 64) u128 128),Z2153,Z2153⟩,⟨Z2853,Z6875,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4248 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1417,(R (R Z5262 u15 15) u79 79),Z1417,Z1417⟩,⟨(R u109 Z2322 109),Z6238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,Z7107,Z3030,Z3030⟩⟩,⟨⟨(R u20 Z894 20),(R Z4633 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1627 u16 16),Z5475,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),Z6512,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3326,Z7383,Z3326,Z3326⟩⟩,⟨⟨Z1134,(R Z4828 u72 72),Z1134,Z1134⟩,⟨(R u108 Z1853 108),Z5740,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2726 113),Z6750,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3690,(R (R Z7622 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31843 ok31843)
