import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841393) (lf 738672807629848598) (lf 57349)) (node (lf 2080612377) (lf 100066497314856) (lf 2080612377) (lf 2080612377)) (node (lf 1613893) (lf 1144052852273938462) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 1130533258775068692) (lf 16980353229) (lf 16980353229))) (node (node (lf 13356032135) (lf 3178785) (lf 8707691956389057855526) (lf 13356032135)) (node (lf 59926403915789) (lf 1080980466318344259) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 11543248940) (lf 15772262603) (lf 15772262603)) (node (lf 7852630117) (lf 1130522266074546232) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 109961363914776) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 1008918473160097856) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057627309) (lf 1153055653616320539) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782161559) (lf 3506559) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 139648446742556) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298262528114529304756) (lf 7231862344203410636812) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335431) (lf 141304291885280) (lf 9076897045045469675542) (lf 1335431)) (node (lf 1351843) (lf 11543273516) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 12080021544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1071941933532561430) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370117) (lf 3506477) (lf 891813886658396216) (lf 110511187370117)) (node (lf 15906218125) (lf 1135039058432458864) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 819750793988456494) (lf 59928820162573) (lf 59928820162573)) (node (lf 843847) (lf 1130534361507938372) (lf 843847) (lf 843847))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 85766202179612) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 1144046255204073536) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735783) (lf 666607517010395144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31337759301641) (lf 1008889885857701912) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 11677319198) (lf 2056363) (lf 2056363)) (node (lf 119311307448473) (lf 1130534357481406472) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204310323415) (lf 7969876222341210996748) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 8781478931584518651940) (lf 4630814725)) (node (lf 1368103) (lf 109962102112320) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1008916274136809512) (lf 44535120453701) (lf 44535120453701)) (node (lf 876645) (lf 90170356006948) (lf 876645) (lf 876645))) (node (node (lf 9887797121270128132100) (lf 3506491) (lf 8707836088069808390212) (lf 9887797121270128132100)) (node (lf 16040452263) (lf 8264843990133075312664) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097415308) (lf 7896026217641687826484) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7583899689) (lf 118757658394704) (lf 7583899689) (lf 7583899689))) (node (node (lf 117108525703317) (lf 3244397) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 94568469331996) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 9298113888429124780108) (lf 65426915254343) (lf 65426915254343)) (node (lf 8657969261) (lf 8707610875103090622472) (lf 8657969261) (lf 8657969261))) (node (node (lf 101715094462601) (lf 954848888547205148) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 117653516058654) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 882790748511567884) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 8781388847497343172622) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3195157) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 31338833174537) (lf 138551552344128) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973352521) (lf 1135030259721961512) (lf 5973352521) (lf 5973352521)) (node (lf 1876131) (lf 972868789379727398) (lf 1876131) (lf 1876131))) (node (node (lf 25840603750411) (lf 3260743) (lf 1108015258624950352) (lf 25840603750411)) (node (lf 12282388627) (lf 8264916047727113371672) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791060552) (lf 139650057355316) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727060930637) (lf 1153059507812696152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836387863) (lf 3342711) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 8265042150715703230492) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415255) (lf 9372026976508780085344) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 8707754990291166740488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 109955994902558) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1135019264605519902) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1130511268139532302) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 738671708118220820) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548869) (lf 70927023743041) (lf 9002749780780306956310) (lf 548869)) (node (lf 6509813785) (lf 123156241842216) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115943860034904130) (lf 1008900880973791272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338135) (lf 738675561106538518) (lf 6510338135) (lf 6510338135))) (node (node (lf 40134926082057) (lf 3195173) (lf 9445615762534310641702) (lf 40134926082057)) (node (lf 11068532865973856059404) (lf 1080987066810892384) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772246155) (lf 9298059827641410191404) (lf 15772246155) (lf 15772246155)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517))) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 14227767360) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167116) (lf 5534653800828964536328) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870386017198226) (lf 878287699444989976) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 123151745089566) (lf 1564861) (lf 1564861)) (node (lf 103971162662587912732344344) (lf 1130494775062216712) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 69826975260727) (lf 8707601870102859120652) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335443) (lf 3162371) (lf 747687703466000420) (lf 1335443)) (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 12214255656) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8657838169) (lf 747687708499165220) (lf 8657838169) (lf 8657838169))) (node (node (lf 1006739467) (lf 3391797) (lf 9003074058645175894072) (lf 1006739467)) (node (lf 1433647) (lf 16912769148) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 1080959575597252654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 1153059506470518852) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508503) (lf 1080949679992324124) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 8855355999663247949896) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194287) (lf 675614716265152520) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410069) (lf 13087473688) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 1080962874132037662) (lf 4362575925) (lf 4362575925)) (node (lf 1008925627905638552) (lf 1153006725885853704) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1144050111280365750) (lf 1152998479011381260) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 116559171977280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 954875276826345512) (lf 48933703852103) (lf 48933703852103)) (node (lf 942183) (lf 1130537657895387172) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3408193) (lf 9076861041537218084932) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 774702701744472088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 1080962874132135988) (lf 16040648847) (lf 16040648847)) (node (lf 1621351947657871400) (lf 130852286480464) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 7379508363183486566428) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 131955086458956) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363565) (lf 7305739390291907379208) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119307280490633) (lf 1080971123422527516) (lf 119307280490633) (lf 119307280490633)) (node (lf 1135011022027194524) (lf 139646432968734) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1827027) (lf 137998105182220) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672658288700) (lf 9002902898769591320590) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617434119) (lf 3211543) (lf 1098968476817162276) (lf 2617434119)) (node (lf 3825541157) (lf 13422362691) (lf 3825541157) (lf 3825541157)) (node (lf 110514274869385) (lf 1144046255204073512) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515))) (node (node (lf 1215997190170861574) (lf 3391821) (lf 9076861052532334362712) (lf 1215997190170861574)) (node (lf 31339638579237) (lf 6715425574329711493144) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078755400) (lf 12214337590) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792233005) (lf 1108015258624950299) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832446984211) (lf 3375485) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638497305) (lf 112160655638556) (lf 31339638497305) (lf 31339638497305)) (node (lf 122609976533143) (lf 138554572243056) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781798484) (lf 1098953083654373384) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 33537050976269) (lf 116553870237726) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 14227767326) (lf 4362575929) (lf 4362575929)) (node (lf 8389369941) (lf 1062934733740933134) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 9076536755975767752724) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889394241) (lf 7231871356900223533078) (lf 77978150488493595035746308)) (node (lf 6510092317) (lf 94568939257900) (lf 6510092317) (lf 6510092317)) (node (lf 97926681115943859833552900) (lf 1008901980485435432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376054815) (lf 1130504671606538262) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 9445795906519405789222) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 15033983072) (lf 11611234445) (lf 11611234445)) (node (lf 59928551710789) (lf 112161729380396) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 3211609) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 131951596797976) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974708232082422267924) (lf 1135024762163740736) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298226494919463764140) (lf 630578719991365640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 83567380332568) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 918828887084204062) (lf 2056381) (lf 2056381)) (node (lf 12691792317210304249880) (lf 1130511267736879112) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 13798732086116386390102) (lf 9445471633052583362572) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 9002758795676143108132) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 107214463828020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 123151745286184) (lf 15503794375) (lf 15503794375)) (node (lf 141302345474265) (lf 828752499644497956) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11476787339) (lf 3178809) (lf 891820483728162884) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 17046683715) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 109962840309806) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 1130522267014070342) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657363) (lf 3309923) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 900805692213231644) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 117661166649416) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040911023) (lf 738665111048454152) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846101) (lf 89620666974236) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 918834384642424862) (lf 4094074925) (lf 4094074925)) (node (lf 761939) (lf 698140415009931276) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 6051207674188580175886) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 8781532974780047196196) (lf 11074183301)) (node (lf 819750800901554310) (lf 131952334995520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1135019264605519912) (lf 48933166964745) (lf 48933166964745)) (node (lf 876611) (lf 828753601303609382) (lf 876611) (lf 876611))) (node (node (lf 11611119757) (lf 3178821) (lf 1062958370958999622) (lf 11611119757)) (node (lf 16107552940) (lf 1008889885857398808) (lf 16107552940) (lf 16107552940)) (node (lf 130856783528078) (lf 8265060178308352278580) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040960235) (lf 140747891277904) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 3195253) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 8264961085922410414108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 8855446078252865290324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753663541484) (lf 9002839845076273135624) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 972861642219094152) (lf 10939072542) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592287) (lf 1080973869248479262) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 1130533258238197772) (lf 1728715) (lf 1728715)) (node (lf 141304224719037) (lf 6051207677487115059220) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 9002983975657512042532) (lf 10134560903)) (node (lf 3154485291) (lf 1008918477656555596) (lf 3154485291) (lf 3154485291)) (node (lf 972888033719779464) (lf 810742495222071340) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990851) (lf 1130538757541249062) (lf 1990851) (lf 1990851))) (node (node (lf 1433743) (lf 3178833) (lf 9076897092324469669996) (lf 1433743)) (node (lf 31339638464533) (lf 100065759117336) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 8265042165009354391606) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091627) (lf 1153051257381847148) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511056563710483300376) (lf 117658213859356) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798002144061571222) (lf 137997836312584) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101521842143284) (lf 9445795890026731372552) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 990878240020267148) (lf 131954482479134) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 1080987063388209182) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 747682760227078164) (lf 8389369885) (lf 8389369885)) (node (lf 141304358887647) (lf 7969822183543728963604) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1335429) (lf 141304358904033) (lf 9002902903167637831702) (lf 1335429)) (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 900818886352863272) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114603743) (lf 1130512368188047382) (lf 17114603743) (lf 17114603743))) (node (node (lf 13490004103) (lf 3375405) (lf 882806687403638840) (lf 13490004103)) (node (lf 11611185293) (lf 1144037463741677664) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 9298167914032467279916) (lf 59928820162629) (lf 59928820162629)) (node (lf 1099008066820014244) (lf 972885279906660420) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 46730922074131) (lf 3391835) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857885867424759956) (lf 774704900767727644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530389) (lf 1135030259721961536) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826572574767) (lf 6124958618387998687240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48929945346069) (lf 107212584779800) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056383) (lf 11543085086) (lf 2056383) (lf 2056383)) (node (lf 123709622509721) (lf 972862740790706184) (lf 123709622509721) (lf 123709622509721)) (node (lf 13798732086115580952630) (lf 7231952416195958210572) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 7305739405685070168100) (lf 2483134469)) (node (lf 1026919682631049378) (lf 12080930868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430036103) (lf 139646432968744) (lf 14430036103) (lf 14430036103)) (node (lf 140752589668572) (lf 882795695173042212) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42333143932933) (lf 3359035) (lf 972885277557784644) (lf 42333143932933)) (node (lf 11745452175) (lf 702645106767003672) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 9298167915131978907694) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781927) (lf 1130537660177088582) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670547) (lf 3260777) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 774704902110019612) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 138551887888456) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584211053) (lf 9445471630853560107016) (lf 7584211053) (lf 7584211053))) (node (node (lf 48932092846089) (lf 85766403784732) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 1135007169977434142) (lf 8389107757) (lf 8389107757)) (node (lf 778315) (lf 738667312957390860) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 7305649321597894688782) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3211535) (lf 891802891542118436) (lf 1105927)) (node (lf 8486322024707295297670) (lf 548928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1135023662652096552) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3293509) (lf 9076861042636729712710) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 83567179005976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418185) (lf 9298167918430513791028) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224444023324234301610) (lf 1130534362850115672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957885309060) (lf 3162487) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 1008892084880932892) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 131955757547606) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 7969876220142187741192) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 107214061027358) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 963882476215304222) (lf 8523341879) (lf 8523341879)) (node (lf 1663131) (lf 1153059502712422412) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131196) (lf 6125057704176870785044) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 9076861023945032040484) (lf 11208351879)) (node (lf 15772016811) (lf 13690830915) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 918828887084367916) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 1130511270958104632) (lf 893029) (lf 893029))) (node (node (lf 1171597) (lf 3293521) (lf 1171597) (lf 1171597)) (node (lf 93089501971846011145191444) (lf 7527172385566955733016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 123157516910646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091621) (lf 1153052356893474926) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040857240) (lf 9371954881531346681884) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777753) (lf 698134917183275016) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 6051207673089068548108) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080563215) (lf 138549404860446) (lf 2080563215) (lf 2080563215)) (node (lf 1614019) (lf 16107044894) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 85222083919892) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099733975230) (lf 6125057705276382412822) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 90117) (lf 70927023841377) (lf 7969732112650693017622) (lf 90117)) (node (lf 4362330141) (lf 10939269160) (lf 4362330141) (lf 4362330141)) (node (lf 46734412161093) (lf 900814488306286632) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1130534358286712852) (lf 14832738461) (lf 14832738461))) (node (node (lf 7305658333200028598407) (lf 3244321) (lf 9002839861568947552294) (lf 7305658333200028598407)) (node (lf 11068316684945203691532) (lf 14228414548) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980235) (lf 1135001672419377196) (lf 13758980235) (lf 13758980235)) (node (lf 7315693637) (lf 1062950677531951160) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 112160387203096) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 13690830912) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 1153059509691744372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 3539327) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 4295295006) (lf 516139) (lf 516139)) (node (lf 53332287332425) (lf 738675560167014408) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041811574325428) (lf 7305649320498383061004) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1597575) (lf 1157564759124345056) (lf 6789149506826970382372) (lf 1597575)) (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1144013269854748712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338129) (lf 1107970730551590934) (lf 6510338129) (lf 6510338129))) (node (node (lf 13490135177) (lf 3359023) (lf 1062950674377605176) (lf 13490135177)) (node (lf 103915460010125) (lf 1135039055815114819) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 8264961095818015064110) (lf 59929625468997) (lf 59929625468997)) (node (lf 843815) (lf 1130537660042870852) (lf 843815) (lf 843815))) (node (node (lf 46731190509573) (lf 3375457) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772796967) (lf 900805692213149724) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 16912449600) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194343) (lf 7969660047360073564168) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945346057) (lf 10200834072) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 98960341893150) (lf 2056347) (lf 2056347)) (node (lf 123709622395033) (lf 1098963530357309448) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310323383) (lf 891789697402585100) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9002839860469435924516) (lf 9463472261)) (node (lf 30239724216359) (lf 112161125400640) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 13422362664) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 137999715794980) (lf 942181) (lf 942181))) (node (node (lf 10537246859) (lf 3522875) (lf 9002983993249698086980) (lf 10537246859)) (node (lf 16040583343) (lf 85772107743256) (lf 16040583343) (lf 16040583343)) (node (lf 16040681671) (lf 100067638165556) (lf 16040681671) (lf 16040681671)) (node (lf 1621357445350457416) (lf 138003205521488) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 99516071190661) (lf 3162479) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 8264925057125391384604) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 8855446073854818779212) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194641) (lf 9002758780282980319240) (lf 7584194641) (lf 7584194641))) (node (node (lf 119307280507017) (lf 1008895937198424092) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 123151745286174) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1130511268005314572) (lf 1810635) (lf 1810635)) (node (lf 70926889558125) (lf 9002749776382260445198) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 972867685371740196) (lf 1543626759)) (node (lf 3825541159) (lf 139648916504640) (lf 3825541159) (lf 3825541159)) (node (lf 5436416009) (lf 1144037459110920232) (lf 5436416009) (lf 5436416009)) (node (lf 1925351) (lf 1130522264866586662) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879698046982) (lf 3293511) (lf 1153051255569743952) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 94568200896536) (lf 16308953267) (lf 16308953267)) (node (lf 1513271052884082760) (lf 918834384642506806) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 68727060930605) (lf 1071986464089030764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772715033) (lf 109961632350236) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 138553498501216) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 9445624753240890982408) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 109955995164702) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 1144026463994478622) (lf 17114325175) (lf 17114325175)) (node (lf 8389402717) (lf 1130512367651176462) (lf 8389402717) (lf 8389402717)) (node (lf 69826975227999) (lf 7969732111551181389844) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 155655) (lf 70927023611969) (lf 9076536757075279380502) (lf 155655)) (node (lf 6510092319) (lf 1335336) (lf 6510092319) (lf 6510092319)) (node (lf 97926090784102505085681668) (lf 1080958476085461032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523620447) (lf 1130493676490096662) (lf 8523620447) (lf 8523620447))) (node (node (lf 9740061028098481635332) (lf 3309861) (lf 1153012772662542374) (lf 9740061028098481635332)) (node (lf 90673421238057828838834188) (lf 1080987068958376032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 6778560549) (lf 1130538758749208632) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8855446045267516456984) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 1135023662652096576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368016167084) (lf 6051162634893771505672) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026202252887867526) (lf 89620398456856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 131948911853598) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438565912) (lf 828747552714588168) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 65428660084791) (lf 8781388846397831544844) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7969741127546529169444) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1144009973803499566) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 109955995140136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8657838161) (lf 1130494776941264932) (lf 8657838161) (lf 8657838161))) (node (node (lf 2885804043) (lf 3424565) (lf 9076861034940148318264) (lf 2885804043)) (node (lf 25841409253391) (lf 16912449603) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 11677466670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798663) (lf 108862053679174) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840616371656237074) (lf 3162467) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 65424633159703) (lf 10469228572) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 112163608428616) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718443) (lf 8707538817509052563464) (lf 17114718443) (lf 17114718443))) (node (node (lf 5972893717) (lf 1134996726496591896) (lf 5972893717) (lf 5972893717)) (node (lf 4362575917) (lf 12080021534) (lf 4362575917) (lf 4362575917)) (node (lf 977398781112287384) (lf 1153059502443986952) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1144050111280234678) (lf 8707836057283482812428) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 882795692287361060) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 116561319460928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1008918473160097832) (lf 5436416071) (lf 5436416071)) (node (lf 843843) (lf 1130538757407031332) (lf 843843) (lf 843843))) (node (node (lf 10537246853) (lf 3473729) (lf 9445795923012080205892) (lf 10537246853)) (node (lf 1433773) (lf 83567178924056) (lf 1433773) (lf 1433773)) (node (lf 130856783528134) (lf 12080119860) (lf 130856783528134) (lf 130856783528134)) (node (lf 1621357445350228008) (lf 138004682096720) (lf 1621357445350228008) (lf 1621357445350228008))) (node (node (lf 117108525670533) (lf 3408241) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 9298239989218691383372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194349) (lf 828737103596027912) (lf 16175194349) (lf 16175194349))) (node (node (lf 119309428007061) (lf 10940022812) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 918844280247222302) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 972862741059141644) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672121417788) (lf 9076861011850404134926) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764917767) (lf 3227927) (lf 1107975676206120996) (lf 4764917767)) (node (lf 2751766537) (lf 13423370312) (lf 2751766537) (lf 2751766537)) (node (lf 119310502125705) (lf 16912449576) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 1130534359494672422) (lf 1990891) (lf 1990891))) (node (node (lf 1171595) (lf 3440973) (lf 9445795934007196483672) (lf 1171595)) (node (lf 64325255864371) (lf 7379508360984463310872) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 1135007169977516086) (lf 5839167571) (lf 5839167571)) (node (lf 110016824881924623630630988) (lf 1108015261108060268) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 47830836371463) (lf 3391869) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953443865) (lf 9298077833243826683932) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116066455) (lf 139654083887216) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798452) (lf 1152996279988125704) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85837127663780156267462668) (lf 123156241842206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8657575997) (lf 14362001438) (lf 8657575997) (lf 8657575997)) (node (lf 6241820701) (lf 1130533258372415502) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 9445471637450629873684) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 70926084087873) (lf 8707610882799672016918) (lf 1106053)) (node (lf 6510092313) (lf 107213926957100) (lf 6510092313) (lf 6510092313)) (node (lf 117111747322053) (lf 11677319208) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 882790749182656534) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740205152083657170950) (lf 3260711) (lf 9076897053841562697766) (lf 9740205152083657170950)) (node (lf 15906218155) (lf 1135030262339436640) (lf 15906218155) (lf 15906218155)) (node (lf 42336231399437) (lf 8265096202707324796972) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 107762542051396) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 138548666662936) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1144031961552699456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298240007367613317292) (lf 9076428662987640897544) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677910037) (lf 774708756306296856) (lf 1677910037) (lf 1677910037)) (node (lf 1564851) (lf 954857684640038942) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 1130512367248523272) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386390070) (lf 7231871351402665394188) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 9076545771971115532324) (lf 2483101701)) (node (lf 99517413499013) (lf 918833290969448500) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 131948912050216) (lf 13490512007) (lf 13490512007)) (node (lf 1153045214564942040) (lf 1130504672546062372) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7453250302387237781643) (lf 3211577) (lf 7969885260326791331908) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 17047249022) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 8265060175009817395246) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911047) (lf 1062958374113345606) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 3178857) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 918820090991149084) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 8855446071655795523656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718383) (lf 7969732104954111623176) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410057) (lf 774708756574732316) (lf 3825410057) (lf 3825410057)) (node (lf 4094074909) (lf 963870381587218462) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 1130485979237498892) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 6125057700878335901710) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 9002893903664964468772) (lf 13221666949)) (node (lf 1035927981531652258) (lf 131954482479168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899528713) (lf 1144026463994478632) (lf 4899528713) (lf 4899528713)) (node (lf 942147) (lf 1130504672680280102) (lf 942147) (lf 942147))) (node (node (lf 13758603405) (lf 3195205) (lf 1098987168514834502) (lf 13758603405)) (node (lf 1466419) (lf 10200793112) (lf 1466419) (lf 1466419)) (node (lf 130856783495310) (lf 8265096207105371308084) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906726091) (lf 140754333728848) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 3228021) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 123159530176596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1990771) (lf 9445561702846107680776) (lf 1990771) (lf 1990771))) (node (node (lf 972878684850667668) (lf 94568939094046) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523358271) (lf 13422362654) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403)) (node (lf 141304224653501) (lf 6789077440436839301140) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 9076770951952484466724) (lf 11208302727)) (node (lf 11611234443) (lf 1080976071694614604) (lf 11611234443) (lf 11611234443)) (node (lf 110514207752328) (lf 8264952087519248678956) (lf 110514207752328) (lf 110514207752328)) (node (lf 1990819) (lf 1153012774474874918) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 3211601) (lf 9445831973799331790956) (lf 11745222795)) (node (lf 64325255864357) (lf 1008889885857677336) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 109963377180726) (lf 16309215443) (lf 16309215443)) (node (lf 132507057873101) (lf 1153059509154873452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 8855446047466539712540) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 16844980251) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576181) (lf 6051171644292049518604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282651873428) (lf 1335326) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 15033171998) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 1130504671472320532) (lf 15101305045) (lf 15101305045)) (node (lf 141304358887615) (lf 882786896194338836) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597573) (lf 141304224686305) (lf 1062931982679932950) (lf 1597573)) (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 954862082686615592) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827031) (lf 137998776270870) (lf 1827031) (lf 1827031))) (node (node (lf 110511187370119) (lf 3391789) (lf 8707746009480191049784) (lf 110511187370119)) (node (lf 15906218149) (lf 16107462768) (lf 15906218149) (lf 15906218149)) (node (lf 44535388872717) (lf 9371954890327439704108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 1130522266879852612) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 3440987) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 783712100156686364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 1144037459110920256) (lf 134704470319301) (lf 134704470319301)) (node (lf 13503521126143666995246) (lf 6789041405042750504968) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1677910025) (lf 918823944382414872) (lf 1677910025) (lf 1677910025)) (node (lf 1466539) (lf 1135001672419213342) (lf 1466539) (lf 1466539)) (node (lf 119311441666201) (lf 1130522262853320712) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204310421719) (lf 828739302619283468) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 828752496758816804) (lf 4630618117)) (node (lf 1026915284114751620) (lf 12080144436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 918844280247222312) (lf 15503777927) (lf 15503777927)) (node (lf 140752589668568) (lf 1130511269615927332) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 42334217805837) (lf 3391803) (lf 1062957271447371844) (lf 42334217805837)) (node (lf 16040452267) (lf 702645107438092312) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 9371954891426951331886) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15503777959) (lf 1130538759688732742) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283283) (lf 3309929) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 7527046286976412385308) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 139651399532616) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 6789149491433807593480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122774184073) (lf 107212853215260) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 109955995140126) (lf 8389107741) (lf 8389107741)) (node (lf 680011) (lf 1130493675819008012) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 738668409583337486) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 7969885242734605287460) (lf 1006706695)) (node (lf 31338833174565) (lf 1597504) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973286981) (lf 14362001448) (lf 5973286981) (lf 5973286981)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3162439) (lf 1062968266563715152) (lf 112711552966797)) (node (lf 12282405043) (lf 900803493189976088) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 9371954894725486215220) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 1130537661385048152) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 1080949679992602652) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 9372081014206750490710) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 9445615746041636225032) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 100066497314846) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 1008918473160097822) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 698140415144149006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345000124) (lf 6789140490831622602772) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 9445795905419894161444) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 13691805772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 954857684640202796) (lf 7181279307) (lf 7181279307)) (node (lf 958565) (lf 891813891691561016) (lf 958565) (lf 958565))) (node (node (lf 1171593) (lf 3342673) (lf 1171593) (lf 1171593)) (node (lf 93091568025198314593337380) (lf 7822320290746845429784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9298167919530025418806) (lf 1744981) (lf 1744981)) (node (lf 132507057823949) (lf 1153059509289091182) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416630936) (lf 131951865233436) (lf 12416630936) (lf 12416630936)) (node (lf 53332287348821) (lf 1130480481410842632) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 675616915288408076) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4228112399) (lf 138551552344094) (lf 4228112399) (lf 4228112399)) (node (lf 1630403) (lf 1135039055815114782) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 137998642053140) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 6789140491931134230550) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 8707601875600417259542) (lf 155653)) (node (lf 6509813789) (lf 112155286634531) (lf 6509813789) (lf 6509813789)) (node (lf 55531042086981) (lf 918828887084204072) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353181) (lf 1130537656821645332) (lf 16980353181) (lf 16980353181))) (node (node (lf 1122313) (lf 3277089) (lf 9445561719338782097446) (lf 1122313)) (node (lf 11068532865973856059428) (lf 14227767363) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1925323) (lf 7527172396562072010796) (lf 1925323) (lf 1925323)) (node (lf 7315693605) (lf 1130533261190987832) (lf 7315693605) (lf 7315693605))) (node (node (lf 5570207763) (lf 3359063) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573477) (lf 7896161310237346398232) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 1135019264605519936) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307497500845) (lf 1153059509825962102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819738705199775878) (lf 734172511369134104) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 417835) (lf 109955994943518) (lf 417835) (lf 417835)) (node (lf 48933972287513) (lf 1130493675550572552) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023543) (lf 738667310071709708) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 141304291786976) (lf 7231871364596804927524) (lf 1204363)) (node (lf 1400995) (lf 1135014320024813612) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 100059853537320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 70925010280529) (lf 1130538756467507222) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 900803497552822404) (lf 3457327) (lf 1098979471933440056) (lf 900803497552822404)) (node (lf 130303739076749) (lf 1135039060579942512) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 9371765740242601426990) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986864231) (lf 1130538759554515012) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801187861) (lf 3408225) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 918820090991067164) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 17046683712) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114734831) (lf 8707529810309797806088) (lf 17114734831) (lf 17114734831))) (node (node (lf 48932092846103) (lf 10939990040) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150015983770) (lf 918833285130780702) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905638600) (lf 1130537656016338952) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310192311) (lf 972854491232206860) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 9076626836764408348708) (lf 10000343173)) (node (lf 56628003282983) (lf 112155286855744) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528773) (lf 1135017065582231592) (lf 4899528773) (lf 4899528773)) (node (lf 827459) (lf 972867689868099620) (lf 827459) (lf 827459))) (node (node (lf 11610988683) (lf 3350935) (lf 8781713136357328388164) (lf 11610988683)) (node (lf 16040452239) (lf 9297861658262689251352) (lf 16040452239) (lf 16040452239)) (node (lf 13624729743) (lf 954862082686713908) (lf 13624729743) (lf 13624729743)) (node (lf 1621357445350457384) (lf 129752774836304) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 117108257235077) (lf 3244399) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 95667980976156) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 123158993305676) (lf 65426915254295) (lf 65426915254295)) (node (lf 8657969233) (lf 9445480638052814864392) (lf 8657969233) (lf 8657969233))) (node (node (lf 119309428007063) (lf 1008913529384468508) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 131948912050206) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 9076536752677232869390) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617368583) (lf 3326229) (lf 1062939679261327396) (lf 2617368583)) (node (lf 2751782921) (lf 918844286085726280) (lf 2751782921) (lf 2751782921)) (node (lf 5973286921) (lf 16107044904) (lf 5973286921) (lf 5973286921)) (node (lf 1990887) (lf 1062940781927301158) (lf 1990887) (lf 1990887))) (node (node (lf 1215988393071165446) (lf 3342663) (lf 1153055653616320592) (lf 1215988393071165446)) (node (lf 8929043885775664726162) (lf 9297933715856727310360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513271053890756684) (lf 1008906378532094006) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129722466349) (lf 1130534364192292972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650327059) (lf 3187075) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 8265060165114212745244) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 139653010145376) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 972852292208951304) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1286173) (lf 112161125400606) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 1008922871206674462) (lf 17114325167) (lf 17114325167)) (node (lf 6510321693) (lf 85221681266702) (lf 6510321693) (lf 6510321693)) (node (lf 69826975227967) (lf 8707601874500905631764) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 548871) (lf 70926889525345) (lf 9445471638550141501462) (lf 548871)) (node (lf 4362313753) (lf 548904) (lf 4362313753) (lf 4362313753)) (node (lf 97926681079912863791333380) (lf 1135001672419213352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 747682760361295894) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205143286557491204) (lf 3162407) (lf 9445705834526858215462) (lf 9740205143286557491204)) (node (lf 11068532865973856010252) (lf 15033720928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388921925) (lf 7896125292435443646508) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443613413) (lf 1153059505665212472) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 123155503644696) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 1080981565829988416) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8855504637150434525356) (lf 6789032397843495747592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870386017198214) (lf 107212584501272) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548459) (lf 327710) (lf 1548459) (lf 1548459)) (node (lf 12691760790363645214744) (lf 1130504670667014152) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 69826975162455) (lf 9002749775282748817420) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1089541) (lf 3195139) (lf 8707610890496253411364) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 819754099167117364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 112155286831144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471084095537232) (lf 828752495148040219) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9597722763) (lf 3359031) (lf 9445795916415010439224) (lf 9597722763)) (node (lf 34637770711055) (lf 16913031292) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 1144009971319963694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798631) (lf 138001997496390) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840614172431630340) (lf 3195235) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 1134992876326076444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 116561655005256) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040943791) (lf 6125057697579801018376) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759285257) (lf 1134990677303123992) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 100059853537310) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905540248) (lf 1130481581190922252) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1112522164304265398) (lf 9076861010750892507148) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 7969876235535350530084) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 123156241842240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1080976068271767592) (lf 44535120453641) (lf 44535120453641)) (node (lf 843811) (lf 1153011674963247140) (lf 843811) (lf 843811))) (node (node (lf 11610988677) (lf 3522881) (lf 9003083072441500418116) (lf 11610988677)) (node (lf 1974447) (lf 900803493189894168) (lf 1974447) (lf 1974447)) (node (lf 122059348295822) (lf 1135006070465888308) (lf 122059348295822) (lf 122059348295822)) (node (lf 1621357445216010280) (lf 138005084799056) (lf 1621357445216010280) (lf 1621357445216010280))) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 98966515908636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 138552156323916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248952559) (lf 7969822176946659196936) (lf 17248952559) (lf 17248952559))) (node (node (lf 119309428007049) (lf 10469531676) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592311) (lf 963880277192015902) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 1130522263121756172) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 9445795893325266255886) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 1153011673150914596) (lf 4765048839)) (node (lf 3825541129) (lf 954875282128011340) (lf 3825541129) (lf 3825541129)) (node (lf 119310502109321) (lf 17046683688) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925315) (lf 1098969578946330662) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3457357) (lf 9445831962804215513176) (lf 11745222791)) (node (lf 29140480991253) (lf 8264952076524132401176) (lf 29140480991253) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 1144014369366474806) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016824881924623630630956) (lf 1108015258960576620) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511025036863824265240) (lf 8265096193911231774748) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571270) (lf 9372081028500401651824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781667380) (lf 9003074032256896827400) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 121506572181645) (lf 123158389325854) (lf 121506572181645) (lf 121506572181645)) (node (lf 8657575993) (lf 1135024762163740702) (lf 8657575993) (lf 8657575993)) (node (lf 8389369933) (lf 738675560972320788) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 6789149498030877360148) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138821) (lf 141304359002353) (lf 828744800177422358) (lf 1138821)) (node (lf 1297089471254331416) (lf 918828892922937388) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 112713432342661) (lf 819754091852234792) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321431) (lf 1130511268676403222) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205152083657170948) (lf 3309863) (lf 9445831935316424818726) (lf 9740205152083657170948)) (node (lf 130303739125901) (lf 1135030264486920288) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 8855446056262632734764) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547813) (lf 138001863278660) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3342681) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 139648178307096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1080987063388209216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1957999) (lf 9445363544462503018504) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 774702703288090648) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 1008900880973791262) (lf 1564843) (lf 1564843)) (node (lf 119311441764505) (lf 85221278613512) (lf 119311441764505) (lf 119311441764505)) (node (lf 13798732086116386258998) (lf 9076545758776975998988) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 9445480653445977653284) (lf 4630585349)) (node (lf 125906229502117) (lf 1008905283517022260) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 524328) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958095064) (lf 882795691481792539) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1155085) (lf 3277113) (lf 9002902928456405270596) (lf 1155085)) (node (lf 11142328850567594852366) (lf 1144052854756982908) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 8855446057362144362542) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911015) (lf 1130533262130511942) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 3211625) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 1008892084880736284) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 123158724870216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017710) (lf 8707601867903835865096) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972893705) (lf 810737553593761820) (lf 5972893705) (lf 5972893705)) (node (lf 8389107765) (lf 1008906378532012062) (lf 8389107765) (lf 8389107765)) (node (lf 761883) (lf 738667307118845964) (lf 761883) (lf 761883)) (node (lf 1024123) (lf 6789140487533087719438) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 9076680879959936892964) (lf 13221798021)) (node (lf 1035923583015338118) (lf 524323) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 1008922871206674472) (lf 48933703852101) (lf 48933703852101)) (node (lf 942115) (lf 882796796832153638) (lf 942115) (lf 942115))) (node (node (lf 13758734477) (lf 3227973) (lf 1153030364848586822) (lf 13758734477)) (node (lf 3691421747) (lf 1134990677302820888) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 8855446060660679245876) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906726059) (lf 1062968269717995608) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 3277173) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 918820090991345692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 131955623329876) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 7305793433487435923464) (lf 7986913395) (lf 7986913395))) (node (node (lf 972878684850667656) (lf 107213926793246) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 1144024264971190302) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 1130537656284774412) (lf 1728667) (lf 1728667)) (node (lf 141304224522429) (lf 675621313334919188) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 9445705833427346587684) (lf 13355786375)) (node (lf 15772000427) (lf 1080976073842098252) (lf 15772000427) (lf 15772000427)) (node (lf 118760746303624) (lf 9297969755648862617644) (lf 118760746303624) (lf 118760746303624)) (node (lf 8929278100447367282850) (lf 1153059504457252902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222791) (lf 3244369) (lf 9445840980998586548332) (lf 11745222791)) (node (lf 64325255864341) (lf 10201071640) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 8265060179407863906358) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639757) (lf 1130537662861443182) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546408279848181766) (lf 3539325) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717040857240) (lf 123155772080156) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061472918) (lf 129752774959212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 5534689831825006821388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873420) (lf 548894) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 1135030259721961502) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 882790749048438804) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 9076861015148939018260) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138823) (lf 1157564759124345056) (lf 9076861016248450646038) (lf 1138823)) (node (lf 352291) (lf 1080971124496269356) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 963869282075574312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 1130522263792844822) (lf 17114587351) (lf 17114587351))) (node (node (lf 10268778629) (lf 3440941) (lf 9002893914660080746552) (lf 10268778629)) (node (lf 12684992653) (lf 16107044931) (lf 12684992653) (lf 12684992653)) (node (lf 59929625501773) (lf 139649520484396) (lf 59929625501773) (lf 59929625501773)) (node (lf 909415) (lf 1062957274601717828) (lf 909415) (lf 909415))) (node (node (lf 46732801122323) (lf 3490139) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 810733698323562524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 16107044928) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735787) (lf 6789068426640514777096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825410071) (lf 963877532842246168) (lf 3825410071) (lf 3825410071)) (node (lf 1466523) (lf 918829986595848222) (lf 1466523) (lf 1466523)) (node (lf 123709622493385) (lf 1062934733338279944) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421687) (lf 8707691942095406694412) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 7969822192339821985828) (lf 2483200005)) (node (lf 1026919682161262724) (lf 100066497396790) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 954873077803057192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140752589652184) (lf 891802896575283236) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9887652997285959254020) (lf 3440955) (lf 1098986069003206724) (lf 9887652997285959254020)) (node (lf 12819226791) (lf 702645109048705048) (lf 12819226791) (lf 12819226791)) (node (lf 1062970472097464460) (lf 819754092523339828) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584129097) (lf 1153030366660919366) (lf 7584129097) (lf 7584129097))) (node (node (lf 86321931657349) (lf 3342697) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 8265096220299510841420) (lf 48934106587159) (lf 48934106587159)) (node (lf 8657969263) (lf 747672310303211528) (lf 8657969263) (lf 8657969263))) (node (node (lf 101715094462613) (lf 918823944650850332) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 112155286831134) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 747682759690207244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 7969732108252646506510) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3260687) (lf 8707755005684329529380) (lf 1543577607)) (node (lf 22542605918217) (lf 138549404860480) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1080987063388209192) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 91269867634726) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 1098997064119550032) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 1008889885857480728) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 131953475846196) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792478797) (lf 1130538760896692312) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830433718291) (lf 3277175) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772813337) (lf 10469507100) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 131956428636256) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 891787498379329544) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 10939269150) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 1080976068271767582) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 1130494775464869902) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 7231862348601457147924) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 9445831934216913190948) (lf 11208417415)) (node (lf 1417261) (lf 1135019267223158860) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 1008900880973955116) (lf 5167996939) (lf 5167996939)) (node (lf 827461) (lf 1130512370469748792) (lf 827461) (lf 827461))) (node (node (lf 1155209) (lf 3162451) (lf 1155209) (lf 1155209)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 9371954895824997842998) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104396091597) (lf 1108019659154571380) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615582834823) (lf 3441023) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416614552) (lf 9298239962830412316700) (lf 12416614552) (lf 12416614552)) (node (lf 48934106603593) (lf 1130481580922486792) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513849524) (lf 6125057699778824273932) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6375596047) (lf 94560953106467) (lf 6375596047) (lf 6375596047)) (node (lf 1663171) (lf 16912449566) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1130522263658627092) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 7231862349700968775702) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 286725) (lf 70927023743073) (lf 8781388851895389683734) (lf 286725)) (node (lf 4362330137) (lf 112163272884264) (lf 4362330137) (lf 4362330137)) (node (lf 46734412128261) (lf 954857684640038952) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826911) (lf 1153059503249293332) (lf 1826911) (lf 1826911))) (node (node (lf 40133852209159) (lf 3178789) (lf 9002893904764476096550) (lf 40133852209159)) (node (lf 11068532857727317475340) (lf 14362001475) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663115) (lf 109962706092076) (lf 1663115) (lf 1663115)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549))) (node (node (lf 5570224147) (lf 3408215) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 1080980466318344256) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127393965) (lf 5460866824533992112136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963853893275631750) (lf 702645109250031640) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558540946620442) (lf 112155286634526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691792317210438565960) (lf 747682759421771784) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975260759) (lf 7969732107153134878732) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1335435) (lf 141304157569248) (lf 7305658340891777351716) (lf 1335435)) (node (lf 1466531) (lf 95668450885678) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 900819985864507432) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 1153059503383511062) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3277107) (lf 1107986671322398776) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1144046259834699888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1008901980485582894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 1153029267149291588) (lf 7449927751) (lf 7449927751))) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 1008892084880654364) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 1144052852273938496) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735727) (lf 6789077433839769534472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677893641) (lf 10201096216) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 1008905279020367902) (lf 1548349) (lf 1548349)) (node (lf 8265118743802991411352) (lf 1130538755527983112) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1144050111280365782) (lf 1098955282677628940) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 9445561718239270469668) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 112163272884288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1144024264971190312) (lf 40136939708425) (lf 40136939708425)) (node (lf 827427) (lf 1062939682415673380) (lf 827427) (lf 827427))) (node (node (lf 13758472331) (lf 3375425) (lf 9003074065242245660740) (lf 13758472331)) (node (lf 131403384938639) (lf 83565568311320) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 1008905279020466228) (lf 14966907023) (lf 14966907023)) (node (lf 13282160192310947151912) (lf 138004547862608) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 810733699129049116) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 9298167931624653324364) (lf 65426781003799) (lf 65426781003799)) (node (lf 13577380161132323242064) (lf 7231952413996934955016) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 101715094446217) (lf 1080949679992627228) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 524318) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 85221547048972) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419772) (lf 9002893891570336563214) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764852231) (lf 3162391) (lf 1071946878650286116) (lf 4764852231)) (node (lf 31338833158153) (lf 13423108168) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125765) (lf 1135039055815114792) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892547) (lf 1130533259983028262) (lf 1892547) (lf 1892547))) (node (node (lf 1215997189164187654) (lf 3375437) (lf 9003074076237361938520) (lf 1215997189164187654)) (node (lf 1482805) (lf 95667712540696) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756680) (lf 1080963973643763766) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 68726792429613) (lf 1130537662727225452) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47830836371475) (lf 3219847) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 8855355975473992138780) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 9372081019704308629600) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 1062924286098538504) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329101) (lf 112163272884254) (lf 1946329101) (lf 1946329101)) (node (lf 139650796011694) (lf 1080980466318344222) (lf 139650796011694) (lf 139650796011694)) (node (lf 6241820749) (lf 137998239399950) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747998) (lf 8781388850795878055956) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 155659) (lf 70926889525313) (lf 6789149499130388987926) (lf 155659)) (node (lf 6509797401) (lf 1597480) (lf 6509797401) (lf 6509797401)) (node (lf 97926681115941660810297348) (lf 95661806960680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523604055) (lf 1130494776001740822) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205152082650513412) (lf 3211559) (lf 9076861025044543668262) (lf 9740205152082650513412)) (node (lf 11611234469) (lf 15033172035) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921869) (lf 8265060173910305767468) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676933) (lf 891820488761327684) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 3178841) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 9298167903037351002136) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 14362001472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368015970476) (lf 7305541231908302716936) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870385950048390) (lf 89620398538776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548443) (lf 94562295316510) (lf 1548443) (lf 1548443)) (node (lf 12691792317210438467608) (lf 882790748243132424) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 69826975031351) (lf 9076536751577721241612) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 3219847) (lf 8781397866791225835556) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 98966985769012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 116553870213160) (lf 14430052551) (lf 14430052551)) (node (lf 141302345490649) (lf 828752501791981604) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11476770955) (lf 3424567) (lf 9076897063737167347768) (lf 11476770955)) (node (lf 61026049777679) (lf 17046986878) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 8265042160611307880494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 6912794663) (lf 972886381565771846) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840616371656237060) (lf 3228003) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 85766202261532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 8265105225299742343240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718439) (lf 6789140484234552836104) (lf 17114718439) (lf 17114718439))) (node (node (lf 48929945329673) (lf 107212852936732) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389140541) (lf 900819985864507422) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627771322520) (lf 1130484879725854732) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1144050110474928310) (lf 6051198666989325418510) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 8707745998485074772004) (lf 13221601413)) (node (lf 100617059360903) (lf 123158389325888) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973286983) (lf 13690830888) (lf 5973286983) (lf 5973286983)) (node (lf 942187) (lf 1153059504323035172) (lf 942187) (lf 942187))) (node (node (lf 13758472325) (lf 3547567) (lf 972886377069412422) (lf 13758472325)) (node (lf 1974445) (lf 918817891967811608) (lf 1974445) (lf 1974445)) (node (lf 130855441318030) (lf 109963242962996) (lf 130855441318030) (lf 130855441318030)) (node (lf 7449976939) (lf 138005219033168) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 3178869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 819740898383806492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 139651667968076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952557) (lf 8707691939896383438856) (lf 17248952557) (lf 17248952557))) (node (node (lf 828746454143238280) (lf 13087506460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 1008916274136809502) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 1062934733606715404) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 9076897040647423164430) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3293463) (lf 8781623046772594769956) (lf 9597689991)) (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 118760746303684) (lf 1144052852273938472) (lf 118760746303684) (lf 118760746303684)) (node (lf 1925283) (lf 1130537658029604902) (lf 1925283) (lf 1925283))) (node (node (lf 1171591) (lf 3490125) (lf 9076870070726705397868) (lf 1171591)) (node (lf 64324987412517) (lf 98966247473176) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 7896107283534492270646) (lf 14430150867) (lf 14430150867)) (node (lf 110016382146554406048989228) (lf 1130538762238869612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84022336846697872777953286) (lf 3441021) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511056563710617518104) (lf 116558702215196) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8191327264458147414166) (lf 139654889193596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724904574675183108148) (lf 9076861008551869251592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 846763051944411276) (lf 131948912074782) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601592) (lf 1144031961552699422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241755165) (lf 1130493676355878932) (lf 6241755165) (lf 6241755165)) (node (lf 141304358953199) (lf 828743700665794580) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 9002839852772854530070) (lf 1204357)) (node (lf 1297089473536049176) (lf 918841537910636588) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 117111478853765) (lf 98960341893160) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 891797948437413910) (lf 1843423) (lf 1843423))) (node (node (lf 10268778631) (lf 3326247) (lf 7305793459875714990136) (lf 10268778631)) (node (lf 12684992677) (lf 1144037461594194016) (lf 12684992677) (lf 12684992677)) (node (lf 51132727140421) (lf 123156845821996) (lf 51132727140421) (lf 51132727140421)) (node (lf 15369543845) (lf 972885282054144068) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 3359067) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 85764591566876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 15033172032) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574827) (lf 6051171642093026263048) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 31337759301653) (lf 89620398735384) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 1080958476085461022) (lf 1564827) (lf 1564827)) (node (lf 123709622509769) (lf 137997836746760) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798700558169410289718) (lf 9445480640251838119948) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 7231952429390097743908) (lf 1409392645)) (node (lf 810742502000967812) (lf 1080962874132160564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 138546787123240) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564942040) (lf 882795697320525860) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42333143932939) (lf 3309881) (lf 9445624786226239815748) (lf 42333143932939)) (node (lf 11745452199) (lf 1144052856904466556) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097464516) (lf 123156980039726) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 3228009) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 10469310492) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 131954818023496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 9002749773083725561864) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 89620667170844) (lf 5973155865) (lf 5973155865)) (node (lf 4094009373) (lf 12214255646) (lf 4094009373) (lf 4094009373)) (node (lf 778323) (lf 738675560435449868) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 7231862345302922264590) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 9445615761434799013924) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 1335360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416069) (lf 14227767336) (lf 5436416069) (lf 5436416069)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3260741) (lf 9002983994349209714758) (lf 95118293049477)) (node (lf 7717953587) (lf 819738698689347608) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 123157382692916) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 1130533263338471512) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 3309941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 954848888547180572) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 139652204838996) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 882780299124572168) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850651272) (lf 95668450738206) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309023) (lf 954875276826345502) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 1153006726154289164) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 8707538824106122330132) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 9003074047650059616292) (lf 10134610055)) (node (lf 11745452171) (lf 13691543628) (lf 11745452171) (lf 11745452171)) (node (lf 118760746287240) (lf 819749694476828716) (lf 118760746287240) (lf 118760746287240)) (node (lf 1876069) (lf 882806692436803640) (lf 1876069) (lf 1876069))) (node (node (lf 9597722761) (lf 3260753) (lf 9076897093423981297774) (lf 9597722761)) (node (lf 64324987297813) (lf 1134990677303099416) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 117659958689846) (lf 16309182611) (lf 16309182611)) (node (lf 130307900154029) (lf 1130538762373087342) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546408279781031942) (lf 3359103) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630964) (lf 9298167905236374257692) (lf 12416630964) (lf 12416630964)) (node (lf 9076798001593970114710) (lf 140754333728795) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 6051198665889813790732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414155484147122316) (lf 1597470) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 1144037459110920222) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 1130511268542185492) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106302) (lf 9445795896623801139220) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204359) (lf 141304291885296) (lf 9445795897723312766998) (lf 1204359)) (node (lf 417827) (lf 11544059948) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 1008905279020367912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2089183) (lf 1062934734277804054) (lf 2089183) (lf 2089183))) (node (node (lf 13490004101) (lf 3457325) (lf 9076680890955053170744) (lf 13490004101)) (node (lf 15906349229) (lf 16107724912) (lf 15906349229) (lf 15906349229)) (node (lf 51132727140365) (lf 8264952088618760306734) (lf 51132727140365) (lf 51132727140365)) (node (lf 974951) (lf 1130533261996294212) (lf 974951) (lf 974951))) (node (node (lf 46731190542357) (lf 3539291) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 819740897712521244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237829) (lf 1135039055815114816) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194347) (lf 7231790284410349322248) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972893719) (lf 1008895936929988632) (lf 5972893719) (lf 5972893719)) (node (lf 2056371) (lf 1008901980485435422) (lf 2056371) (lf 2056371)) (node (lf 123709622493337) (lf 1130533257969762312) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805995245751) (lf 9076626823570268815372) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8707691955289546227748) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 12214362166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 963880277192015912) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 1130512369127571492) (lf 843877) (lf 843877))) (node (node (lf 9887797112474035109892) (lf 3473723) (lf 1153029265336959044) (lf 9887797112474035109892)) (node (lf 11745419407) (lf 7379400274593406222360) (lf 11745419407) (lf 11745419407)) (node (lf 8707854107422429315212) (lf 7822239241346715402292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 6778593321) (lf 1153059506604736582) (lf 6778593321) (lf 6778593321))) (node (node (lf 99516339658901) (lf 3195245) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 8855211860285916020764) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 8855392030659290234956) (lf 52232775720983) (lf 52232775720983)) (node (lf 7584211025) (lf 7969741112153366380552) (lf 7584211025) (lf 7584211025))) (node (node (lf 119307280507029) (lf 918841536836894748) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 116553870213150) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 1130494775330652172) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 8707601871202370748430) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3326223) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 2751782949) (lf 138546787147840) (lf 2751782949) (lf 2751782949)) (node (lf 4899512329) (lf 15033172008) (lf 4899512329) (lf 4899512329)) (node (lf 1876163) (lf 137999850012710) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3227975) (lf 1099008059235991632) (lf 1171471)) (node (lf 16308936883) (lf 10200875032) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 138550545711156) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68726792478765) (lf 1153040262265569368) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30238650343447) (lf 3309943) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558569) (lf 7527172387765978988572) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 9298240000213807661152) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 7969885227341442498568) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 13086752798) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 13690830878) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 882790748645785614) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 7305649324896429572116) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 828753596270444582) (lf 13355901063)) (node (lf 24741897609229) (lf 1135019269370642508) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 1080958476085624876) (lf 1679563) (lf 1679563)) (node (lf 827429) (lf 138001057972280) (lf 827429) (lf 827429))) (node (node (lf 9530605704) (lf 3375445) (lf 9530605704) (lf 9530605704)) (node (lf 93091568025198314593222676) (lf 8265042148516679974936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 13422362688) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104396091565) (lf 1130538762775740532) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118207768879239) (lf 3473791) (lf 118207768879239) (lf 118207768879239)) (node (lf 499755) (lf 138548935098396) (lf 499755) (lf 499755)) (node (lf 48934106603545) (lf 698139315229851656) (lf 48934106603545) (lf 48934106603545)) (node (lf 1103514964915290292) (lf 6789140486433576091660) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86441664369572064459407374) (lf 98966985670696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 17046683678) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 1062934734143586324) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 7305649325995941199894) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p31333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd04835525f8cd61de292ec3f10d0e140c207525b918a23948e151a185ea04b23a9c3fb08d246822bac69f04da1e5c1b6875305ce1dfa2b9c5730b9215d292cc61b0092088c0e685710ba213d427780f10056107c13b80c70165495e03180f11f7549563ab86930ce9494e282840ea4a30fc403584450a9248ee91c923b02e5493e2d7842f0b5149360ce903aa4971a4c29191a2a2070fe4881524980ba05cc0028090a48f066c0485245865648aa921c8c5127a1b12920c43f08ce1b2433e904aa47f00cc0178f84a47b0fcc216817124770c7c47052398d5615242165237a3f6018491ac93b012248ce4908848a463070c03880a486a71adc03a843c86a30d441c98352a45f018c0fc8170a45b018c0548010807b086401e522b84364872914c21b064e098c12591af0d95489e448922592b6216a911c6710cca48862af843ca43f004c0c3521d8d4601a4125521b8436040c0cb8325049605cc90cc893063f251c436431b863e0e2c18d52178c3610bc2b652158be6185431a512b810244aa909c1410bfe14ca908c6170c7144e630f87250fe933361f2913898e331d466683b918e131d61d783a9075631d20c6c18d1022202c637418d98c220146314189831a007c0c4520f86ca4822906c69f0cf61d54361893312ca25643c9520b8442013411b520995de0dac665520788fe1332902c5f30f07167431a477d8f0619743be4713804a0324884470f8e26196c38752038bee206c31c5201851247fe4b8889f929a227a8fec1f1021244228fdc6a10d9147e634b823e8a3b14742ed51f78eae1dea8fac7570d261dea8f9c63d231547c619d8335074947be1f0834aa3db04240c351eb8d1e12d438951e98b9a13324bfc2b50f6e25fa8f1c8c51279226e8f1889aa3cf1b24116c82b126500e610c8039050208b28f2c61b0bb51ebe3dd87b910411eae3d586650f5d478e4b6897aa3c3088c8efc6b904b147762fa918aa3b716fc2e184ca8c7b0fe42f985f5084918ee31e85bf0c7547662fc918a91870e1c46788c2915f258c45751d78d621fbc3d451d587f21a4c21285ff0a5a43ea8e9c1df03e9474646e895192ce25428e7c303029d473611282730055472e3f78824a393470c8d48092a35701848d551c7864e092a415c82b11b6470a8e2c6af23870fcc21551c185861fcc39a51bf838e0df28dec3f300da10b24aac94712a946ee18e837ca373088c35a8674a36f092c8dad1011081155e088855709f146ce30b84cca36320ac46d842a9113023c4448967108546be880893291f3248447c51ada32e23c28d5c3f30856023c8d4c8db12ca21028d3c4630896364a702ce8905e238128d2c96f1207258c48151a387f211b48d0c0490845467e33a87bd0eba176a445c965105108c610c888b046146761e783eea3370ebc3e3519987e210328cbc96511b546562e385d90971464e10c822c8f8f1ed43e34fd3834e066c0d98fd2a32301bc03a84cc8eb31ef43ac518f87e219f422b840ca31b0a4c1d2518b8c2e18d23acc7590bb500f6178867f007a08ba8c4c67d08b61b228c3c36d111a259445847778eee1f6a8c2c10902a116ce2fd8413097112be1dc86e90f9512ae25585b3095d460e2ef85830c591d1e2f686e10e8d1f763ee8d1b1a2a200468c47dd8fba35844028d5e8fbb20244078d6682b318043ee415382a6005c0ac51818442011c34a830d047945fe029841ea2fb0044417c82f105945ee1f287fca2f319fc116517784460cf412b517587c61fda8b9c5270b5145c628d85290bb545be34e873d0d9545b63cb86430d91147e28f85daa28f00340009146a2d70b8c1d251698bf612f28b3c2db069945960298154a2c7014c296815486231a4c02a8297062208fa8b0d1511165457e4b28932a2bb04240c547fd8f761ff245ac9471169456e1fc822100aa00aa8acc4ef0bb5455e34784b3084945562fd85da92af259c430494392ca250a41bc83712ad454e34b8055084145464b38888a29f1d5c3d6514d82160e928a5c1e30165452615e82b70749451e33e86c9224a103a8a2c9471225450e2fa914188fe12e289fc025031d44f635c8256821f043c0c2414b821206120a2c3c303e504e60a58139005504d609a8145005507ce2ff81f2a2771ccc26851398f76187c39987faa26f088c35d8258a26b2354899c95b10a125064ad8940a26317d425c512f8f721f72896c96711a544ae35d8256a25325044ad88d4920b25e4482490b92da226a484c929121520ee41d8908a247077c891488b91b2248444548798c0621e287fc65721fe2342891c60522451fde3dd87f6a24f1b24892c8d312ce24d2891c3c703e94486455896312dd44461db9110a23f25dc4b4511d86aa0e6c164511b844a089c1d251078f6a441a88cd10f07dd445e1d783ab191122a64b688a8a22b0ff41ff85da8a9f13ac2a751138dc60a22888c5f10dc61f2a887c96b1191443627c85daa2170efc09f90faa21307d40f883bf02a9441e2f887c8a20b051c0eb51038d26108a880c965111923364c183ef107f20fc466492b905624ac32b497f8fda25fc452c94d1149228e4bc88a2929713bc29947478e8e1f2c4a5896b92da25aa43ec97910f925de4bc8976a1ff259449550fd92ee25e4463487983be036c1e181f4907b20f443c41f383be05040f950fb83be07ca87cc4850995) (ReplayFast.packedGroup 6 0x4d940cd935aa6cb4d444258849118a248449e8895259a40a43519245245641ac19086b7229e41a49b1c67b0d914b3642588c5127a19349a883fb0446020435d843d22560cfc966464da076193479881b326b70004798464da6a20fec798884b0c9a231402c805f00ba016c49e902920023eec35d82bf087a4d4c966464da6a20fec4258849118a248449e88950c9a01fc9ad906b0d3e024c92090290d7610f29adc6b7264a490434e86a320ce4d6c814532d8436092a326c8491242225442588c5127a4d441fd9001239640a404086bb0c9a10f4966d32d20d5472e10d86a3259919369a886b720023cc40d08849124222dc42588c5127a210c4b383fb010210f42339241209618fc325864d0d3a00d436690670582132489b8fbb06420dbc39b882d23962b9c5698b0902ce038400851cb8b460fb48e5906ca6c325944208000a6a341649a88f3100c24d8c471892112764d8491f808ea6c73cc4030934ca6c34cd48fd90690cfa412c29192cb809e4b2a9a8d35120b14d7e8bb82510d6a0afc267535d867a0dea9adc2c126a54a868ae92a0a51b086c95c82af25194d6616084cea6ab23149aa53578fde1e9a9aac8e508554d4e03e82230692477a95dc2c125754b2e1fc86a123f649a433b92cb20c94a161909284a6a33cc4030934f90962314472934d8d42470a8b6c93d12c245b29a4c465044644ac99b83212692400446281a32697212c4389248a693258449e8321067e41ac34f916ca68f01749a191a12629458e8c486c9209619ec834830f22c54cde1119336a68b088c895833f20d6151462d5343806206bc048534181e600aa99fc54308594cf603f843ca21b17d421e801f08fe185c886533b8a4a072c2d540238102008c814927d20d14ce602f9339044640a299cc05f00ba40a48009337867a44aa99ac67b23f54a8e3ab869325454a7e35c929ea6673f8401881a701214cc63e18d68a65f44948fd532d8d3e49028f1c84b23c61b1a995d1e310954ca6399917aa62b040c0cc8172a57f071c98a45678ace4afa28cc5190bb54c9e26385daa64b0fec03f856b087932fe834903b1fc20c6c29a82f5197d4c8e2968422a643014c21184210a56134a98ec1ad05ea4c7249fc967127d134e23f85da899f133c2e584d2a63f1a1c284876ea63b0984193918701254c6e4b28856928b256c4a2531983ce2b0a98bc1c9262b011405253138a4616aa4a4c71b112e23144a45311a616024a987cfe120764c36834831b05ea2bba985c88d12ca210404552bd80da4af2984c8190c3218e2983c0f104a922e64bc88b9070d46864368947108d21961948523234241a44328755118a25843cb51a189f614942918fe120d2040c8d053058a0a00fc0965303a56a468c8255301835e141c2c652ff86820dea97ec6170c654a0e9419068a5f71d5c3d352dba5b64ae2214c0310852023297cc63f238510a642588c511ca0fcc214523b8a920ca491d52f7855203a297ac8db12ca243c2c6528980da4a2494952f3844644aa913d22701cd14e60dd80a48a6b14d42e08538a59301b496452f18b7e15b2977c09325134a2444b4aeb9fc240ec834831b05ea2baa976c1ab1fc14bae0d59062a5d3064c7f052618a761504930818aa4df150c1f9806b085a236c4b2890f11ba259c43081c724de3f84081803f0a0a04a41028588a5cf019c1f9854303f210b491e88df001e256c42d80e2a5cb0fe421152e383523f82970c1b720c54af6949809306424af483552df80da03f407d8f851f7602a415792dda3864b6e073922511bd4b662ff81f0a38f234c4b3806d238d4b5e0fc8ad2a5ab07e45c252d3807e1414081840f02e62344968c96510cd4b3e323863f259b0c9412552cb896a1092960c3f9009e4b02953c8e3254e1e5a95ac5250a4e4ad482552c98d5649c4049528ba5160242963c47f09a1024e10d8092a5330c9c192929920d54b16469850512ce24442c850ff8d9e43fa19ac33506760a72961c6670cd200aa938d27111c54b0625a8420a57f158c2ed52bd8ac2062a95dd06725731a9c8e152b78bee462a95ac68720d14ace25885daa5631d6c1d252af836a0002956c33306720e92955c8c512c14aa64b3892d0cad4636384870d0fae4632953c92112bd1da601a850324ba1da441bc83711b14a964b28958a54714b4187877ea543069c7f051c791ba4712356c62920d9025610d805f01271ab48e340018126000404a529f867e095a8aec1bd22b94a7692f8708a5371d5c3e78778a53315ac800479984f20e923cac7990c921e5294bc1d516014a560fc8fbaa527086c357824aa52313ec292840f20954a3e1118256a36f086c0d08325236e024a946c8e324e20922945c84b2513231447291c48d570fcc355854108594a1e1608254a50b0b9c1b652838eaa1e5a940c32106f549fe49d86c8a487490c44b527d864a0bd48c3922a8047004c011869324f7148c21152798d460c9491591af24d10a7614e8291074949de89688dca4b7496c44b52758026007c939c527061e055290cc21b033a0c94131816f2432092a938c921112949be0c881cd038e418c7f08543020648f2932c8e324ca1b0a415c82b11a149b635887ef23ae49ae3358734a4d319e436451c980fa40a403f90590d5e01c4798845100b206d48e45267a4c61b22932c9211275498e8cb8932a4c3)) (q (ReplayFast.packedGroup 6 0x1194831900100460fe421e86b70d7641ac1a88329039e2b5a088c96d120102ce798916d2052017c8b690290d4605c41fd80b30c9a418c79881af1fc2044480085650ad2104c82591631276248442492ae882706d48db4111835e3f84798864d20c604448b690290d46068c8db904b08261b2436592690cee19ec39b906520d21b4c91f80911092248444a9245254641aa209cf310c9a418c0d18412835f3cc43269063016605c48b690290d4614ec0d793431096231448a893d12c2163c36486cb0c42190c39b86ad200215ac83587910fc2201c412906c8d5b3cc43269063016645b481481af2686212c462853b122a4c048348849124222542c7924520d61e4c356516d82e20444059853b0c9a418c9a48f308f27068c3ab803126864d1c081884310960c844b388c523ae234c430893d20ce1a7412c904b0f26419433c87390d8d1e4e349929b0f9e13ec8fa82e7025909661f8867d24a505c6059853b0c9a418c798905908ea0fcc3508061085a238c46d892112ca24ec4209335268641a47f091fb231219dc82583f900a64c8a088c0b30a7619348318f31207606e4088817100b2017c02e805b205240047dd82230d7615ac15f906b04b20c848b688c5109600020b8d03b02220fec32690631e6206e405981710f2615942b5856920d61a7c8db904b0826458e0298e431c821b2493486770cf64194834852d084a455c959479381661934831903b02223cc40dc842f252d05c681d81110c9a418c79880b30a763f849a1884b10922314490889502e215ac835809322da191e81484c786424bca0b8c0b30a7619348318f31207606e47f093431082259443388491242225408890012482472c9a3810320d640a41908171044602048ef82bf2529044632690631e6206e4059853b20b211d41f986a100c210b48db88e311b6412c4908965127621043649269012219dc83292c1247d02ce32690631e6202cc3c991c920d61a7c08881bd0212131c03f933722ba40a4190821b00be092c44b88c5127a458a263d1c920d61934831905908ea15046984111a39241ac3c980b30c9a418c7988fe12352416499b902900be3cc432690631fc206bc8e4906b0d3e46dc82593431096231449e86c90cee49a483286cb0e6e19ec83486d30c8e2124490889501661e4c8d49059266e40a412583211086259c4308f851e623f840188e431c82079c03f83fb01fe131c262818f002e040408881290bb613ec8ab46d3854212d4369870d0f9e1b448b7d06d22de419a8d4c0610d5646a49a151c98f2602cc3269063068248d47f091c922b948d60598793068219348318f31246a416435b807f229e45dc83490290cf61a8c02f86c926564d0a91ac061269e4d0a3c9d0011e62193483181a30166017491a902900021a8c4258849118a248449e88950d92491433d906b0f2641a291ac64d20c602cc9a2905908ea150c61f47938f2640a4351884b1092231449088e5112a48ac190914f0d6e41648f5c3f3267d1e4e35c833f229d02ce32690631e6240ec0dc92a107f602cc81486a300be1e4c91a906b0d6e47aa91acf3100be193483181b901264d8444651eba0c646dc825841314161bd28dbc035246a46223c9cf31016640a402f86a325420fec3269063207606e47f09343109621244628921127a22548c48093209641ac35b928503ae263a209c93b1242212400040b38c9a418c798903b03720004966906b0d3e193495091b700fe0fec35d843d08ee088c7988e431c82210c4258967118a213c49e89610d9249a436586430cee19ec832873720d21e4c833916f20da1f3c3698f85082648fc08480530a5a00ac8ab8425014e121c24580c123d609f4263870b0daa02ca209cf310c9a418c81d81b925420fec8db807f0d7610f423b92cd10962314835869f12c224f4364864324d2419436587370f2619ec834906722de41b43e786d30cee24547218e4103ae104c03f83fb01fe131c26291eb030e005c8ab479384460b0436882590e6a0c843f08792a3d71d642ed811109f11b4e15091ea88271f3c27d85290a36104c2c887090c421b4c411861f0bb546de32690631e6240ec800805d248241ac96690290d4646da920c54524814b363268f3120c640ec0dc80010c9a4a8404083fb0d7610f423b822320c63cc481d81b91096231449e92850c7e1a7436690670e6e0b048ef92cd24d54cce08685daa50b212449088b71096231449e86c924d219dc33d906520d21d5c92a86d120ce45bc83687cf0f5a4a143bd52cd8f3a1fbc395906d23721d043479064a4d749ac3d3451d8a56147237ac0530d9249a433b867b20ca41a43ab852d24aa109437a8778a54319348318f31207606e482c8061269e0002924c2bf26b1193679893510c9a14ec2ae855f20d6400493d916d118a212c4389248a4f70c8419592f3205149260cd9248a4830ca40d0916d118a4d2a8b6c69f22d919369a88f310c9a4ce432693511e624d94800927b254241ac34f924126654ad610d82af0491490603f81c522ba0c8419e90290436092c44b88c5127a1b2492092b50b554a8693d935126ca400403f864d1e620d04950935aa4f74d449b2900100fe19340e283fb1096212496688c5124240a449e889504361a8c12583210316005c36492410cee19ec33e906924f6412a9b4c50926cf0fc420753659e62) (ReplayFast.packedGroup 6 0x416435080230c9a40040e18713209619f4087902904c6479a437c26301260d1e8d786c8821f3f84011864d2002070c389904b007e19f403890590d420fcc7218e410fae3eec42488dd11c6259c49088d3109e24ec206840f0d86122c284873720d20d1c39b8223004601c47218e4104ae094432c86630d6a0af48338739021e463483247d781f6008a1a3c347068603f47c281e70152129405e906504fa1a348c6870f0daa1f5c1d2486584460d2489e484984464aec95c82550d6a419a389c023249611b4575464da0763f8482c802302061e4c835864d205201cc389464d84c61932389d0590d721c4a3c9c3f324751c4e111825704aa0c8415f92bb1f7623840fc86d3928e21b40b746ada4c61b1a326c023239649f444b9069118a492c49e904b0cfa47ea28fc32924a1068e35083f311c210aa0a5c5d10aed008e798802304da40ec0a58061267241620a5c0231e6209b481d82652052052c04080b320d6068c83193372002151423282230d76095415f8fbb03f22f4c2178bea83473cc4011826d20760994814814b266e40040cd8f3100460994814814b01021aec136903b1c82390c2ba81a30612072c1be41a39e62008c13290290446052c04086bb04aa0afc7dd82c1055209b481d912b06620c8499b900107f639047f08103034610fc22f843d209614ec2ac855502e61344089886d090e251c015885d009e10a6073841381523e120d1cf31004609b481d82652052052c99b90010446020435d8255057e3eec8958321020600c40fc816f234202320a5cf310296418c0da814b20b21a841f98f3108a6068c29d842d11be256c42d88db12ca21040118265205209b481d841300fa01e42b98fbb011a193400182a901cd104e798802304ca40a4111826d207602cc2b9833d26bd052e2148fe11e62008c132902904da40ec0e5841320020cf403e814a88273cc40cd90590d420fcc7988453034614ec21688e1128e21b446d89651082008c1329029082601e47dd808d000a48ba209d0590d420fcc7988453034614ec21688e1128e21b446f895b10b6008c13290290446104c001800502e60c8412882a9057e039c7dd44299e6200c40d38413a0b21a841f98f3108a6068c29d81710859068e798905908a6008c1329029044609b481d81a3067a01f48ae82511fc24aec01888db12ca210420981910119104e798802304ca40a4136903b06070cf40c441a39e62416422986a107e6008c13290292002147c03c8fbb0606418c0d18543085a236c4b281f9108248f4002808c86073cc4800819b200210a47f08f31004609b481d851f0396007c82c82652052390c72084130a4a4594181830922921934835854916111936111833f0d72094a209cf31004609b481d900108523f840e5905908a6412c239803515fa104c2a4906a8a3f4004798905908a6008c132902904da40ec059906b0a92147c23a8d308a3f3cc40cd851e8b4f11fc26545758446095c12a83312291147e798802304da40ec2148fe1039641641f9845304ca40a4059906b247223844a3886d0a92088c720899d15fa11cc29280530a3e09541288659064210940b981010056054430187128a3f3cc40118265249240a2214cf3120b200c40ca8429082641aa214cf31032a114c2a4842888273cc4229802304ca40a4111826d20760cfc35c8253257605c646d896510820232059c223253d008e79880b3087e117c22984652096416483183f90046016402f805d2052400435d922080473cc4059845f20960fe4232906308a6416421f8e431c82008c0b881cb0a4a014c8bf84230cee197433086590d1e1a4c8329069082614ec2ae855f20d6400434f927b0eaa1e5c4ae8947112624e491586c520521ce4040928720cd104e88685a682e3008c79880b308be412c1fc846520c6114c82c843f1c823f840b881c50abe01fc99b843d20521a6c32c86b320ce104c44b88c5127a4c4c834867b0d8a1ce483292c11f0a16ac96c81a72631104e1fc807f087a086c34d824b035f0c840c441719e623f8401880b308ca418c22990592002040c0ca81710a761574835927b02e621b44a38847011505c679880b308ca418c229905908be412c21f817120d6104c04081ae88273cc4059845320b210fc22f904b08ca418c0b8906b07f210f435d81afa0524c2c9224171a6160fe435b843d010240a4351821b00f63eec0098e431c82092c1248321055e1eac3d690670c3e19743ae84c30a3e108a011cf310166117c82583f908ca418c2299059087e008c2928053084619640b890010abe4cf20b8cf310166117c82583f908ca418c0118525087e014c211869320d245fc22990592076390c72081a102e214ec2ac855d0aaa41ac34f83290eaa1e5c4ac896112ca2314458887108fe0db40b985db05ce0404301815682e33cc481d81a10166117c82583f908ca418c0118525087e014c211865908a6416421e807b01023eec81486a3239622344b2884103f2022c0029218804702cc21f8f3108be412c229905908ca418c81d83f91fc200c40d680230abe01fc21e86b70d7641ac9889028804740ec7988fe1035a00c4059845f2096114c82c846520c6400408180230a761574835869f065221940b9887110de23144908961116e1e5c3aa90690d2615d2011c0b3087e3cc4229905920763f840d6845f2096))) (q (q (ReplayFast.packedGroup 6 0x8c02286a107e63904038810924c210b447188db1242259449d890f0b1a13ec8c2815501fa47f418791570c061814834906516062c4c33d86e10d8508b64d289a9089e40ec13192c920d608b422786a123f64cd493486f50cee41a483286b10a5a4a6c8b7486584360fcc44688db049610b4190853b03151e56053905920c6113c011902900e6088c35087952002150c58485730d72095407d82a925ce3eea3cac0a720b2418c2278023205201cc08780451c8204243ca88db12ca243c432906b01fa1504584858d09f6461488485c125e121860fc80a901c91e560118073089e1a841f9842d0d5614ec83583490315029e011810f20b20724053843f088a412c1fc852522fe468c330868f066610360228071067304248c2802b01a6180c24184bc814f008c0e480a706671e5401140a7814e40a43c8903b00460724580846d2096268c09380450d420fcc7218e41021203f47c2803b06f60c8419c8333269a237447189671242234c44a893b2522103412686c3230a055425282a90e6e0efc83283a505260b42053c0230392029c3cad00101f616a2053c02300e60724580846d209626944d48127008a1a841f98e41021200ac05380fd1f0a00ec424879391ba238c4b3892111a6213c49d9291081a1b0c8c291fd0916129439b81e50c0a419405e827d0e1d1e46093802303921a8413186c91266259444691cb200201c408492bc8c9b237c4ad885b01c9049e01186770cfa4c0a087d059024e113c0878fe10d420fcc011864d038240049378543209610b41fc804911b62594487858d09f6141c83486931339193682c8127089e15e40878fe10d420fcc580846f0c9a40042a1842d11c2251c43692812629193632692ff20d5193601180491352113c2a086ab11ba236c4b38965109e243c2c684fb0a0e41a43498425091619323a0c1e7017d1c5e23f84bc824f008c8319059024e11148258049087e043c0e68713014a400403785a9a5ae3eea215c6b126ad0de607d8fba8347259c46e842a825b46bc36341278046043c83181cd034640a47f0905907e616a48008103160211b4825867d007e1c5c09390690a12103c58388d111ae16744b28947161a219c4318129025a0b9c1bc8321040a05ba38bc1030d420fcc21688e1128e21b49408172824f008c83181cd160211b4825867d134a26a4350854920d61d5c093906d045a1b0c39e874120ce4194358868d12b1049e2a4906b0046418c0e6837b064214ec580846d209600fc33e821b0d422bd41be82e7024e1b0c39b8717049a0aa496f90670f131ac43f7926a824f040c49a893312ce25944308867024e080c0b745a9a0b23f8401186a107e616a4834867b0e26412c01f85090f211c4e024846d246116a682c810f0046073435083f324962c04825867d0e261b0c39b85a9085a2c2447185610b2e24848358b0d12be0dec57a832110261e5483687e1104916a6011924b209619f482c86a1021e1c4c36181cd1fc200fc1f9853b06f60ce419987890b5213ec3c8c40f236223423c4c7370cfa416435083f30046390c72091c311ba185c4b388d3081a122c07e8f85094a4194346918d0da243e238bc6a124b51c4e01181cd1fc2492c825803f0cfa1a841f98e41126a24cc4b3896511a6236c207842d09f614ec2d480fd1f0a079c56185f903e1068e0878fe120b2008c03980b320d6068c831844f0a821aac46d88e112ca251c487886d0b1a13ec283850520d2412c34983f90092108c38980a306f51c4e190833d262a40020d1c023021e01cc82c81cd0346156e21f8445014a012482541a3821e3f8482c8023039a01cc059906b04461a841f9855b2002040c2a4923911ba238c47089671242251c496893b12be21b40b9832104a2095c35a90670e2e419c01181cd20d61c4c0d18b088ab7008c0e68073016641ac11186a107e60cf412882570d6a419c0c4853b0ab610b48bd88dd11c6259c490892d1276257c3898717a0d219ec3aa86c30f221c5c4d186568e27008c0e686a107e6492c4d18af1162a412c3c4867d0cae1c5c36141a38c3a45ea087d059021e1e4c8148713004640ec1319063089e3f840d1906906360bd40518c1883471a84831844f04c6257436592690e6e419457581a3128e244c2c886210c5241b43e7882695d7418c22786a124d241940118fe1116e412c02483f91c8213ec96591571f0a07c40f38b3692bb418c227822d8d4208b23c9d059021e40ec831844f1fc21a841f98023044601cc57590010206150c3c9842d20d6238435c895c95d7008c0399059021e1c4c831844f1fc2219483585410d56236c4b2890f0b1a13ec283850520d2412c34983f90092267605184228e27418c81d87132052098c56f49598da219d2389c44f1fc21a841f98023044601cc389906b0d7225648008543085a23844aec94710da4c54190825692b33f84389906b004601cc43248b7807e462489282588e27113c01185410d56237446d896712ca213c487858d09f6141c282906920961a4c1fc8049084a122c011864d81fa03ec7c28fbb006e079c05480be821f40ec7f090590d42008c08784452096492c834864d03864004081871320d622dc814890184c649f245bc023044601cc35c825501f64d62389c755065215240b98797255621c2326cfe12076008c82c84452096492c986410fa076) (ReplayFast.packedGroup 6 0x624093c6a30192008c0dd81c11fc240ec13188b6819340040b9903b033a008c0649001024e01ac0319059098e3eea0bac5c309a1049e05380c90d76008c0398173024e10fc1fd843d0a76400412c85591f7607e40ba886d128e2174039822325ee0952269c04907f61a4c3a984210a52146c26945598046029c06484c78d760dbe039833384464c1a12cc0a7098e03220b9c023019201cc111900104ae41ac34f817320c6073412c80a707f61aec895846b04aa0c8495f80a5087a0aa40788fe1005a0124021853b1f76040c8258f8501520fc4073885910be259c462882d12c248b432a879684b3008c064807304464004035806320b23eec35d930682e703240118223200205cc035905900e61aec92b825482e740040cf90010046032411180a700e61aec12a81730b520afc06441738192008c11180a722560c8403986bb04aa0fec12b906b2002151472081c71fc20dbc825846924b210f2064d001205203240b99063033e400481480c90666008c051825888271ce436143038b7a0e1c181891c84b305cc831802304b2071c7f08379020601a40538559004607e4917886d128e217407e841301c909660b99063004601a4053807504360962211c71b0c821b1212cc023014a012407d904b1f76116c12c436f87e219f422d92d282e7008c03480a700ea11ac0b98023257e4ba20b9c02306f2008c03480a7023241ac195821b00460734053846b00ea4afc05280fd1fc200b40248f850206412c0fc83f102de48b441788688193008c800902900d2029c03a83fb0d4640ec0938263064a10fc915888f112e22344498967118a25944a3884f122a22c4436842320c6069422d836f06da412c17380490ab2486c0ba81731fc20404002800f0416080c2c584fb083e1d4c0ab848b0cc202fc01580c91f0915661fd85590045108e800902920760c94131922b1126251c4368069014e008c08c8351249a108c0e48fe102061bd40b74423a05240ec1928af0824f049c8319001014e0fec011903b034a108c814821b0d46098c192921d112e231448a893d23121b24825867708d21d4c27d858d0ab314ec2a2835320d5108e8008023014e01d411186bb04aa0afc7dd855b0846028c01144238446029c35d802300ea095415f812720c640ec7dd9001034a4b5a12cc3f1004600b402280431fc23e140818259245a222c46841a3807e0962093d001024e008c0e680a7023241ac23580750346086c1959317014a3f840168049008603ec081904b1f0a3eec1f8922d032607e43698832881f1a7c1a392448347008c0e680a708d601d41fd902904461aec98b912b04aa029421e8fe106420aa402180f10a76040c7c28fbb0152039c42d895b10d624b40b941278046029c08c906b0d3e11ac433900100ea0fec81d886f065240a411186bb087a14ec2ac9317225609547f082c1057a0afc0cb810309a20d3c7dd8173090e0b8443488710056259c462802d0092010c416896120963e143cb83f10caa48b208cc46b07f615741a940a7814e046483192ed0046068c80080a7032239040228109024e19dc33d86790cfa41a4832904b0a5a0fe40a8842522ae12d48844127834640040848023008a01c482c811920c6113c09380a703221a841f98e4103ea098c81d80fd01f649847c28fbb085a02a446d88df12ca256c487885b081e13ec2c3820901c9103e084815123fa10362df83098b8613320fac6a110ca457c8fd41a38232418c0cf80a68233008c82c8119088a412c02483f9087e103405381911c821c4c05280fd2002007c0c98fe10a4a459420f85af02a20c242fa81f48233008c3c890010e26412c2118fe110ce049c10d80a720b21a841f980fd01f63e147dd80a9034600fc469882d081e0464008479188463f840c980a68847008c02280a7032210342119001021249cc83490590d420fcc1bd8321068241ac3aa8791254e10b23c8c023014e0644211900100e214ec8f644238046108c0378fbb0132156e0fc8bd28847008c09380a720b21a8498b846d01fa03ec8258f851f7607e401d80a907e6108c326842c8847086c1f9815d245a4d5441c440d814e416481d855b087e111482592e3004601241fc903b03221494211841f0cc21a3c206895c8ab7049c81d80a720b21e449714127814e064482c8023205201cc2ad81268f270124052430392522302093d0291226049c18188df12b6216c01180a7032203f407d8f851f764d74054900103f20392093c0a720764b8481d80231fc2011403980a70322416435083f31c82049c98b846d01fa03ec8258f851f7600ec054819d10921e4c800495d833a40024acc2e702a9244e0538913125b40a40c8935d03264002181c02304ae41ac053819120b21a841f9842d247214ec18190009227029c0d4903a90cf008c33d867d20d2492c825425780e602ca116c8c5112d043e3f787aa814f043c82c86a107e6008c0539063089e08b40e381bb207640042a1842d11c6248444a825720521e5613191ca84af008c039822320b21a841f980a720c6113c087822d037640042a1842d11c2251c43687950d72095c12a8321057e4a540ba47958046029c8319059089e043c11681bb2002150c35083f3085a23844a3886d038e40ec835832902ea1bd60fc8378845b41640539063089e043c3ca8b0108de0ccc11689a9089e)) (q (ReplayFast.packedGroup 6 0x245e9388654922b126c8c74913a0564bbc83949118916126c250904920ba23f6347841c91ef17242e884cc91eb189c62048f39882238c59848ef818600aa476c5f9077e474a474c49b007619f4893918e91c717e40f848db88c2112c82d48d9a316185c0ba442380e2108c469c8ab119f133c462c2c1117f1ad412a442380e203f405281bb2462002c2118309081a07c445f48c185ea2d2245fc8bf1fc63e1c815905b03ce098c2258b30917f189c2308c4116c2098c7ec81e71ef9108e005843d0672196435988bf2056098c21148bf8322002c313846111821cdc27388bf11e623dc131912d228a3f640d18591204a13ec97248c1801611840058c4304c640bc39f8d36917f30ac6208b850406462c2fc8b30917b18842d648bb8c2e481a45bc44b1fbd22b65798ad104062b02211cfbd205641cc03280930d46019444a885b0846416c22591c2884744044998891128a1a8c21e86b3084641ba455c6bb08790c268c586170611108e39f82af08451da6351921888bb11743b448a78d4648a244bc453246d1d1e3da87469127077c884486f8d4621ba446c6a72519222e1319278910b0ee48894883839649ca43fc05f263921ee03492ce90e30fe492a410b8216473a436c74d238121ae10c9178895f1ed425747778f721dda3e6c7b50f9908be10c822e83d7076c0f5440987e21022205c3f1081510461f8841083ff07740ff424d84360932123c21b048d10b61f9842c8493086c12447e98f6e1fa23f5c7b70fd51f9e3db87e690d31ed488847c98f6a1f223e5c7b50f951fb63db87ec8347116c0d14867919e21fa432c8cf10f51fee49487fa90c724a4493485f925223ba3c8c8c50f21215646288549097231442547d792421f5a42dc92111c5215e4a688ec90a3258c45547f992da1fe23efc96d0fbd213e4b688e8905325e4414484992f222b216cc94705b120e64a38884906b256c47a483392b6220a418c967109d13b64b284ec8fb325943ec46579262195a417c92f0cad16f648f85bc905b246c2de4829922e16f23fdc91d0b791fe648c85bc89db23f42764387917a0e1a3fac8bf070d1f7e45d838685b3229c16c4011906600423edc83100211f6641480108faf20d40084791907200423b0c66b0e151cf60ef92d88deb019c95c46d9839649d2369c59324291a1603f92228cab01b4949435387f60d4a2abc22123f100e6342803887ff0ffc2ab46478f7644e22d4c06d238905663dc8158807b09a401e458d87f245fa188c2210621162e03e91768227078408945698f7a1d8213dc22504f515963dd87f48ab71eec3fc45598f761fea12ac22304a9094e111825283df077c0f741f183be07c20fbc1df03ed08fe110823e847b088411e4239844208e211dc221047509461118250883f0fe420f442587f21092294c7bf0db1146e3dc87da89f31ee43ec443d87f610f2172c22705c9134e1ff84f8846f088411b44c78f721f7a210c3bb220d10761fc842086f30fe420e43478c3e4ca219cc6b7264909660409136824f0fe48a940c980ce01b47d940a78436489c124402387360e541a6400b8046002c82c80a700ce0de2005c00b0046032409393372076096423592e084b3008c064933720761aec00583fb00e210f42af92e082e74c6c46841278046049c23590630016064421792ed00460324094c07123d9049e0058023019201c4093903b257e3f840b9855f25d5049e81483fb00460324038812906a610f483586b304b2419a005c023068e1aec1b780c90016008c03883fb068e1aec21e855f20c615a41118e41024e44ac26881810b860ce405280fd209601147c281f108b63f840f38abe8673002c06486bb004601c41fd843d0ad2159499b82231c82390c02484d3261e0424990802b0d1e121c28e8339083d0d1e00580c9068e157c83181292076008c06481c100e2390405292bf0092010c7f0904b1f0a141422d81e715f64b6455f4429838201c43c94129819215ac835855f20c615a429d902900464a64094806506f10d2622d88b68253098c09486a31c82008c721886f0126116c44b904b118a134c4b09282868f002c1a3903b004605cc064434780460324005807107f610f4359906706a641ac814825986f2098c03282af012622444ad885b068e008a0b9c0710382029400b8186825339040118e430cf619f483484d32095002e01180c900e2002c0dd842f23d9049e1118023019201c4943400b804611ac831812720521aec111817308d2412c33e843f019201c47208e431fc200fc28281a311b2234c46b892112ce251c49d891110c6163429d82591f760d243618429001644ac12a9337260a04a41a1903b05ce0bd40f2906905824524833873d20da0b2c3e883c88693418c8258fe10a0a0324011869f0d3a41ac833825726a60d243998cbf0eae1ec2214c1a311a2259442b86bb0446008c064807104aa0aa41a3c0fd0851096635d836f0045049e21f802308d6418c234904b024e0324038842f23da0962125c6a304360d1c1254259887e008c235906308d2412c351821b02e63f840d188d91242225412c824d00ca1f5c7dd4259887e008c234904b0cfa1a8c23590631fc2068c46c892112761b0c39b88d512b6214401f82a90fae3eec01180fd1f0a02a40f380bd04fa0b420b9c647004611a4825846b20c610fc21783210192) (ReplayFast.packedGroup 6 0x1e4e4b3826312d916b62d6851f001624a469789268b5b16b403988ab0a3e002c3c9894c91230e241aa45ad9122002c211851f11b6247449685ad133922de2e586388b5b16b407e891a8b5b07e4031894d0152039442e88390b5a4cec31088b70326079c10a491d923a098c4ce819d03f22b1a48ec44b204d246e2258f829123147c211800b00ea0d4c497843d0d36246c03180a50092010c4908947015224741578d3301ce0cac91288909a67115c82a491d88ae414248dc7931239236e28f800b11b6246c697c04900ea029228fc0fd0a3d33c633b841c9797400c2a0900a975f10b447091450b1d2d7e1929288923340dc7ed83492079230616e81128ed30b84089451f8322108c00588c1123207240e68d2f175e147c7b98fb71f5e126c0f3876892c3180c0f84769881a07c48a08b5e8a3f002c21188c1123207240c881cd1a5e2ebc4b08063179e2f2c7c18f771efe1a8408181f92386147c3b488df11c23e3c7be9225063e01cc074816f05520c848f04bcb8016230448c8423032207240e68d2f175e25845e7849b17952c7e58f8914979710348a081f917952f3e0318f81209202a435081f90c9b19348e149619ef23ffc7fe8bd5015200ec24d8067017e2134899919711aa25825d7c07506a622ac1a88baf1f623ed45dd8fb2975f0d445a4806319e234cc5e68baf02d22f3c1f880a900762782699c967177625b24f0c0e513c21f6a678ccf1204934be4938d2f1a66018c71f84411f023f74054803703ce07e4072885910ba20c441c80bf09ae085271fc06320923e0c615803b093602a40fc80bf109a4c6c0724d339ffe11047fe4d2f80ea22ac490891d08ae33c23edd2250fb533c60328fdd206e040c0fc8768923b115c7fe49199182108c005891b12323dcc7db8fb11f7a24747dc806b0a862c8e01d86a1122a49dc2164afd8b9618d2415c03b122a1a844154afb80e62312579cf791ffe3ff43508067007620ac48a49199646071c00589191182246c21184cf06122bec04b88c515e62bf2591c8c11232002c48d842306122c8a65fc6271963126c657c03b122a1384620c83511a9246600588c11236108c03a8353115624bc48c4bcf9efe3e3c5e78f7c97770c941318c2696933fec7fe900b1ff219f4032886e9233002c46c8b23038e0d4448c8bbb00c62d24826907320562f3e33e886e9777400c8058ff90c4e0c9c6784b239646018c5a4904d1f0e218401d817312292d260fc8627179d2c8e7bc90031fa22f547fe80a9034600dc24d8b1fa26a02fa48dc46108ae4132460c049123623047b98b1f039207349258faf1f6a3f0c18d81e705ea2d2439e81f10c06107a58fc4231182246c0058fbd1f62064448e8fb900d6150c350842d11c24514313858e923b3ec41a98fc50a8a34c2460c91b0846247458f804903920734925840d03e223042cf8617240e107a460c8c103f22c8c5e782111775230618d8fd11ff640245ea88c08d9b107420f86930a6518fe366863f0d952ece7bc85431f0d2c7e48e8b1f038e0c245d94c2b9f06079c7ef4bb38016246c2118097099e2ecc4628afc97670194005840d03e22ecc2d488df244a21843138d2f16c2150c5eacf7903ce3f42430cf8710c2400a5d9cf8315823f7c0f38b60963f247458f88cf80e6233a58fc91d0612247448d842300162bf45798afb9ff640e457d903c95e72bcc19290030c4e098c6204afd9ff2409c57d902a95e7098c5794afb8c4e150c6974af398824a245604aeb8d1e1c5a560c62720b526a681e8263205525e62969102923b246c024842300ea0d4c455892f087a196420e847f09a2187c48e81c9039a492c18d835113522e145d78bd5179a2bac3c79044923b002c211891b00ea22ac497843d0cb2012420e847f09a2185c5e9896d03f2401c48e82af059a32c248ed00720061cfc3138d329237108c005891b00ea01cc4bc491b8322108c005891b123a24a47d881c9039a492c4558faf1f6a3f0c4808fb29237108c005891b119e25e215ec22300920fe48d1841f0cb2095494782bd056e0d3c170802b0906452a4d1ce3d1c7e176a4cec44b1ffd25e646d81cd0896268a48dc0490846002c21e8353115624bc332865925ca10742fd847f09a212f42e486171582073495f891b12f21cf42998af3133a07e457d832b08c241ca57dcbb3163e2ed40f385811f0d2bce1b9877b0dfa1c1c16883e122392b061a88ac10392492c39e831b13522e345758ffb1efe3f6c822902303ce0cac58f4aeb976e0d6c5d549a986a2259c4d4896c95830d4448d8919135325941318c28934706447ff88db125a409c0e4924b1fbe2404830499d88c2400a4bcc4611fc525b60fc8ff892cf07e47fd4965864a0c9c80549638fae22524b0d2f92331257e0b980e48847108c00b8071030e02742114891912209324aecf7d093640924add1251261253622584572091251e22b8f80928b24c433e803f126a44b49b34423a462108a49ec91f0b5123e647c893a926319f4363492f8d6610f2496c44b207124a62258fb8924f115c7db492188ae409248fd1ad09cd108e48f83090016236c206842300e2029407e81c103763dfc81e8fdb03e2079c3138b60923f108c038800b087a22ac35988d912320704052491d88c23ef248dc461205524668208fb5207a408c39f82af0c4e118465782cd1a65)))) (q (q (q (ReplayFast.packedGroup 6 0x24cc03289a9207a223431f86c9122641bc3a2867b20ea108c83840c9812605742bc846f02163ecc7dc86a30192057421f800b0c4e04a47d8819f0a862eba094c071001601240ae843f0c4e470c46f88e1232e20d48a2893309c205bc2458fbf0d1e109427d85910b0e06dc0d585411f6a3ebc0948fc482170574049857908de10fc005810b204e019c35091c311be23848cb8835228a24cc0b7902d0d1e012431384e10916109427d85910b0e06dc0cf81ab0a82408c7fc8fd9206601c4094c34122b9042e0ae80930af211bc0858128821f00dc3c8410b8016057421f89210816012427e853d0b52237c4708835228a139c27087370e7e1d143a1848b081e042c0cf85430b1d042e2bc8e0b1c12401c80690050d1e1b4421287090e1a13ec29587d305420a4c2c391d31796042c087833b0749103e2078591033e06ac7e8453d8af23ffc0fc819f06122b4227ec6270015102e024807101fa102c2d488df11c220d48a2862709ce138439f87450e86122c8f6840f0b22161c0d585411fce3fac7f48341021d103e27d84250d1e1a4c7f2850720ed102e8f68f83015215e45608065043630ac7ef81ab006e20ac36c891109161284487905d0b221a3c10bc4fb084904a60ae80930af211bc490812882df19e43a186c28253002c0ae843f0c4e012410b816f207216a446f88e1106a451427384e10e86122c81f868f084a13ec2c8819f02523fea0b7c57904c606dc0b742178016057421f862700ca086c2bc840b013203f40b7826320723f6c7bf83f30b5202a401b88e50f22040408181871ff505be1848adc8127057421f800b08d611a4049902b01fa189c8128f7d12ba32ba049c15d08d211ac21f800b01263ef47db80fd197e3dca05cc0690f29024e10d815d08d201d4235800b00ca024c05c904d014603f47c3842b02a2234498d88608173057421f800b0172248407e853d0b5a04540328cbf1ef236e46da819f03f2085c98d92d101ca03a4007824302dd085e313819f110223c44878217042a13842c8858f075a17bc0f5848d09fa14fc20747db91aa20d431384e08b5b03f40d18cbf1eed14f603a91ed00ea019410d80fd02a23ddc0d1c6270356068a0a8c3f1015210ac01d891111a102e6032821b02ba11a4235843f001638d471c892101fa3e04054884d1ffa16b402281f9033e189c072885910ba4c6c41c914511e208542c8858f09c2139c0f285eb09f6151429e853f0172123c39f874502a241543fd905120ae04043f7898122fa1f9c55845ad8b5a3f740818f81006e02a40fc862703ce039441587da909b01d48f6807501fa3e047ee80370152019410d86270356079c36c848b0942413c4158911109a23c448780bd09ce164413e87370e8a141c38790570f9e414a415c98711c6268236cc4e1017e215447d440f905221ca0d1d2c50345024e0ae846908d610fc0058093124203f4207904d10563e1a207c0fd0db223a403286a30cfa4624125893512660c848969101085609247bc82af081e3e2c7c7810f0c4a3e42474cffd03f2067c56346d980ea03f403286d911d124463ec8101030d1b66351867d23120d241258935064244b48ae86d891d301d407e81870c4e04247c08fdd0356079c56e88e31575024e0ae846908d610fc0058093209a1a8c33e86c9126a44b421580fd1f0d024e005815d087e11a4032846b1242024c47480fd0d46244449a8933225a4404996892908563de41928f7e92533ff4192903691d301d48f6840b15bd1b662158f768127024c5a483510db240dc822840f8cfa103a36cc965034a2b5a049c07501fa47b4351806511d2102c4c881870202024c36c8349064e3fa2049c065043641547ee8f81012602a401b89629243028c0ae491d88da412248dc62709cd1ab68e1873f0d592446364863f0cf619f439f87451222414a48cd1c70855245635091c30cfa499a488d0510846415a47cc67d0d9123a6351891891a717d425b48bd9f063df47c085a90cfa465c49991fa835f06bc944482b8d4623a236cc67d049518963a2862509ce23e431f440b88163f8c0db8fda881706a40d5903c82e7039c0b9840a82bb057403988d28b5b3f740cc904c8a3f3dfc4159036827704ec089442b80762452211c757085505760ae8fb308463ec42d6851f00161b647dc80fd12363dcc1318fb50b52237c41a8b010326067c7d78fbd117a138424d933b1f6d1e4e29292e48db301a403a8353125e3f147e0873f114e3ed407e92bf014a3dcc7d780491f6e064c0f3849b157e258457c415d8a3e03f40ae85ad0846002c48e806312221b644b68f7d0d4202a432646d98016108c28f85ad02ba247448d80fd12222c0403185a911ba237c470912d244a0c7c3c9892101ca03a4001800f0152090c0bb8bb303263ddc95f86d90b564cec7c684fb179e249e33d9366924316b40b08d308f27018c3c980e5015206747bf491180c63e0c0fc80a9159a03940c9819f26363f7c82d88f1008a244445e84e0923b147c07e815d0b5a108c0058fff1ff22bcc7bc80670b52012405488df244a20d40728b010412139c2708743091623f480248db89c61b1c2458cf082bb16b428f8423001601d4052802d0092010c02288db00c624740fc8bcd13c605744f080a903263dda48ec1f91599246e56d8c3f02c22e1246dcffd1ef22f54054849b163d) (ReplayFast.packedGroup 6 0x423c85590790f22007c040807d00f2436480e8fcb032a02a437a8ff511ba0c2c4188237029e09f40f280bc8f231d042ba8659047a08ec180828f22920e9419b82508c9b00dc7b78eef1dd6193486c826504da09ac84790ab20f21e2604086bb0aea1d0614b8307046d1b6603d80371ede0994199908e8dab1aec12a464d806e3dbc0b8c6a700c200bc0b891c28b1f113487042bd806e3dbc15e826b20f114fe01b819b1edd0af601b8f6f0a7e42ac15e8265211d14fe01b826d1edd0af67778eeb01cf039c14c823b2416196432d83010aea452400e825304f60cdc1d240e7860e039a151d199224a1b1a034c069064a4cb2116c58f1269068e0bd8112833f13bc8f241518bf61c5a081c5c90c69039e151823681271a5c11e4037a1c200dc07e809308ae4322049c0e721d200dc21f8093211e01cc07d80490e2602940e6844b057a43642ca88aa81cf118401b40638d2e08ea01bc03701f6024c467908e806f14fc07d8fcb21c2024c84781511fea00dc054807301ce189c874846b1156157c80e8063020607e44f189e081cf05447fa81e701f63f2c8708093211e00dc05480b500e61b64245849b21920124234841f11561cf43698b60812705447fa80fb1f96067c11690e901fa43847d681ab03ce189c01b80e721b219340d1901d012607e442988390429193607d8fcb033e438407e8fad045a43a40a88ff50356079c313803701ce43640d188f30c9a070413190aa8c9b2afc4718afe812705447fa80fd1f5a00dc07d8fcb0152079c870819f012602fc864848b0092049c20f90790e7a097c59840e7815201942d488dd11be24f441892250e6e02f4073827d0c830aa41684549853208ea27ec4fd0a864bd2116c19f045a11b423590c921b243842d4854911b908b60cf81511fea03f48708fad045a42ac0e68641032640749188713008e432425d90790936097c61d46419fea3eb40f38adb157e097c0f7907907860efc2d6c047046d08b60a88ff50352067c07d8fcb04c62b6c0e192d52039067e870819f08c243a20cfc1511fea10fc225845721b2432403a804924961c4c05290f1203a06440e6890121550546022815121d207240cf90d900ea11ac052419f82a243a407d8fcb00ce03f48708fad089608b48478afb033e1bd4877422d82a243a4870844b01f63f2c07e8fad00ce16a40cfc0a911ba237c896922501ca07e480e8713085643220a8c0fb1f9601140cf901d037616b486c80fd21c23eb4313844902a2423c57d90ef0dea237c41a873f09cd05462248067021206ec03880450d5e16a406488e111ca126c8a2822d219206148f683210a764cb412f90790d2e05422d6c07101fa43847d68627034602922c7d151045d068e870843f08d232c4864419fa1c2189c07d8fcb03f2067c031857908c203f47d680a903464364350864c834703ec03a81a3211e2bec35d90ef04aa1cfc166858f085e2f422c7c0751156028c46c8b0a834701d42c784690345163e120815b257e42ac1a88bba8b0f04fc1df860321f5068e87090c921d2068c33e86a30d9224d42a4d12d085614fe07e8fac8a7b01049b3822f09f625620d1c25f04c641e4855804703463fd418580fd01f608dc7d68fcb04fa00ec054849b085644d406044c18d46099412444bb8976170c26043338d760cca295c67d265e10aa290c6a10896470c46f9197106a24cc46d42c7858e22fa28fc95b08551466290851889fb01ac8f54295852a1b540d741738152126c0b944e185b60c52211c6b904a909e613c8674881f17242e884d08817449431f433b926a1b0a18fc5cf0bb21332074c52d0849003e074800f00e6231421384ce849b198c38442178dae06be057827a81d3057410b80e9001e01cc21f800b049a231407e905f035e3e0a126c073087e11ac46280fd20de06bc7c34217801e01cc07e88c5099e002c0ae800f00e62314313843f08d21aec12a82a9042e1a7439f84e711e220d44a189370e3619043614217a0a232c47c541af8e7e10ac24d810a82ef449436141518192161c2458216825317cc8c5410f8932463a085cc4109c503a6074846b123903a682d8469209903262d491ad09c1024e01f80a909361d02007c15d0016024c064800f1f663ef47dc846d1f6e10fc07e89191ee503861f183a4801f0324049815d087e002c085846f001e409c81280670d42470c46e912d085603f47be400f887e04a4087843f0d460fcc2d488dd11ca237c91291971266038421f80fd0b52465c49988e1063e237c91288dd225a01943518af3179e10ac33e86c323f607e439b873f0e8a03a40728f8b1f220aa4121800f02ee15243c48f8e81c30734116806500e203f40b780e101d2039415482af015236ec6db8f891f161d2c1be82d1077a0dec14992ac81c344b4032821b030e06248f6810106420934070917d02a23e0401f8f7682a310ac01b8fdc821f05442d488e5045a0194351810f01fa147a087c065021e1e547fe415180ca070c07e851f04c606ba094c0650d4610fc824810f207207340948fff03f2054407e8f8282a302a44af842a82534124032821b00e203f40a88f82821f19f413186c9126a44b421580fd1179042e21f846d2056416c10d86a300ca0fcc2d488df11ca4894085810f01fa2182087c071038203f47c380a9030e47b4080810f1fc5042e81585a9232e)) (q (ReplayFast.packedGroup 6 0x3dbc02c800101ca423c02f80e700a2042411e867703e907a601b8f6f000201dc80e819b000201dc03d90d9006e3dbc229810500b2039484781e9006e3dbc22980e700be0c2c10bcff5006300c494541e9806e3dbc000807b21b2004c073823d0cee046e34b90c9006a225a082c05900020394847901d01ce2d7c85540e78002016408280e580f20b1a000c11b0001023635186c88003023401b8f6f1f96016c00090c9006a023c919893b11f2039c351908e819319ac3bf40bf809603fa046c0371ede1bd4000c0e7211e00dc7b78fcb00b63ba4776808d0236000483c80330a42022e33f80330d46016c421884122a24404435822f09824cb416a83b105560ab4001c8b911320a22000c0e7211e022c029811b017e43a43518525006e3dbc7e5805b0d2e0cc436592e50916436421f90e10b52237c47291ab01924894425800301ca0824000411b81ce0416847803704ca3dba05fc0371ede119405f8037255e3dba05fc0e7211e00dc7b78fcb00b62104919910112761a8c23280bf265a1e4c08d90aa817f48cc49d80e7211e00dc7b786a308ca1b22046c08b00a6039c8478fcb006e3dbc13286a3020a25e4878867b017e43a4232808c817f022c029810512f243c433d80e7211e00dc7b782651f9602a4017805b0a4a4b9420f8697091641e405f88430a4102fe01b8f6f005e20c48a880bf0d1208bc0f290ab05ce072c0a9410581ce423c01b8f6f0d463f2c132843f00ba2104880805b265a48cc49d811b020a42aa08dc0e7211e1a8c01b8f6f04ca022c0298325203a1b2408486770cfe19ec83c90f1062614b411f833110f2055a082c0e7211e00dc7b78fcb0d46099402e92331276214a045c0e7211e1a8c04540bd809a08ea045c0e7211e218485580371ede3f2c02d8ff5006209840d6808b10824404996832304920ab415592331276211c45a884322a200f483c81052192015434b90e108c6046c1b886c905ce191405e823e823700dc7b78fcb1fea218485580e7211e098402d8031035a022c4209101265a210c8a8803d20f2041486490e108c61a5c02a832304920ab415582a9246624ec02c87151dd23bbc7758eed0c7e1b243a286450cf643d405e90f1047e0c44182811b016a085c1d283e90fe61fd43ef889f12f60a0c3f48c9c823700dc07f410590c242ac01b8f6f1fea00c4073908f04c23f2c02d81ad011648cc49d845f11f102f601b8f6f1fea00c4073908f10c242ac1308fcb00b606b40458847228a210498d9197108620c410d8ee91dda09f414c8fad0152030405e917d0916126c247849f03d2041408d90c91186049c2de843f0b52039486c86110c1a119c2c490e890c33fd4073908f0d4600dc7b7826500623f2c02d864d011e48cc49d88f92192214e36487938cee19fc33d907921e20154440475b8d2e21ca290c521011d14f6345853c8e831d6c17246d980a21a54189823c8daf013c20f46cb88ce1e4a198c69700aa1092183c67f10a5039e02c86b5006e3dbc7778eeb0582039c12a8253003a004c136826b215641e419b83310e820e9414786d704f5039e7e580371ede0c1c29080371ede016c02e8fad01ce41e4019808e81cf016416086b5006e3dbc7778eeb0532013412a823b01ce01f434b90ab203a43240d0803501210c1e01b8f6f1f96016c183410d821a134a183c0371ede21048cb805905821ad412a808121b2114c9a6408d90c20176017805b011d0166365805d203a19341838fad21de1a7404680371ede223402c805f00c2423c00090d921c21cfc28f90c90db2157c23388aa911b193401b8f6f060e3eb4017808d011d017632680371ede0c1c7d6802f011a017492386cb8c9a43bc34e808d246624ec870873f0d952206186823c90e70154972485d805e1a7439f8853a3c6023a326c0370a423dba183c0371ede0c1c290c46321c10c1e01b8f6f0a42016c18345218a42214c83c867f0c9a43bc34e808d006e3dbc43080908a43214c83c867f21de1a74046852110ba2186919927e8a43148486c80371ede017402f901d211e06cc99b90aa90bb19340468037011e3dba429c64d011a00dc7b780f91f96016c4294859806e069c7b74853811e0134919893b10a5215615784c08c9b00dc7b78033006a41e4864869705321932290d0ef0d3a023401b8f6f084e01848e191ab11be00b40198035006220d483c90c91fea1a5c870873f0d5a138c290867b091611d487885270849214e877869d011a0a6411d86770d912136292858c8d5b1a74356483980a625e2415c4c5264d1f9e185823c8d130bcc34447958d164662344c689045d1a9e353802f23551e4624085288f1345841b646d9836a43a2326c0371ede00b4019823b20f115d60408574860f03e47e542bd8d52017c157808f236a0922046d0ef057a00b400980371ede0994136826b211e42ac83c805500a201348648ff51f5a117c04690d900c20c1c80e833d04a20aa415f8fcb01524b6a183c0371ede06540b8408d8cfa00dc7b7845f04d641e413690ab04ca423c7778eeb0db24cdc35d8fcb203a15d402d8195052e0c1c046823910861a54896936921e10af687780371ede3bbc77582bd1f5a19343c8907904ca09b4229908f21561e2486c458f8b1e43623c8c03704d63dba37ad0c908b24382326c0371ede19340c8802f1dde3bac132826d04d6) (ReplayFast.packedGroup 6 0x128424c8dc0979b371c2528e928eef17f41e087769797150497a86aa829b05340a0837497770c3411c4bb38de61bec33a4baf8d1e1a342974b7da246012c56d4b4987f20ff425b4b1f8df21bc433a47758ee61dd433a4b018cca19643bf437f8d2620e497280d903ed0a362e885cb0ae10a1e146837f050d05762ca815c8297186c0a584d4933f082c4c6498b9316082c4cf4affa17e118c7ad40f799fe03dc5e9820716012be60778439099d1bfe3da880f0dfd2bce2f487670f9a4694287464d878e146a287c4eb0afe143a07bcbd301ee1932494c60512512b6e3028af894cf04fc18d499d8b7e170c48c4987875624f24becf3504ca40b24b0d12105fd22363028b488f27050439e4789877e2582393c07b087912be2f08521095d0fb637e84b681ef03dc67f43e98e4e2df207bcbd30f2603dc69d878917a603dc1f485f907a2186459893090c6a167c69c911715e634da1f4c5f90b1e2d841f683e91a76186459893090c6a15e42cf8ccf190e34c469c8d371a5a1b8c2f484eb0ece1f2c4b789711206227c287811505e22bfc0f846ff911a1f2a188c7a5130d05760a0853081ef03dc698859923b103de5e98b61199e1bfc3c4853b02ba34b40f981410b3e0f1c07b83651885057629d8b61199e184c1e881dd09d60c443c2878f19e6057469580d32246046c4718d3907160e2440285e911f20d3c4b4815b037621f40ff896781be03fa0aeca6714d6321c5b08ccf0bf247642bc89671a72448c57c80c3019604c40df802b06a201e411b8c4306ca05724b3c5e70c261edc2fc81dd100a1d9c47c896912de25dc414890312f211e42878715022a185c26590fb09a20e2c1c4807b13390c465338a6b16c2333c2fc83111a72448c57c91d901a6030c06581311a5600ac2bc85e709d61edc4b387eb0ffe48424b3c97b12fa1fe441d84790a96109c5d74311900a17a418888f882bb08ac4b38fb481ef0ea45e983d116c217e437f878903ae07c402180f7046e2b6c0ae8b1f191208ac6224baf8c2e03bc2664b8587c61eb25bec3e50ab11bfe5e986ff0f262d862fc910a969304fc57c46ff97a62d2437f4b5f81a6448a5a4c5f70f2621cc57c4b318bee186440b863895f30f1c87d49118bee244237fccff06ae1e2463a8af90dfe34e458fc789190e17e45e983d1199e34dc621822b261234ec40283ef1192242c4548aff11c604540a082ff0ece34b257fc0b501a60a343748d2a8dff1bfc5e94af98f122f4c1e8820306ae2d8c56dcd39190e17e439b8c7515b6167c4684af3990e2b6e40786e307de23244b587cb0bd234b256bc1cb11c52b3606981f095831ae41294abf8872481a4f1c6150b3215c42e0863493c301e412849a984e2090c15949a186722676455834c921324244b749918e3225e24c3c181069d25e61ef86130fd925b617488b892cb214417d4963890e452a4b0c13f03dd2196348823a876f0edc191876710ca25d449640c98d1a0324386495f8bda1f2a3aec75d09a522be45c88990509229603e82508feb1a4411c432d87ae07741c387f5115e229419642b184860ac24aec2ed03d5256e2fc921092b317d498444ad895a16e4316494d84560a141c282fa928f1a5434884c6923b247417f493d84e20a22496c6e90bda1f32494c3c7225d249e2f684ae92430f1c0f9491d90a2227217ec3ef07020bf248cc72901e21342489c43b099d244640d9210921f1c543f649099206143a46ec48711b923ee1e987ea91f30ed43b387c88f131e245e948f3878603440f78131027a0ab42e1809700564734478c0fb229523a62fa863491bf033446f48e586ca0fba470c7190fd9237e062802a91bb03ac8a548db8b9612f2468c63b0c6a186440f48bf891a142a45ec68f25c922363fd897290ef44643e448738396462a430c3ef221e1f2a163c2c7094d216640c863a90a7186440b863690971a4c20e484784a6096439784ce90631ad4129468987861a223c4c78919fe0f0c37f47938dfe33fa3c4c64d19fe1a2437fc20316c51bd640d863a8d1317e4156464d9a6a082c67f432d865a07e4158464581a2448a2dec5f72421163e2cc918a8b1317cc29fc59f231514b637f912e8a4325cc431862c898347fc142449f829a43ea247c6e916f90c1605d830486e31e3c3f5430588060c8c18284aa86470ec42f380bb062704940f54311a23e1faa182c85710ed0c0e4848980858f217c4b942b58d2a08e2156c0d123a50aae297805311f9085e293877c83db014411b41e9847208dc32c801304a9046e2fc91d2820b011c11d40e78d120bcc3c440598096055c0ef81ed0bb500de2758302806319fc019884310824544880886b045e13041d882710d46017c2608037265900060008059099200c201bc2d507aa0ad445287f480634364018907900b20004072908f0d5e193401b8f6f0066039c8d540318002016401b8f6f006213242c7403180b2000401884c921b102b62848926806300dc7b780e7055602b40188ff500a21b6418590f1047a19ec08d40318556016400080e5211e00dc7b7805f01ce00c2056c2ab00b20004072908f006e3dbc02f80e7020a085c0f480e7000200dc7b786d9021243c433d8897006a00bc8648fad015a456a155c0371ede0aac0d990aa855700dc7b782ab0616069c7fa42ab832214fc80e82ab10b23fd2155c1e9006e))) (q (q (ReplayFast.packedGroup 6 0x33c40cc825f0baa485c07b84611cb902462ec85cf0baa097c7068afb016602442bb424183c2173c2ea818504be383405992f30aed022e07e81e1030e36c412f8e0d15f602cc7108e230d4a022c0fdcafb0bb2173c048c6d5057e1342045c2231b6a384c70b844501ee022c1b782551bb60aa40548d308117027c343405d808e023a00dc01b0da217642e7804381f6134200dc1fb0036010c0228047009201742ec838f0b9e171c1ce84b90c721d3c387837d0f9e0c7202ec043008a012404f80fb0bb2171c25c80f700ba064c045819303be371c0488de48117262c0fc8ad109ae2b3a02ecdf508ae37e200dc1fb0026010c0228047009217642e785c7013e03ec16784b90036196438482410f9e18e41be837b0eee16bc04586b701660172045c15b072e0e740454241871e0e748dd408b86aa1aec18f401b83f60114023838f073a006c34691ba80bb0174045401b871e0e7438491bb0032006c3ba837c83f703ec0b481e303c202942e38bcf0056173c18f846b03f508560f081e31b8107ee31a898483b303ec18f419984be39820b4c5d90b9e4642048c1e71a5501762ea85c70a62173c0ad856f012202ac0b4805d04be39120b4c25f1c7902ae12f8e368123097c6f6408f85362192045c5d50b8e14c42e7815b0ade398472c8e551be201762a1850503322c12018c0311d89016e0da8090806300c46e780fd1b3a118c05583f90062373c0278241023a39946ce864b02d237a402d805d1c8e00cc6ba81d90116023a08ec1e103c6088c040802a815705a418f805d1c8e3a74345804107e2171c2ec84b702d237a410c80311b9e35d40ec81df03c603f46ce845900b6192c04783071086211413e912d22a220cc06e879526ce08bc0258497091a0ec46ff850105da0484092811d22fa02ac001828903f6226410a86231051192e0b4805d1c8e17642e7825d1cca0204216c8c509a10c1e34580411112464a120c5d90b9e13340b4c03101f2373a053c0df099901760188dcf053201342ec81df0b8e078c06e8063096d00c602e8de90062029c2d48e64806300c41838d9d0bb2171c05a84bd087e11640938e9c814f0c1c6ce82411a6e00c411083071b3a01746f485d90b8e02d425e81e103be078c0b4915b1d3a126c5038b33005601440534169805e017c0478841232e4404421821b0bb2171c05a84bd03be01ec03b8eb31c3e0fcc3578655085a05b40b48b87162e02dc8be4031860e3674017805d1aea0764723846304d619fc3258e6500be2174018808e8c9701746f485a9857e01e446286a6860f017407d8de881c707840f18d8e80bb038c2ec85c7016a12f402e8d9d0b9e037c26681651d3a126c21f846b1daa1f6c21540e38bb2171c05a84bd00ba36742e780df099a059474e849b00ea0fec0718e6503c2078c183802b008e391c24d825f08ae30ea183c45714c9059603a80491b6a11a4330841c81c701746ce80df0bb2173c57d84d0814f079c6ff405d80ba037c2ec85cf09a2037c2ec85cf058238fc266405d9a6e118c02e91b50152016c73280a71dc6059470f802f00ba210c420912d232e038c2d48eb324560aa401785d90b8e02d425e8321064a0cac741800108563a743258e47060e1cdc3a2926d1de1192e2e385d5024e015434b833108ce091e440823d061614ca0b2ce6500b634dc231805d10821a8c880932d064221048cb81e10b523acc03f8d2f031d029e15786a9014d038e10d931b2202092412380e30c9605943ec430784ba118c35183069a6f09947324c3f98824662615c20517792f5633c82650d8d1a9e2ec85cf0d4d053e2ec85cf0e9638e40a782bf0d4f38fc265414f8b8e173c3a78e390c721d2c39b82cf01f6053c0ef86a71b8e3b247688e5d1bbe00bc34e805f1c8618a47608bd51a6601ec61580531bf2079c597820b162d30ae23383f903c2078c0158687117a34dc4c24bd597aa30ac74946a788c603dc61f8dd71df2390434e851f1c861a9c75386271d7a119c76f4c3f88c618ac721826504d639a46de8e290d3a1a445dd823b1cda015433d8e550c4b1b0c892842a829f171c2e7863903be17546ca8da91b0e35e431586251c86097c6c18691177608ec0a78da300aa30fc6bf85090a6e079c5b64e4383be36666188b3504062e22312cd9503c2078c6cc846101ee11d423b807b22b6360c12f86249c8309947394ddf84ca39724eec5f107761f2a4c5c4571bbd26160ef898b136e261410989c29317262c4cbc997040227724c5c20d131538fe04086d49197227c4654e398e9617642e784d09c6b11343534e0b81ee382c222845b1d5d382e747844f1d2d370632f8661005536ee22584571d1d36e61fd84ca95e704845794db583c2078c1fc80490055363e11080470055053e0f081df00a20c2c0e5814e9a7731f459c8205171d2f5669d845f17a934ee6ca84571b1d34de2ca843c985730ac4984d338bb2173c2654d3180ce4b72697c42f01ed34ae0fc8ab899e307842af8186999f1a7c3644cbf811e48cc49d93629963018413381b9012126d60f389b493d727ac1018a4c8d0f07840f192c288bb1a1c22e4caf8cc61c4264ec327182932260f08397073a061c0c781c50699321e39c86c4987f30fc02a80491b0530fe6c780471c6d30ae995808e97ab118c7494bd18aba0d3a5e7c5d90b9e0fec2664bcd979a) (ReplayFast.packedGroup 6 0x399609f80bd0f1139861318f449cbb36943e18d9e9a871ba46a14e5988fe44ea3d6c66b0cc61eb272ac68d0e152a5e5268805152d258e13b89628f330c5471e823a851747fc14547318f7e1e62396c72d0e6219d2527c7bd149d394648a8d169c8f17ec8ac4e458c021bf438b4e099c121932620cc4109bd390e6b18d65100a345a720c4f50bb502f671e80bd062938f618a8695063138e61dc828923fe1f3271bc3170d222a2a717c2710505382e7058d169c5312643ca4e239c7e133a710c6b70f51387e1ed83dd17ed385e34687509c273cec1348f2c9bd337a4211834e8f231c743c84e0d8ba617142984e0b9b163592704c30f15b537fe3028adb061e131a6dec941126d2f3e5e78c311b7a33e26fcc6b50e6937d630f85590ab61cac4804df18e660b226f6c4451eb937a616d834a9bcb0ef40a480d703dd13562df85c309a9377e3bc83169bb710bc6ebc61b0995373e3bc831c9b47368c7a24dcd9e2e09a478d4dcb9d1a09a47274dc78d7201e412a4dc189a6176a6dec363161936ee12183631e7536e64188ac10fed36de039928e9b6b183c429454f8afe153a6d4c61b07c61e946c7414b906236a203ec07d029536c630187168ae72b0412c825100fa15ca6d4c25913c2133a6d1c25f1e71245648a8d629b3b0b7408483149af335e467d4d95875e1f226c7c7250ff9362e4048d5c8f231bcc3c849138e2a1d42444c3bd11120c5207ac731005603d44894d87890a1cac2944d8387c634be3928d2e9aff187c96341598dfa05626bccc61048632e2097c9710e8904ae20184aa800b04bc002812a9aeb089c5754d37894a426246dc5bf11b534ce3718d3184e20a12697c61f0ab134ae2ca84ef242503d607a934099ef08cc0a1831a908f27844234cf198be0d7c67c4cb18ef20c62644d1290ddd2f5609b814900552f3e67c836116192eee2848944973f0f3c1e88b9e96670e6c1c6831696470b7c2b44241848202b2545c3170632014411d4a1b9432286c33a4a8995122a2c33a4b058dc6323a579c4850a512bae16e802a92031e8c4804ad18d6e1eb213cd11b04f20e92567c3d1079a2ed255ec3410ff929961e783cd1945293e16f83a4940f197432c87ac93db222418e49c5874a446c13a867493170ff46dc4985809e10924afc07304a124b6058827a922b203c6ae49018f3a19d247cc89f130d1526026854891c30efc24f48ab8dc2257a44bc433099d22261cd82a68e471d94954471f8e3e1c8c33a4881877e43ea432c61b09a11416225850490bb1a8c5ea445188a232c22bac6bb0ae914ae225852a8a3f115c28f4855888a24521bfc69306fd214e1ee88e08d5b11fc35645d58c121752209c69d0825211633d8cce86230f8c188444d876a2bca0aec4ef02b905c6226817086670204199484380be2152276c3f709d90b6610f82d89083065c48046d18c261b421b8c3d906e120de30b92c6906717d438b479580821e523edc69517751dde2f488f8815b00fc0564745877224b2156c3c30559127e2ff849e8e0f17dc42946cb80a61b2a074c69301d1018e02a80628c9b181432646d5810222aa2abc0550aad1b461ef87ea86e3183c1b8437f86f2180c1bf45638d6e158c21e46ad95d612e2353c0d10f111a964138ccc8d0f034c3c9464b9b9a372c2ed4623877e07ca2ecc47f0c021c1c25e45d58af6153a28ec0530a3a22f22d7c60323a512c625884b30bb516a6019867f112d14f689691510a7903a602980e8882719e4209419f8bf611fc0cf418b80e204240dd818a8a871a3494e450180fe0ce4280450580da1ab2280c55f191104b60968248885b080c680430788ae03da176cdbb1d56111474942a58422082c55c41fb840a2af2071c04d01c50766195854519ed05a6028808e829f0154047408b8036053c0b485a9011505a60b48d8704c6362a045c5d90116023c00985cf0859022e0a7801b03b2022c6c541d9829e09b40fd414f854a0a840a78013011e006c0ec42a5829e004c047801b0b9e0a9408e808100f2481a152c14f0026023c00d81df03c603740ecc11d00f203fa0a7c01b03b2023c14d804d029e0b4407880fe83b3006c08e88c50b9e17642d484d0823b076408e40bf81e202fa120c837263d05a6136816883f709ac71741d984ca09ac714416984ca394208ecd8704be360a045c26904da360a00dc05d02d2006c07b81d9044601cc6da808b0d760472045c1d915f617642e7836f0116135208ec2691b76002a045c07303f5006e02e801b0116047457d8d3282d3006c2ec85cf03b22bec0b480f7099604761fd809f023905a603982231b6a07ec0b441d98036017404541699cf6111473b40e38d220a9411d40b38166080c10589c4816726ec1028a4e8157277c4d7821113d9022e045826904c638a2045ce2f04be394200dc5cf0baa006c0e681c102d2022c11180b31b6a15c405188ab1c15022e0b481d907f6038c00d81cd0482022c07180ab0146116c07b424182d2006c0e681df0b9e171c6da863503332a340c2c9cb040a27ca055c1991c89022e0558e548037006c0f0805d011638240388187030a0d0419e80fd1c5236dc005824119e239142308d2e848314ec2ec85cf0b8e17544d1856d089601b43898b231c6d022e045801b00e601c412f8e0c8117022c0ec409181f61332045c01b01160904048833d0682)) (q (ReplayFast.packedGroup 6 0x1acc71447b18aba1ec2643c679190d3846193832b1c21400e1928e24a0033a042278e7c915b1a5c36541fb83f622b47ffcfff040e08045ac4fff978608345934ffd9ffa116c2308e949ffb3a6c22b8ec29ff73fec22584571d213fee75684451d293fe62258ec29feb19ec7664fed8d2a1de2036ce5f00da3ab27f5c55f03860622714c7bf0f7a08841fc86970ce91a0634085030932102261fc67d0cf63a8a274c4990d0630fc2744c419c521264620494b8d26252a459c67d088a47ea096c6a3025922c62fa921090f711fc8aa42318d1608c229cc071008a14e2034c32506da22c4034910110f501a645988b112a244040344c1ba30e1952500c507183527fe5008a0306b227fa7f4c29900c51abe35791bc80d31dbc324806888230e241c583390daa0d2a118c23108213f060398254981b1b94606494b8be6164c4a54f3b8456002a484c7770ece2422768cfc1099d37366e68ed09b17202c6c545a984d616a2228c03308a1258e1eb8f3a81e703cc4b141f580da07d237fc3af0dfd25361d8894c934301fc4d04fe7877e2f546ba831c99430f6465049d987ba27627f2c55f1f8932961e983cf079a32927f1c20913bd3d6622b8f589fc3134424380dc85bf11fc16f4fdf86320e241a74bc9975a0dc45e4401d803a004c06e41a38266068a7eec211178d3f6e4e7820513ed2fbe305860d0c122fba7ecc69308493f462e685d709a13f2e30d856e9f8b01fc21e4fc38d7619d27e0c8650879261625a89849e933d1c2228f4893db27b420f4fbf8f9625ac1e988c907dd3ef632c843c87270e4c1c483169f77181426344f18b9a175c265413b89e204ea7dcc45f21713ede3488710834713d40d14fb5824e0de42c6869306352a2e346925f0e21199654586650ef105260a4841e9bff0f046ff4fb18f1e343a1d6c3ad07562d024f6c05513d929be2f085df14dd3ebe1e08775098d3eb61938c2882930efc0a4804f03dd0b7e30084b685bb0b7416f4dc18df21bf421242df873e0b7c6e044e189c2063a7c6c3bf1aea0c6418b822117a93e2e30184b6819f033c0154f8985b60f8c1a5413b85ba04ea607c3db181d068e16e81a2995f19646574f87840a082c5ae484780f2211a5d7cbaf0e2127161de89c4841f3de41074d379a6e428a058c0b11f09083e1078b8298573ddc5e34bcda19e114c7b248478c3e211c21183e30ff92b2e5e68030854b0a946158b54854b082c1088b24841f081459741fb854a07ec1528acb041e2c827c2cf791f072f1c1028b5c9ef3082c7bbc21116550a9610982a483f708240fd4f738d1e0de24c2c68f130925961f1879d12c93cfe2528c8481c31eec16d80e09c273dbc79f825f04d6384a7b7c26d04c6384a79fcf2f04ca408a799cf3304be09ac79f4f339e6609948154ddf8d261de24f6c3bd009e014c4f64da98e4a187c6d483e3087a1e8c3fe427b84f6343a6e7c43d0cca134a24fc2dd0266044a058c3bf093e02c2511c3ab075e288a658c4d7095d02c6392861f016213442e1910b149f293c5e3820915e92bae88d8aeb07492b4633286590ef102c616780b085732fac2bd8be8816302c440a87250c3e0ae41c980ef01d6262c56845af81a616ba568c3bf01f21e240f7837b17aa088433986611bbd293e109820b15a523064b58926857302c41df81df0e4a187c3dd911b0ffa0efc07880ef01d6262c5278bd5110207bc2e085c301960ae4265802b06722302527c3bf03be19ac4968a4e93ab34242c18cfe866b279c4ea892713f50ae66ed8ad1099509ee2bd8d0881630efc24f87250c3e0f8c0ef83bf0f760b6c1d280b1057213442e1848504f60a748e9427b859a09ea15cc4871ee502c640a87250c3e0f8c3fe8f771ede1e741df87bb03be446c16d83a501620ae44c58cb1026e00ac03b807b00f243e4265834b125a170c19a889299630b6c1df81df1962373c19a81ee9b9f09ec32d8dce9eef0b6c1df813f06e632c26e7c23b1b9d3dce392861f09a13dbe0a483bf019607ba658c3190eae38f46584f458bfe0ab279dc61102da07fa79ac47f01aa45a2798c6710cbe1dfa44dc93d1136214a796c3d307a22fda78dc0630fea3be690584ba9de3003c07f4eef90a6447c4554eeda23e1f2a775c17d049e0d421a2c34522913ba60f9877e9dc71a543bd415d8bfe057206bc0d71dbf04f40f74ed58c3a15626e6c26d1b993b467da826b1b993b267f6825f1fb53b1600d82a68ebf0e2428d43b38456325a172c75f05c90c4e1d983129d8308ac61843138bd60c4a75ec22b18bd3ace0ed81dd164d3abe34687809d4f180c09e8ea6919b23341b84eaba21e467215bc3651a2d09fe1d8827f05e60ba415b47718ee2335a753c0d903e13a7621c80829d2f0ebc3e54e938d6e467a747c27107621f7a3e6c3b50f99055656d8b7d02a9350e48587df05de0a12582cb051a8e32643728d5e960b350c3708b049a87350c64a4e83878a0e9273dc6910e110cbe1ae832e9cef0b541c34e738c3e19d4480872f0ff91f1e68b87c719f12a5e08a82f892cb0b8c1a641758b7e05d2461ca9715251db63b68cd88f8f0d6466b438792ca0e1a3b8cd1706ce2c3215bc8c312ea1f1a011c2b700451db6663880519b5024e02a80928c871dc4321876c9cdb0eac1424e6987560a2271bc3c11c6e131a732c3bf1cc91e663cc80470629) (q (ReplayFast.packedGroup 6 0x15843bc8dd0814f029c2008427017a1894694847301f613f2312cd9b014e1c04200856100d6109c2eb85cd0e86399c13280911b3d029e3128d9b00d6109c2eb85cd0a56029c3c580f91b7e099407d8d7a8f1737746d6826501fa35f2053c4270bae1734053477981f21332312c73704ae02f4312468388020db2312c6a10cfa18922b0c7bf0f7239ea162c2c5099913f621385d723d1095e74a8401017a1a8412b8de102d2216c49d836d02de3a7a1b6c7bf0f720db212bc06b084e03ec6c882651cae0394278416980ce4d32035c06b04ae370c07181691d3d095e03582571bee1b6475180511d2a100421387b9011e3a7c250874318a231343e18ea90e9a13c212bc06b08021efc3dc82571d3e0db63488df884af01ac74a8401017a1ee412b8c4518761ba42508c030532370a12bc06b0d4202f474a842708de11cc27e86590d2a1a0c7528257122e395a12bcea30cf21d0c3638939116a045412b85611b6e2eec70a832105ea065c1b6468380d619e435080bd1d2a1d0c36389330802109c2eb85cd0f721eec2828d9b1cae14ae07284cc89fb01ac33c86a1017a3a543a186c7126610043df87bd0f721eec27e8ea51b36141472b8a0f237114168cb910107e6086c32a86af0f161e3c4958c6f0dba314a27ec06b0cf23a543df87bd0442283c33a86b90d62395c2828ea080d714ac035803f022a100405e85c50f72174c27e86950a6e1a843418ecd0a12316462486e112891a0e0879125126113f63bc852b080213f424c8743189913f62958683017a15246e484fd18311de6295868300d600fc05e87bd0f721cdc35086c7128a24d427d8509225a043c3bc452b80d6100405e87bf0f7a1ee42958ec70d221c2439b86a1128a13ec28487798ef23b32325ced701c6192a295c06b187e3b7405e852b11663a2461e4edd8f7a1ee47f64c3f80d602f461f4df985361c4261fc4fb007e19f49b384fda25a24d4459406b89fa01aa498c6a10e8624c227ec4fb017a13f261ecee701c637520b4c0fd1bf101ae61f840100d605a476e8dc900a2023c61e8ec69dbb038c7638df98802109c05e87b9053211cc6228c3b0dd2300a0b4c06b02d203f46e4416980d630fc0b48ec7094a31926d9c3910b8a0c2c0e3815301fa474a60cc03b201101ae61f8c6500d6215605e80f680d7126424d8c1900a2109c237847303923b746fc918501fa36cc03588549bf31b6402885c51bf2197c156823a9dbb17140f682ad02a5306636c8427017a1ee4377830b0d2207b47738dd1183211bc0e580d102a537e61c885c501323e3406191d29b37109c2784c3f9bf630fc632c401189d30fe24c849b1c02038c6d744fd8d42451c42a41a5834a13f23f3c18d0fcd30f62528c4e987330fc35092649833311461e87671831237e49a84128fcf30e46188803186d1c063df87bb058237e2377c0510fcd10fe742826d1b3d10062eb85c50972038c25b40bd817a100421dd1a71b2e114c75640bd817a01bc2e684010bae133205ec401017a0fe47fd40bd887e011c0528391073e02f463286ef012502f621f80470e020094052840107220e7c110843b262e07346cd88df017a08da6cdc5d7074223c4380c047087e0e7c2e9822100561c04632c40112a611842278eac92a73fe4758443b8876254c75884411d85254e22a84431d5910ee7488e9508923a6a200c43f0742175c2e2839f0ba608841fd84010876011c03a805d01fa03ec25e914b024e00ac7fe8701a4624c5c08946efa496403235fc1270ca3175c2e2814f1fd212f2200c401087e118c23286510d7e099474a82210d2e1c8c72f46bf9d2a38a43598ecb1c521a6c35f8c870ca51afe093848b00c609f449a893f0ca61af636787390ddd194e0a78ec68ca310041fd843f0f7e175c1d185cd0b8a088433b86bf0e463a4c72f8e9507320e7c049875b1fea0c34291834d1d023eb476e443b880210fc6c88063024e10ec35f86790d7a367c3808c64887710046c88e290d66368421f875b09f6049c245809305ce018c13e901d0ca2194c6cb84610e7e366c2918da50ede254c4a086ef0875407611084011b221a5c3918d891c521acc6d085cd07f617143df85d707463a4c6d38d97043610fc3ad84fb1c521a6c04982e708c2366c2918da50eaa1dbc4a7892b0d9e10ee0a78d9e88030fec3df87bd0442100433a843b0802115c22d845f087e365c11083fb07420e7c2e9804704763b0c9189317022600ac46f88dca01b4c5c0e683188803115c22f8401087e0e641cf86951b2e3ff4766804700ea02949189317039a386c6fd8bd11cfe210472f47b18f7a1eec35b87b097a34bcc5e886d49d1344940564bbb9cf23a246f9874317753f0e01a810e8e471efc3de83fb1f851bae49f87230dd515862b087bd0f761ae43d350058f7a1eec8024e218f7a1eec710500b9b2e11846cd50058d6e3bde2ae87a69deb117c74a4e038f7a1ee47014ee3a24a0232701c30d1dc5245e3de87bb0f4e1ea429d8321122e1aba456c3fb1d25229e34b87bd0f72401a43fce6700023b5c02f8465114d0256921809490df38a434b83f90f7e175c1d185cd0b8a088474986b310de3bdc39c800090df38a4359840120163b94735867900be21bc21f84650eb6401445685231c0621fc77a500b8e721cfc7635009894a4662803c5230ef140167588e9b1db2) (ReplayFast.packedGroup 6 0x2f42eb8c3b06da09947338e3f0d76020446282bf1da100ee200806b00760db475a403b80d63a4401b8007010a11cc20080bd0bae173424c8fc3187644b413289351cb614ac2098eb6800f00dc03580bd000e3a446c986831d6a12643a180fd1b8a042c21540078802001c01d836d1b3d00ee341803b01fa374201dc177081200fc3418ed704421ef43df83fb1dca1acc33a86951dce140c054867d00ea00dc20080bd0f7600ec24d842b225a24d412b87370e6a132415488c51bd6399c032817284af02f436186a304ae399a204c3fb0f7e1ef41108e9f1d421a44359867482ef10040bb833b86da3a7a0bbc69d006e1cfc05e867d007e1b0c49a912d085605dc2eb85cd0b8a174c3254177817a1a7401b873f0cfa1b0c49b8835123502a62e285d31c1a1b64297403f817a05da003c0a9000e02f401f8ea102ee08843de87bf07f61acc33a86951d4600dc3a1867900ea011c05e83a10bae17142e98e9b0a5e2bec72b86a30d8624e48a2833b1cf2098c4458e150812042407e88f10055102673c8391073e37dc71e82f514010cee01b80bd1b6637dc31385070356164201fc075007e38fc185c8c505830afc7e842579c7e1ca469f403f806e12643a18047080202f401f8e6b04ae3b6407e8dd30076189c274425780ea11ac61d80a504c60734743403f806e12643a1867907f6100405e87bf0f7a088435986750d2a00fc087817788d603da087ce6f0b8a1ee42e9852f1cc6140c69f8d410e9a1f0c73a403f88021a8c01f80ad84c6313a01fc2210f7a1efc1fd86b30cea1a5401b80bd007e05dc8c7403f817a00fc01d80ad02ee02f420484fb021e140c251410f9d0236cc6fe40ad80ea11ac98b80fd1b5d001e05483fb006e100405e87bf0f7a08846d08d910cf21d0c35983f1093219d434a8da5067635ec160816f126a24cc8968951021e02b420480071b021bac32782411b120a6490582e706161dac6c6826304ad0cee3a18679085644b449a86c305831a8c6c4824181022312054c037017a02a46c8869d048235ec248842a84831c5407c8fd081531a7401b873b0d9e1c5405e82c10cb209040548413126624dc4a188350676378407c8dc30942138a19dc71b05520abc71f8e56848301d42eb843d01f62192054c0bd006e0b0434a869d08d6090405e8037067602a4896842b094703f46ea40a981521a0219dc03709321a7433c80bd1db60cec2048491a25a090219dc49907e21a7433c873b0d9e02f42098935225a1bac003810e8583011c11d8299008e08ec13e8679006e02f41608dc30942104c6de86bc8583011c11d827d0d3a19e401b80bd09321af449f8241926a05ba096c46b262d0306132805f025902a689688de814f40140004095a4ba44948c44037880200dc1b68ec6806f029c74a867d017a13f401b8e7f00d63ab40538e950cfa02f43df87bb0d660cec04a87370e6a0a641608dc91cbe3b8c60c4095814e00dc73f833b1d2a19f405e80c10c7d00de0358ead012a3b34053827d1d2a35cc05e87b30152397c979808106420cfc7678037118a3b2a01bc69f0eaa19f41f886cf0e72104c906893512661f943f1893f225a4aa495286bd0dda0874003821f0f2e124425187c5006e4d9a054c06b1d5a025476680a71d2a19f405e80a90cb2090427ececb0182104a120c67d017a0904060c935225a306406042418d461efc3dd86c30e6e0b2c39a40a98d46086c33e83f107f602f43df85d70f7a0e8c2e685c504423a4c37786751d9e37ec3598755015a43fc765409580d63ab41fd8e95017a1efc2eb87bd074617342e282210d2a1b643918e930cea37ec34d86b31d961ce47018ecf1cbe19f41cc839f1cfe0d341318327012a309c1a48d9708d63b0a053ce9500d63ab433e8401017a0e443dc839f0442029c6e482411d8e129460c912d126a02a476686950db215843ed82b50e46314460287991cbe1b8c42e8d96867709b41318d9715f6397a120c7bf0f723eda054ce950f7212946a68e950cfa3064896893508263b2c25287c31da63244371874d1a91029e74a8401017a038c026920b1d8e08ec17386951d9a02a41858dfb0a1202b405388d712aa190c37086e3192102a60358ead009a08ec34a8ecd0cb2038c7638e950cfa0fc420080bd0f7202a41208c6b0f7a1eec19d8ef71d9d0cee42287550d3e24cc12bc257180a27f436e892a84af1b7c3748a05125509067668e950b8a1ee42e98ec30a5e140c6248c070dd23162053c67d015a09048968649067501ae053806b1b92109c2eb85cd0ef102a673f826d01fa365a035c40100d6095c053842709fa0db40548ec70cfa1a8405e85d70b9a306489689350c4a07b41858e7f04c6397c209852b1d95189633e8c19225a24d42528ecd0b8a1ee42e98dfb0a6e14246458d410dc61b0a054c27d04ae029c33e80bd1d8e02a476586cf0e720a646e484a519123062054c0a70152030614c8dc88153029c763827d04ae19f40358427017a175c2e6803b094a306446a852b2266397c1328d9701f6379c05480c089fb19f405e85d70b9a1a541b685491d8e37242528c1911aa25042b0827d0d7a3b2c2958e5f04ca098c27e45618d2a08ec3ed80471cfe09b46cb44fd9b2e460473f40a784ae029c24c849b09fa1cdc20080bd06da37442a480f90d2a37ac61c816889fb100421385d70b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc412b882681b70ff41fc860301b612e2271c4b90976128e300870a8923296c4098a9e8427084c4cf89988427084c7f1446f8bc21834105862d095e292c4928a1312d61a9c3bb8a3088cf291c10589e6887f27ec1058a60886b114c7ab442b90223652209d10b03e63cc2058c0b11a5d08c62f185e114c208c4523440b8dfa24a2204c5e30bc229fa054c3fb07fa187c05444018bca17844df43ed8c9a1d3c26343c5878a14b2118c60104610db630f882483ef0f1c0fb433b814611ca18cc60315990c367a4845308be425a185c3af10ed0af61da91190eed095e3dc81df0c0a4452125c21f13be08344c64247863a072c18b42418cda197c1fe83f9096e12e4150870a817b0fec1fc80bc84630ff41fc83ec843f087c4cc82011375087e1038203131108764078a5a8363077c2fc80a6834b069453a86e91439069637086e3142d05de0bb83fb07f211bc535417782ee062e22d83fb07f2113c23090b082ef0fec0bb83f92166115c867417787f2112c22290b882e7010411841718cda199c32f867102e22a2454a8801153105c60b8880710062a920b8caa7101a2ada0b7c5f51691053e30b898a821f185c2ed410b88be37b2060c21d043e1f7a05ec0a308e102ce318862f222902b643a89030a1902ae55983fb07fa29ec26d861f153e02a639284ca814f1eec30c911481231964331870c811b19fc363408587721b8c2f187ca80db080c1068ac6807f00fc5c640558a62212c299403f8d822fe201dc5f30c6900de1078d98806b02cc055402f98be35743608d34800f01049b34005800e00dc017803f1cfe00d476180071c5202f401d86d91bf606c40028ecb0d661ad43588ead00da2f2c7674005806a00bc761803f1cfe00ec36c8dfb0362001c04982e7017a3fa40a78dc91d8e104c49a895703ce001201dc02f006a3b0c0038e2901260b9c05e8ecd0cf600ec7658085005e02f40038e2901260b9c01a8ec31d9a19ec1c8803f073e0c6473f869b126a24cc4a891970ede1d5476786b70d723ab472f806d034a098c12586af1c360c8429d818b08ea1afa01fc035000e024c34b85c50ba60c343778533007d00ee35986b50d623ab4036803b1d9d00d60178055006a3b3202ac8a7000d00d601a800701260e441cf87630632149401f4035805e001c34b83f9017a1efc3de803523723b2c02a80858826194a02ac02f000e024c1868ecd1c5200d435c8ecf0cf61d54173893512a21dbc01bc4fb007d00d601a800701260c34003814f005e38a434d809305ce02f43dc87bb1d9a397c35f86511d8e3b3c33d875508da119c1988d971d5a13ec132876f0a0a253a01ac0071c521ac4003814f005e018c3dc87bb1cbe3b2c35f86511d8e1ce423683311b2e167413282cf103a31746348c6710063b4a017c007005e00d423686be806b001c71480350d6e015201ac0071c5202f42e685d3010a00d462d8c43086a15b201ac007005e00d435f846909e100d601b8035000e38a435a814f1cce098c7424085806a001c714808501221acc0a7808c8123024401a8007029e3b92042c007006a053c76b4037810a00bc00386970b8a174c8c08036812302440178007017a11a407b40918e2a13c2046ceb50a820002042c007007f1944198403b8eaa1aac8e8876e805f001c01780350076053c75a403b807e001c35f865108ce00ec198403f805e00d4003869707f21efc2eb83a30b9a171411086bf029e3ad46cf8e850e463a4c233886f10fd00be01a80071c523fa40a78d9f1ba200bc01f8ee5087e38d201fce851b3e0e641cf86b50d62399c1a6800104da3eb2017c035000e3fa40a78dd1005e38a434d80bd007e3b9435a8e6704ca46aa01fc007029e00d434b86ef1c023fa46e881a702e100d6003865106623fa435f80350bae173401f8085014e02340488474814f17342e28782811b1b6c3dc87bb08da148c6bd881d09421d0c6d58e5d1a950216003806b859e018a02ac6b109e100fe003865106623fa435f80350d2e0884391846708d2362401d8d7b1b1a1284056403590aa00d404280071c5210c423a403b800e1a5c02a85c50ba6091a01bc6ef0a6500d60038e290f721eec01a80370d6a00ec7f4865106621674291881d0e8600fc1328e75266239ba01fc7b90f7631a46338c5d189a200c2508dd88077001c01b869707f21ef4110871e806f001c01a846709e100d600385d70db6049c03185c501aa12f2003c03b000e38fc040830a800f00d40038037017a1efc3dc87bb0e8619e401f8e5704ca21740608933126e0aa4880883518ca12846e1854901f219646f088431d421cd43a684e71d5218843f3403f806e00d43a1803b000e100405e84991f8644b449a885d007e09b47298e0302de1a7c34e8e711cd64014087403f817a001c01a80370e86102c7e1403580760fec00380bd0f7e1ef411086831d3e00d401f8ee50d6619d434a8ee700d6399c351826500be32fa035c683007600fc1208ee4807f1a0c01d803f1cce38fc38a82c0807f1a0c01b803f1d3e126c6e88007006a02f413282bd01f237aa01fc4010676001c01a8085006e00fc23b918f225a24d4341867d00d602f4053808d1ccd029e33e806b007602f411087230d2a3b9c42280a680d700ec0038037080202f4132836d1cce401404088c500023b9434f873f0d8500fe01d80070802) (ReplayFast.packedGroup 6 0x398a02dc6a1011901063898354807b18d440e4007800e3afc7698033889603da003c0051c9e175c003825f04d639d46d58afb0daa1aec1b78864800f00cc0038ee1007a03dc76984631b5601d402481cd014900ce76980331d52001c77080e71e0a35dc3df87b30f721eec02d8dd9188a311c0208c3b092e12642468ef3054232bc388870f18063f94346874b124e389c7818efb12e61d5442287e30ff624cc08384ff0a8e13b2020c03300b637640028e4f1d521a2c02080e71e0a1efc2eb85c50f72122c25b8795054244b449a869f0546211439b8e551e05016e7698ea90bae171405a849b097230ea019cea908ae3b4a003c0e71e0a17341cc839f0ba615e40198ea9000e389c2b885450daa39d41aa832b08b633ba003c0e71e0a00cc0028e4f1d521a2c020803d0f7a1ee434f845b012a0d248c48f031c0e24d41878109037a44b429e8007009613ec7578400806707d4073805b0d76017c73a8033037236aa02fcf051cea15e42e68399073e174c713857106aa076202dc57901ce3c140028e4f0b9a174c33f81f5199e24cc880805b1c4e15c492286d51ce9016e07381f5007a06e46d580330b1639d2019c0051c9e3c1433f8ccf006624ec919805f00b506e6214803c81cf401477081f501ed00f6746803d1b56039c0dc8327000a0ff472741b99e0a039c01e8dab1d1a001472781b91d7e4bcc74680051c9e36ac1338fad1ce906e633f82670066114c2d491fb19e60d7411640e7807a36ac178822308123afc39180051c9e3a340198267064206e40738f030d263aa4209c45f01ed06e617884091d7e1aec01e8dab1d1a06840dc8e271fca3b82204c0051c9e00f46d58e8d07fb06cc2d442f186423a340028e4f007a36ac133803307320e7c73a834d06960ce475f8655111e22548a8923308a23b84178867f045d0c9e7108ebe85e3001472787b905ce0bcc1788f03042e381a0fac4611da502e632c87a6807b3a340028e4f07320e7c2048dcb0cfe02e4782869f0d9224d48a8803d1c0e07d473a834d064e33ca0fac073262e104a05cc0351da61efc3de80b91cea088c07e8afb0d7219d46ec83fd1df61a3c34e873f0a3e3aa205cc0051c9e19fc35186c9126a24cc8a89101007a02e47038e27021201c419c81bb03ea3afa209ced30b9a171431988f51dc1102676984091cea3a340028e4f07220e641cf844b08c2115c75f8ee11d5204649258f05069a3c0c18b832705e6330a204ced307320e7c225846108ae3afc7708ea90e262f42200cea91de6001472783a10bae0e442e28dd9054e12fc1408f3e87fb3bcc76980051c9e0e842eb83910b8a12f46ec82a709420a0464243fb897a14748a0421d843a34ec59e820317290fe63dc87bb103d033e1158286818f00d406380ce867700d406588ee866b3f4c78e81931e4d0bb656f8c2106ce30d2152cac715b2080c55d4257802e487a120cd4f1016340a118c23104823e9424c8fa08483128425290b88463436c7d5849b2181087e1528bdb085a2d9210ec21d040a082c59c421d963208445c741b18752239201ac0350361084e20190bc83632a4452d820b13ed069648188ea831718642b24177903e48420b7d1230e21053e1358da2816709b41348f38814f112c2318f54806b053c0538a91016617e4908874d006904862f484eb02422422059c0b314b502f63ff85bc8167273c10189f6815303ec00740a7842602cc05380a9101602f42048401124229ba054c035015208c40b780bd806a1ca40bb80b30c161c540d2898110c618b40c58579017906964bc89d90fd9062e316818b01ed05de109817709ae03dc1fd83f9067505de053846682e3426422290a082df296c4058ab281b73d6c2228f62814f0ff41fc80a71f163f6a059c03501522aca055ceed12f1029e3a58035814e05c40bb80350362087c59880ab02de06c42d180f7016613644df89e70406291a059c9c914a6080c4f840ab8cda197c38485f5048100d60b880351522187c12b8fda806b2a44336865f006a02ac38580db0e1102ae05381710fc20ff41fc8f8b0155029e0b887bb02ee15e41fe83f90166087417680a7152200d424881df1252069488a8607066a034c25f4335887e178c316892512d6119c19a84af0416284a0d2c929087e084c24886030bfe119c23789f6814f0fec1fc81b10c32029c10f85a301ee18e42fa81a521a2111485d40a78bee029c1c7912e85db0874059817102ee1fc4176863109ce00d2176c7bb222a077c0188b49034a205c01a421d816619b432f870b043a1c341fe83f905da2a4425c80d31fb50bb65988170843b19b432f84a30e1906960d28aa5144a1b9453f40b382e202cc0d884e71522124410e424b8c9a149c56d421d87f242fc06d866d0cbe187c12b80d10e123ea487184a514f502ce01a8a9f02e205dc3dd8b3107f60fe410f85a3043a03dc17680b30a0d087610e8aac843f087c12589ae814f17dc05342c581aa450a0b8c1710cce19b439a83fb07fa0fe4078840d099a12e430b80d3006905c6333866d0e6a0fec1fe81710c2e0b120b8c17115220fec1fc80f70676084a0b8c41302e22a44282881d0a0f0fec1fc90bf088a4352282c4dd09ae29d227ec45715fd104e27e86170c3616fc0bb80350cda197c1e3864515b61c34263841322e513f6333866d0e6a0fec1fe82c489cf)) (q (ReplayFast.packedGroup 6 0x28aa0d5c389044a08840d582a701a212720d5c2a109be19bc334886d0042133c0ba84bd01fe061427680a3087a163c0d544ed899e006401081fb014a11ac46c44e7814610f226fc38901f2089411082a7097a127624e89ca897b19bc330864510f21c2224ec49d14ad11be23f80290ce6450c30b91dd0962132c28b855509a50ff61fe8aae8797088c11383cb069611ba25bc223044e1e940c08354894b136407b44a38cd219cc3238b851a5d124624889a4893b080c4f944978b4610f2248c20d139512362cb863a890b202c557442b8bc610aa237c3d1079a276a234c81110162ad2233c8170c991146554880f153507de30281f6887f1574267443b9002214a0dbc59d25f906ce55481b3147106d61b489a483671d9c54141ab93d6270a0d4c1a9035606d40db8f1c835306cc7a681a91e4506ce0d981a71fe110b64b88975113e20fc734838307dd10a637490f2884747748c585f913790cbe3c7832e86b70d6c1b28a3c882b077c3dc83c72235102633482230ce6089c1a5835107c61e9a200c74f1a5d0ff64028aa8874328cc3b38a6c865f0b5419741ad8de206b42ac85bf0b9644bc1c68528835b0e241ca912f0b8614a20b4c16922e906863d0832680ef01dc03f840c832f065c7949015035a3f520cbc1971e4206847f74197832e06547a5439f8c3610bc90343998f6a17a43fc436f895216ec286434f917e20a21a4c22b12390cae3d0879b00810ca62178fca864f18742b240a18e5e1cac020409b8142026c01543218e121c2c1509140862f112c26f91ad26990c5625d85570015036620a80d909710bce2fa863885e3187c242872b09a10b060278985084a0a8e34984c6806b00d47f34279806a2712133c0351f5d092e01a8d74849300d4575422d806a2f5210dc0351ce507d601a872c83b300d438f41bd806a37d207ac03501e9067601a827882d300d44804135806a04d209cc035163d041e01a8bb281cf00d43ba4095806a04e2037c03511e5017e01a91cc808300d433a402b806a00aa01cc44b123e05a2006c04900ea11a421e8753033e1072004c81b04961bd2003c007001200e408380f700de00141c883990f760e7c04a805f06723f942af834d0cb23fac00686cb062a01040738c1503b2308c60e84630f1e3b3a02fc09507320e7c1a587b100be01040ce8ecf08ae3a920cec041033a38441cc839f069601bc614419d9cbe115c72b405f812a0e641cf834b0f6201bc02f8e531ce2397c70784630652362403a819c80bf02541cc839f06961ec4037805f001a01d40ce8e1120063a2a0cec005073e0e4418b83990696305498b80e680bf00141cf8391062e0e641a587b1033a017c7088c1501ce14942c685af02a5017e002839f07220c5c7458e2503ea017a0cec39f07320d2c3d8819d039e14940de41f5800a3a2c72582f31dfd06f6002839f07220c5c3dc8c2118d630a462b8e110ece3bfa0cec005073e0e4418b81c901ce308204ac005073e0e4421d8ffb24960c5c02480950b9a0e642e99231069606f42bb819d0392086c073844b198639f475d83291c310676002839f072210ec7fd924b062e16ac292821b01ce112c5778e7d033a38620dec7bd0f761ebc3d487ab0cb21b4c8d1408d8bd22422034c049083d00f6211834f04a100e607b803d00d200e44a94069889e11847568039807206f201ec03d037a00240378c42807b00f4003874f001201a407b406f800a01bc0fa8e3280df001413482631c5501a601a83a10bae17147fe8049011a14e441c8069014a03ec07e914b097a107c20e8661026901a600285cd0ba601d4037856f00d2003a046c0490bae1714046403d807a001a10dcecd1cfe386c4208dfa83eb09a412f8e5280d317342e9856f07320e7c1a5800507220c5c800826903ea01a47318eb11c3a06741928c1a80d3113c0db8eb91cb6386403483250afa33020fac21b089e07d210dce8105e63b6a0faceb905e639f20eccda7000a36146c68399073e36241a6825b193900f62e685c50f721eec01e40e7800a039c7198e4905ea37ba073ce0505e60bdc6f9405f864a0674574403995f6039a004c00901ed0036006846308ae3642006cef51b2d002608380091cbe025402f846308ae40146c48e5700820032004c00703ea00143dc87bb0d4600240058ecb0cfe097c40f87370e9e1b1476389351266454488080391b9203f46cb884301f2379a046c0fd011900262258007020e07d400283a10bae17341cc85c50ba61ebc0ec8009200a10ec75b89a301f6097c1648de3055e304a004c0070f5e076422b8463089600247528da71d76010411641d98b9a171431a4009800e1eec3dc881f0e9e115c2318357000a175c2e280090ec6010425b8e9f1c76097c61a8c6d18d6313c1e9849d061501063de87b90d26401a004c007020e1eec3dc881f0e9e07d41ab81d9001a00246d2400d87320e7c0e6822d06f601047fd40098eaa1a8c10d80050f661ee43dd8da11b0a35c46cf825f0d9e321c49a893322a24aa48808009001a2ac452c8aab10d608bc12487e5075e0fbc1778e8f119108b60028391073e01d40e692bf237507d63a683f883b3001433f867b1c9106f6805846308ca3b0a083c007020e1d3438041b991822322083c4f101cf0b0471f408d897a023204ace5b0896397a046c5c50ba61b3202fce5f08c2) (ReplayFast.packedGroup 6 0xc22130c22504420e3c7624231902e06620d9c16f029a03ec096866f0cd200640108825103e1ee42fb918b039a02941be846b07820c7c267886d2235061689181b5103d05360b7812d029a12740c280f103661a2416841b58f76174c0b985bb05a106ce07891230ad20b420c2c12d02de03fc0a6c2230032089c110802701f20474709814d0332124430b8185030e03741fc829c830f185c334802123ba481c2cc8496830b03e433786690032009c0d5886d258e03720a6c0f90cde198433980d101a60b4438685d3103e150420a8adb1bfe1dfc1f0814c82e706ac168416f844608840b780fd029d05be1118221029e06140b780fb10f205ca0c2c16f025a19bc33081870e1219140c28590830f05bc11085610446053c0c2c0fb02e719a401081990922484431d80a3081a166421e416f825a164407d80fd02de19bc33081731162061400687b90b8a1c2c38b41858cde19842df87170c961c2a0b9c66f0cc21c34118400d8cd2198490381730e2e12ec2e3800c82e719bc33486610e16006c300800d228105be337866100320884726800f0a6605bc23f839f033e4b94271416f8442002c33786610e1a41ec324874314e504b611182cd059e282c0968185030e05bc05a80fd12b6190c494863f0ca205cc2d48271036a06cc4f2820b14e106d6549820b13f106ce37484c104ba42420b9c9d7041628a20b7c26101fe04b40c28a0b030e05bc4948261059e198400c8673044206d42ff840d084a06cc0b987810462192483e83a114f908c612f82230ca905ce1118019004208841738789077e02940f7842f08d60c3c007825f211642447cb9089211a425425082810a0605ca0d9c0190042088411881b30f1202942178269001d06ce11886610ce608843c081b304d241f20dac223044e474c0f88389077e0a84118835b069606ec0da92088543474c1df91bf03e108c611182210373421412f904682df0b3c337866102dd061e0c281df14160984334866108fe034c301871709721d2c3218fd1001a133a0c2c185025a22c40cc4185859e006401380dd0372061c0c289ca837304b4505822304423e5c12f8f90830b009c167801901ba04b450582610cd2198411080ff037217142e38175081a1d2c00681850c92080c4f241858e6e097c111908b212242240c28457188106e609692110331061e50889b70176290a096c2a101fa09843a684cf02ea282c11180210052089c21191d303e20e241df812d06ae0d6c1a6834b0ad606ec0c3412d84c21d340ba82a10042133c07e842303e204b48c591d3077e0e9c7e886610cd2077c006864f0e9e1c5c20782cf003200a433981b90146224c3bd852e837300840968669003210f40528539257e057411883cb0ca20fbc0dc88c913f225ac3054231949a290c2768230884719a401084910332163c27342a184c21d345058223044214ac70980ff0542034c41b8198854302d43a782cf0cc20064339802701ba0a842a08dff15b6108c0a0877e85430b3c166863f14460a8432881b913f2279430586e9085906e61e8820b07de29c40dc8a928ca3274c1058a1885430b3c51182cd10320a841f788c912d62aa453b8927143d18fe5138a1114ba290c13883b90dd2480449344238e9e108a2c8c2230442053a211cdff06f9098652b86510ca6194452b80f901f6088c11086430c7e164481a8f390c92098421190468b2303e407d86430c7e194416782230b221956848908b1f2e0a042508a148b2303e407d86430c7e194452b825d0b223c547b58f710942108a329c9d109fe082c4ad8a088ca3282c3a78a5701f203ec16782cd044608842958e130c7e193c51184230ca227e44eb8eab0c15194633786690cc219cc1058203040e194c50d89b30ca2264a211c9e50416080c1038a711396266c56b84228ca70eac1e8820b0406081c1f788c912d6249c54989cb135619462fc887311c5193e488864ba2460662260c3b9124e1ba4260464980163e44250907a8c87088c110874f029f053c6d18265206918fe41987170c4b180c0cc460b93ca249c4e945d3844608941f28df08b9b1734528880d14b9173640888131541172e3dd85bb83be0f0c88d45a9844608846d1459184460884709446988d2230a1fec3fd14ad162e3928d7e8ae3178c29087768adf0ef4070456da13a115c85245698786077c41187bb0356446a17ec96f12ea214441f82fc8ac3089411083c3054d11a62348a63100629722aac06300a214d22a4c831158215922a3c233049515163e7854280b7114c02d452795b6119c29387068a830f1c7dd42a5986a2cdc1018b8c80db0a942a08b1700da2e0a2a0c201040e2cba06cc60301b1042e22b810a8a7b0d6c4ff41b78be606da0d6c815035914ce0028e4e810b203404245318762350a13fc28104fd0e767b989ec85bb0e7416e421b87c6086a07ac66901e914b61dc8d32829323840a4452b86ae3dba0dec3e3037914a60cf831f03c6078421c80c70056106c8ca42e385c615a20acc81502b1147e1e88c0e8a3b1ee4741445188a2295a283c43d099d14162d1918a897b27441058207141212f44c744ff940626c410189d089e3168c31d44918922265c4db40bd94ae2a6c40980bd151913b6524858314810fb61e3860507d90d6e1ad8a2f06be28b226fc597231512f6330867316c23ba2150c3d3079e))) (q (q (ReplayFast.packedGroup 6 0xb7c42c41e583ca17cc16f918a83cb0a8454283210bf2079453485850afa269c2c78a8685432ac43db82c705422a044f7861306b6080c4e3435b87e2179c1fb83f503ba20a447f850d022a142c2fc888115b628dc3b38aa285430b7c15089e9040647644e042a18bce2ac43db82df07e20fdc1fa89f503ba184c41488ff12d2143408a82a10bf20d6c55588050eee220451d435b8bf207740f283f107ee0fd440d83c70c9a1d8c1bf850b1d3223fc41486070c650b7e16f8ab1064204b41ad435d837a191a1adc2c715390b7e16f85990b262a141638a9d0c2a0c2434485e7240627d43db83f707ea07743098207105226b44ca8969100a249a16fc7b70af207941f883f707ea2a1c30782df0b562a142f389f503ba080c41489cd11fe2d84285850d147604543b38adb15550b7e1638a9d07a6167c4d3820d139a0b7c47080090d122aac63a8a21100a44644934349883e0de40098fbc86130c244e642c793ea0d2416385e70bee081c8c589a70657167c54242c793ea0774163861306921edc1f883f707ea20a4473832b095202d489182a0869327d415082c70fc21cdc19dc81f12b50b1e19582c715560cac190833b0692149c558434995620f1c0f283f108ce205c1bf90be86772ac419086190ffe24a436d864d0ec60cac19d85f907e20fdc1fa85e7094e23ac481850b0af218da19dc52715090b1e1f883f5058d0cae0f284a486430a844fa41e583ca27d2188c59709be18ec187c5f7103d0b1e1d785ed0dc2203c1634309841a269a163c2c711550bde16d837306210b7e1b58a0c83cb079452c42a18406273214ecddb0fde485a0f2c20303ca462c2fc89cc84f3028c07f42778dc227720f2c5a3134e165c2bc83f107ee09dc0888a87040e09e414e82df156207944dc85eb023e14320f2c20707e20fdc0f284670ec60a8428542df8c22081c0ee83f707ea1edc3fc82010543179c5228b5f13710a762ce8a8484f3165c2ce8277150e18441038a8503ba0fdc1fa839914bd09de2cb82770c222a1a13bc9070af22a1c1fb83f302c21532133c5110b621452130c61f1b1d094e72182531022202c6b742539c86348c4018d248463117c22990b6845b483c1764227844e0d741b08cca844f2bbc1ac8af4844b17dc2634223826206da110ccd71aa61d9c6b1421b87560fba0fac2772295076630b85a6801b00342944169801a05a204dc00d0135028600680a0837b003419541b7801a0cea063c00d018d00d60068034836b003413341b3801a08b20d5c00d1159067e006821a833b00340fa4199801a07620c3c00d037904d600681348273003409c4107801a041a073c00d01cd0256006809480df00340374185801a21c2020c00d008100ae006802a82e74ac428d416f87ca0f8c129414d8bf218d2096c5f9261102f61ee897e8053167c01d402792fa09ac12f8f4080430efc2d740198e1a1502006c00d017a0534013800d0ffe198400c874b00421bf46e0841d0bfa00a469783890a36128c291842f099e03ec23a40298032053401380211b8200343ff86610dfa10740db8172804305343a582cf004e00343ff866f0cc21c4425984b500424844234402188fe008401486730f76187c69786470b16132c1cb882b0ace04b42b1414d82de053400687ff030a05ce0b98a56829b009c00687ff0cc2006431e9210804f00343ff814d02de009c0c283fc804f053416f800d0ffe05340b78929059e006401380dd0c9d0616392875082e71214546416f801a02f605e8451001905360a682cf001a19bc33486610ce602f40c287090b9a17d452b8a93101e2a220a6ca0b029a05bc0b94185801a19bc33080bd064105ce07e80b50db600343ff866f0cc2088c00c80290442009c386871101ba0b34488852b1c262b6c1f68e09022a220c3b18f330c52293450c8a29146a261c1f58348829b00343ff814d116218948a0414d8cde1984386864f0e2104b62d984d280372bfc27e845f1ed50036006801b029a256c50189d10416282200dc01b025a05be06980f90332061c248412d8cd219bc0b9886d072e05bc00d86010e2e45043dc847f025a008423781850b66067c21e836d0995061623f8661003200a433992e51bb6134c1b684b082e705bc00d86012282198400c8415033212448ee85a30b3e4b920b7c00d025a05bc0d584ff0b96207a0b7c01b001a04b433786610e1613fc0b2c0d31b61006e096801b029a207c3dd8165035616ea0b2c12d0036207c0b2812d05a1059607885d2803704b4006801b029a15041e384bd1405053600684fe803719bc33087090e1a1ee40d585bb09fd00360a680fd01f604b40b785cf03be0e8c18f801b04c200340b28acb13ca26f41018a4282df04b40b7814d02e603f407d86690cc2088c00c8673044e08840c282d103661ee489181b5033a0f043ea87d30fa21c5c112918b0922028c2c7859f0386072420e80f7001e102429e8ec9150615b428482f7136a3e62112c16f025a05340c281b301fa192a0dac0fb030a0b442e9866f0cd221b441284cf02ea19a400c802111b211ac052858f087906ce0a680fb025a0b442e9881f02dd061611282270356147440f80fb036a12720b9c14d01fa03ec0b7812d0cd219843398227030a06cc3dd85d302e60b44118826104f203ec2e981730cd20084413837d06ee028c0e684b7087a) (ReplayFast.packedGroup 6 0x38e414480030eca226444e887d1052240c4b181ff08fa14340b3816b02460b6400840e781ce2c0a0c1c175125e1032073c0e7059e039c0c18b0c844f1ba413f89268307060c1668ae6830703d4488838f03062c4c2fc822d01de15dc113805115c508b62fc918b12b624441c78b130c2e08b4470857711020cec2d5874d15f10e3e3ff895b01e9060e0c180f484ff23e44b8418384fe2c542fc838f030603bc2bb87b7087e2bba0c1c38f0bf2462c4ad827f162a0f3c30b822d11c215dc440833b0b562be40c184390e2a12c43c287e912f625ac4938ae2845b2b8c1168050887f0ebc1e78ae315a609c4028892703ba0fce260896d12d10e3e4888b1286771d342b8427f92222064984885907e61c9432383e323b615743d68a070e221d42073cb0d04fe039a14ec4df0b2e17042e1829d0c7509fe57a868901e9039e5818b1115ea039c07ac27f15a5039e0738b0d15a61f0428a80f515c60f442f683d912ea20fc407821b03ba17e43e0861712b6207c57380f1087e1ccc58484d10c2211e437f84eb160e238411640f596222bd42f683d912e2227c1d787c10a2a03d413f8ac9071e2ae213fc203158503d656981dd0f82145457185f9101e0ebc2f683d912ea20fc8ce8971113e0f3c49e852d016a09fc8e983bf15dd039e5818b0d0afa1f840738af715aa080c19d8ac481cf2c445868af515a62b8c1018ac30afa19045739123018602d456d8b7d078e077c2fb8617231616141ab822d026e03d456f835f15e20b6c1f0873101cd161607883ab10120f4c1f788c7119225dc48589790e2a161457788e10aee15c457c85aa8b0b1b940678ade8afb2c545988b128aef0efc4408137036e474a2b8c4d1099e121c21981b281db03b43998896887f1ccc1a3918b01e210fa2b5c5ed07b114262848d028ad3126c2864399845634c209cc3c70c0a20543928399225e191c3ab81390d6e133c2b3c0f92245158e213854c8ac30ea41158e6d070a0be20fbc3b106d208ac0678285016a0e140fb454b9f6233a22a0c371176d14f611582848a731b9468f40e781ce38da298cb970dd22fea297c4af17f914ae26d8bf883ef2a5c0fb44e38c42138c6c588131ad50bb6176852986d24822293cb8d04562e62291c3d5135112b62f0886310be12b228dc5830ae1145e65880f6891f1b9424745158dc21b9457245138dc21b945cd440590023bba1f5c80f07d50e8e00b83a287b3203c2024041902a0102090c57f0241016e135805a865f0f64197451189da3942273c4e70fb909fe3da827e885b0eac216432f82c60cba203c3cf07a22e720dec3cf07a22e820d6c815035a0f0420380e70b8213e437c8139037a2c8a284c8111a9912c630d84b0880f0f04073851a880b1b8474b43f9880e10141fc432199d6249c63b423f87564672028c3af06410106323879b0081013611f8051009a07da089c13503ad017e1cd811300bd140e072884689e72bec71142e389e60b8a27fc42f08190b8e3cf82e289fb005c3a041b98372098c134903488cf119c7a9826521090966005826904be41fa126c659049909460f0914c80fb09644f0883104a22b0403e44f5917a4502020c1ad037a0104390832688b7119422d8f5689db13b440988111ad1139e2738813101620446b641a18e5e0682276cd1d101a348a273c4e71006201c68f44e79a42203469344e39a4a201c68e43e98c3a0fa21cec3790d260e72269c6210d4912f630081b4896712cc5fe44b983c2390225bc04900a6074225ac05302ad12c647b8576844f12c41138ce8896712145f444b1844e2bc41b38cc28953332c69187671a11129626b90b8894705744258d2a886b0b6c1aa43dd821610d4858423187a60f7465040db8462036a238c17f08e1127634a877e892f177c2f08bd689231d9c5eb44858ece2eaa240c4d7230511c60bd802a88df19743b044698b4623a206bc3c301ad0ff68ff888487f30fe41fe40b187ca02c2233c26d1cc111461478297074910de37086e319190fde00383f6884717a474b44158f7a45aa046c113005500460468010881f02343ec4409811a20ba1fec08d0cad0fe604687d687ef145c43d43f58bd21d9c3e643f3903234ba1f8c6d70b1a238a1f6c96b0f6a3a5c8cd85b50a610fae434910f04350f2e75588aa874706dc76f43a1816a0e7e36d8716873320543af8d2e872f0f8c3ce87fc871f02ec49e41ad8e3a06b206cc60303be11fc30d839f01b2176c07580ef09ea00aa035c06b1c250dfe21b847086db013c8ea435da34a144a1adc13f03461e240db817f012e0742195c81512521bc437c835c811b02344fa820b14b10c867558926801b03c4006430982f205f40db42df886611ca163c50b234a1d12160c3c70c0a0b040fb805301d210943478540854301d4497408d811a2a3a0f2c4a9034a14320adc4810081023652c81e514f217d40ad8ab10c3218d4190815b156218640f28a790bea18e43ff8b31155615e41fb83190b5e04541df8a3b011a2a1434382c682b7079453c83f7054215e40ad831916be16bc08a8aab077e201451d808d06560b1e16389f482b70a842bc87b707e20fdc1f983f5139a076c184859906562a1c2f5860f105a240c41d850d0a1615342a58115024a1d8c0ad87850f1e28ec51f82db06e63f7a163c207134d0a860f291dd14f107961638a9d03ca)) (q (ReplayFast.packedGroup 6 0x118422d4135846e008c0c88135034205bc413851106fa42b4186c43f061a1b845ed82071a0110fe68a820717e10fee7a7826521010f6666c86e119a90d9e5e6844f1eb90cfe7ac8f6482df05bc1b38c30861b34641038bf4856b10fc15582071d8231f2155c3d9172908de15582cd059e1cdc09a81a10e4a1d443ff8c5f19ae0adc19f855704720ad411b81ed0b5a196401683fb0442155439e81fb039e16542d080f71f8a0c321fdd0a9214a15b4274909c867f0adc018833f192d00c60d08bdb1a0200c41fd44079c7e140c26740398072002a19fc2b7045606b47bf42ab86ee0f8c1ab82cd059e04d43dd81a11a5e09843ff833f06fa317c200840701fe0aac1148557047207b432d892d00622b2c8f883c90f2607c411085dd192e122426acca71a3212fe13884c08913358c26083830615101e39280a3012e03ec6d484ce880333646398cd1193e014466342ab80620ecc15540319a8e340410f8407057a00c2155c00b12fa12847be82651e1504d609a82ab059e0da619380228697027c04c802a864f06441be42ab834204d438781b986ee0f8c2004135834204d416582cf0536008c126819100e505be1b4836b198d01ce413851118be1dc482381b904d609540398f52826b06843878caf026a00440d0874b059a1d3c3fa82ab02dd00e601c90388557317c3fa82ab04aa01e403980fe8557384c7ff843f0bfe474c1c48ed5076602a20b7c77d0442317c3b8904304d6097c7a88fc1210504d61a5813503421c3c3fa874f059a1d2c6578c5f055605bc70980a3013a025c47e8489064e165426a8534891303ec28342ab8ab21fdc2e485bf0556028c04e88fd09aa14da1a5c1a10fea32bc3be834b07c605bc25f434b8342100438742ab8fea137a09ac1a10e1e1d3c3a582cd069606843fa8caf18be0aac1ca816f1c26025c07d81c9026a452c24485d10b862eba155c70f0fea1d3c166874b0ab21fdc2e485bf0556135634691f68557137c05181c905550d2e3fa81a1195e135454587f70ab216fc0d08c5f09be027404b81bb04aa12fc1a5838b05c2474c0ab44df81fe371c70944d58fea32bc1f1816f151612fe3e382212086420c12f8c5e807b00f41a5437f8b360dfa146c471051912f606a85d8825704ac68d44b98f32073a22ec5571df102a62d680a8834306841378d16818f186c25c80c6845b236c25d81850ab506861168b5f0322068468b443f8742331a1fdc207002108b668b822d078e16bc1fd801086cf0d9c60f422d845a2c321fdc20717e50fce05185a103ad0d861b08ef0803319ac00c43d984562e221d0c207174d0d862ab87f5097d0a0e73683a105050d0e1f7919d07a632ea19dc61f01e2396216cc33b19ad036630d80d303be11fc06c83fa85871c0c25e42bb86c212c2116c20d16e901361e38605128e01320d0c1a1059e008a0d0c023059a32dc13381a100222dd44468cd68343325c0d08b74835b002c250903e834318141e390fb224602d408a83a9034224a432686db0ec6261c44e885106763af417f41a184e20ea43ff833b047e23244858ebd050503b669783890083205439280411c2e1be427c40ab902a06840d640318f2634f2011cd451a2e2fcc076822d00220b646ae82cb0fc2208c273870f160a080c5ba83d300620ebc2f683d9015621844b4871512ee1b443c280230f120e3c885402386ae1f1c775802307c203c47e682c903f2407c184818102f20d0c0798279134200ac26a813d03e100c6779803118c232640788fcd03f2407c1f98cd90f120efc88580cb01860e3c03b82c3057609221f9c3d306ca06c411590ad118e232483d81c1038a25dc48588a900c63dc487586d1129a432c3aa845c85b303b43f0822d09ce004421f8d5f196a0b641f9820316e50fce1e983f318b90b666af8b0505b2325221fc6130fc2139c168843f0406137a21fc61307a60ab435385dd0a5a0ebc370840510c210fc64f452d87a632e46308cd9132243f40d8451581de00aa26fcb7716860ebc202422d9a2e03b4116801084df099c5ba422d84de08b2258c3d3119908b65f982030fc22094116443f86ca3042217c20316e902f638c8271113602f405a89668193209406443a5899203fa076c0ed1a2d0e3e07c817485d309d46c340ed802203b4174838f074a35721f9cf450d4e354466a83e586ca0af21d2c6e11ac504ae0958b78871f2fcc48a83d11ac60ebc2f688610676080c5ba86a719ad0ba60768011160a0e3c6b38d6109ce0ebc2f688ab12ea20fc5fb8c63075e0f44101886103622de41ab835f19b60d1467e42d983ba09c41e785ed0f6a0eac0288e970982080c4b4897116e622e444f82e9130e0b6466a438f81da1a941684347812e00aa1a2c2db1cc90cee15b8c5e85cb080c5bb42d9816a1e2213fc27107e503b6076826f84ce09ba139c0ef1d3909be3228b7481db3574168801104ce03b2095c20317ed03b66b28c9716ea1b941a3873301e20f948918adb124209bc05a8223114203b442f80f70256354a137c7b903be18148918adb22160f1c05a81311cd209bc1d282c9068a0b92133c20317e504ae26c812a826704cc0a1802a845b2dd40d2c60522162484064c929019219320b5c27311b9059e63e80bb16b1048e21791db09bd039e0d282668023039c57a4003876e1ba405d84eb0c220eec3da85ef03b6) (ReplayFast.packedGroup 6 0x2e7c011811d02b6018401881a101b20af441380d5030e197432c8705025d0366011836510f200da039c0d9172a01cc64940d98046180c03083a907de2324454890b057a00c406086e301b20e141f640c198ba0f94060415b8752018401187c7159e0fbc15e88c912d6047406a8879085e05465f28b270bf60e7c4ee411d8062008c19d82d081b30ea406981f1022a0be42b08c550d0e0ad456e40c197e2354421f820316161a1c5b94061834200c428840398c060362018c031198e00e466d83d3059e0684638876d19b2008c5d380610db6030466985e905b22182060c0310046331c01c8cdb03421db41678c71174e018436d83d305b201e60d08cd9004621842f88b4b0d0e0e84576406182ca080c5a540319a2e00e41668023059e068463a8f2d006230245c481dd05b2304413881a118c21ed40c682bd0686315446388c90bf622e4485896b07da0a0c36d82ef02ca108459a403183420b3c63a8039059a008c1b28061068623244858031193232e45fa822b04e20a0c30182e480630b3c64b836500723cb403082bd0f6a0b340d082cf18ea0d0c464890b118e228c0118737091608ac01882711c5e0fb405a86db0dbe1b9c18a8079018205445f240c183ba030474782d709ca20d42044079848a1a74159406188b600e666b8c5f1a2e06846b18023059e00e422e806100f21d3408e8c9707c6008c1678365034231d41158031079e08fc15e88c9121638bc05a88db0ffa0e5c3d1812f9aa612ec8b4841902b50476166802306ee06e407d858a80f3360c01c8365059e0184166802314ca0af403c822b0556324c1038ae10d0e087203cc023059e11741bb904680730d940d082cf18ea018416680230db61d2c3a786fb0de605a453283ef1192242c01c8c99073232e201cc36500c206841678c75059a008c37d874f0e961bcc0b48a6507de23244b586db057a27740188039172a324c59e8073840e1a1c570406198be0adc03087ff034201e468c87c3034234643da82cd194e0b3c63e8271076208ac5e181dd07b601cc1c34079834201e41678c99045601843ff8bf51b06008c16786db08ba06841668cb9193209c463a8d7919f60b541bb8e31065902a61318f3704ca40c203cc0610f861ed436d87ff059e00c464b8d8304e208ac1e781a1059e31d4011845d06ee33e47168e7680c30adc01182cd059e06840308d1917ea326465c8c75045609c4142889d10a2081c1018b0f16ee0c64343811504420bfa030c7ff059a0b3c3da83b500c231f46538bc3045609c40ee83db115e01ce16a8d8319c901863ff82cf0062018464b822b1b06008c167845d06ee40fa030c7ff059e325c01cc0230df61d2c3798169059e1fd41e782cd045609c401c85af07123b546dc80a906ee384a01cc3b50f6a3acc45782d5176a080c5a84031859a32da011c039183e04740d0803109ce008c01c807305962c146048c611862312c631816f0762018201cc489006204740d0802302de00e466c8cd1198e336c1d785ed07b23efa01cc031004605bc01c8489023a068403982cb160a32646478c9b18fa0ed403040738062008c08e81a109120b44039829b061a008c0b781a110460da485640738062008c244811d03420c34011816f0342208c1b490ad06d2008c0c881a1049a01ca01cc489006204740d0827d160a1c3c0118823032205bc8568375007241ec1158cd919a2331c66d8c7100c317b47df403983da16b47fb8f71032a099480f833d212100c616682cf034212240188c611812307c6258b891822147c0d7826c80630b3c018803918e60d9463e403980620684166811d025e335a018c03901fa0b3c2d6848900f20b340d084010766411c7bf874f035a00c201cc489059a0b3c0d0803900c231846048c1f18962e24608851f035f1ed41da892703ba09fa030c26909aa0d9466c8c7319a212fc64f403980f2047416782cd09120684200826d076600e40f4882108cd00e61668e131c7e1cdc8238f2f001600e481c874f1b9a018407c8f7f035a0c5a097c22b07620d946808ca71a3634645e18e1f04e21edc37481dd115e0a14175889f025d01e61678c97023a0b3c1668079091206841ab840104da16b4115800b10420df405181cd01ee118483a4079859a0b3c08e807905e212240d08357080209b41d28f2d18ea0fbc464890b10421d4407280ff016a351464b81af07f50e9663e822b09a90bc603c82cf023a1224178855724160e9226acc7d09aa34021d2c1a110420e9219fc237067d0e9600d8751074a03da178c1a1059e0b341ab8489023a20841784489823a116e0d08252874b0e942394079859a0b3c0d0874b195e116c71f825500f2133a22dc1a1059e1fd43a78357059a047412982f0889f0e2c4484407802e004c0c743fb927a033c64f42f1829e09b66308c091862312c0288c1084c7097c1358f4284c3098413482632059098681f825f210104d61fd826304da3d0208ec135023a008c0c8877103421444413837d061a3ffc85680d10e1d047609a80fd059e0b34905811d18be06e67098725080d06be1d8845a823b04d416782cd01fa03e40dc8725034202d41ab8c5f19ae35141bb83e324161eec3a887ff05e2101c13081af023a113c8f883a7192e116e11586e91a3232e411f88cb1c5d113e4be822b055632646478c7d0bda0ed41e88860846f)))) (q (q (q (ReplayFast.packedGroup 6 0x26c1058bde81030b340a484d3010105267c289210193082c04d808117be0ae45f58149013602c4310815b09b608845f480b1092e13ac1668bfd019212144b789030a16126c136c227174108863be870f17f6209c5f384850851056e304852e8293026c24b8f850162052409c852a8293448c05a8bab02721824316892512162fe437280cf171902161b2856081033e1404d820b010a02040a089210e7a02d45fe8bdf044e0b345d04081810a082c5f7809b0162188424b808110421df415c81490c5a2f7c5fe80c912d225bc4818be90f6a1214780834f09d62faa0a4c92512d62ff4064c927085612445d240818416026c7c280b10c421814160804d078e2b6c8918223012e0ae407780c9225e1d342678433010216947998b8c81931d2c3a784cf003610cc07b408584163e145f7809b0c42021449088230e1e03245fc815b0af216840a4415b8dc643ac31390e28193056c5f0408584162fbc04d80b10c42125c06488230e1e0884042877d057218b416b8485058643ca042c497075624944b5808517f908865eb8be70dca136c87140c981363e1405886210191056630e81590f76077c2ca8d2b02ba391c20d91f509060a320acc3c702b1026e7c280738b5e0e3418c81311d4e034c34388dd00e6026c1104085816202143e4826d0ece2ea216ac3df07b632b215bc17900550a2e1f18354843b02c45d5420f830e188410e8f1b1e76083a0c3c187174608145a341ad82ae078499941878416084458e40d984e2076c06c416f96d2249c5a0411d87520d6425840db835a2e02058ca4f01b602c42ee910b0515036e05885dd22163de2058ca4f056e036c0588789030e442a058c11d056e23843c482d501b6161c446870f023a2e645ef8621104e02d40ad89270dd225cc25684db01622f14113816e82b72fec16b86e521c5036e0ad80db056e1e2405a910b0b8616fc15a8587111a04745fe8bdf023a249c4b48977123205bc0a882271791036e15b88e1023a036c16ac57906b60ae206dc2b7111a188441182b50b0e047406d8bef17320b54316852b17bd0b5e5fd84db17c1051e0a383f2856f04746154263965208445e2424d880e007489f80dc835b1e3c5a9415b973204765278f87023a1e24885815b030f1c941c7415b84163e1c16b811d0f12056c05a8c81016205bc0d68d1c82b70b5c1058d228293061c07b411d8416082457a8f8711c2008416b820b0c1a0ad416c83df029205bc0a8824d0a961fac4bd896b02b60474684414985ae3e1c16c82b7056a188441088e10042082c38780db0a961eac17280011a0e31ec3718d0a81b71e240d1826306b606dc2cd81cd01ee052406d42e58e1e0f7c306854b0f561fac000897b12d6056c08e8d11086e343216cc20b1a4904760b6811c85af082c1048f87111a2bd216ac923124a25dc4b582d5124e2ec45ec837117c50b565dc8c0106e22fb2159c0f105650b0e37486e317b90ade4ce910a856b0dcc1a242b38e6605d2059c2b301663d4a159c0b304d6411a058c62101621a92158c5810af634b2155caf510222c4a145c5e516b90a161f0824f08690a0e32c865b058506763b9819c84ff06cc0f7426d97ce02145c94263834604fc3c480c3019606dc2388097039d07a604e8346835b09c41fe808482a305440d6820b17d506b66878151835a082c0d681e902a2293c1028b5d03461884885888d0f12170c12981b70e4a10e46eb4151835a054410288e116b905460d6860d02a205bc1028b5d049b293c1df813f03de093468180d119020d6c2bc859b0a2d09361df8a4f027e07bc885888d03463414685835b0d4e06dc2cd8c83012e05fc07b81cf09ae460c1b9892319d630dc45185230e2a10e48ed41ad83d22f1c0d6880b047e02ac5ff41ad978e05440b78211035a2cac52783bf027e07bc5ef80d1077e04fc0f780b5044e2e620d6cbfd035a3dda122c27105610886301816501a613d20a8c221040a082c0a8423f978e20445fe4221978e00847bb41e9844207a45fc820b1a3907a63108511102607a2110c23f04162fac11f824504160844310882704422caa122c23f0422082c0d68b2a847f343c0f48621104e3e0c110c3bf11c216bc52781a30f120d6c06581b70b36107c04b80f701b710e406d41e9835a3e0a0dcc0eb099906be30d8abe835b2234527418d861212e20c3c5e3010a1374290416f9742082c65541699a1e160467f415b8642338a0a8c02116b904be4088cde825720445bf411d8f1e0dc418185d48227165408940d98be21ed41d880bb01b2249c4b48973117220f44ae40d98dd202ec1458926811b02740e3808c81831ffc1f18d2f0a2101e63bb8767024a2582030c00b0fea0c52018c2651f6500360068d1680471b6c46d400d85b20034011803118e621e40068ba707a201840d08cd9075e0fbc0188c73119225ac0118b4b0842277436d8f35044100c60068ba707a201840d08cd9075e00c466a86e310c217a403c8cd280e7237428a80fe801b06846b183a900c200c4011811d1e5a003416580d501b20d0c15e88c7119225dc4b580c110f20544095820313222d0a006c2d9001a0474796806100460af4039400d804600c4030811d1e5a030416881a110460ea401b821d06ca06c437183eb04560af4464886116da14cc48585dd08fe03c400680cf016a0d8208ec11d0596) (ReplayFast.packedGroup 6 0x1f8439b881f0422079402087e10e6e207c133860f0752008c109820305962e62109c2031741008e404843b080a25ec101896b17322f7c4ee82f301aa008a108cb4116fe0ea410882cb168908460208b750c1e10144588b68841f061c105c2cf034908265fe820316fd04be09284eb0eee25a44b98829107a04bc18941e584062ff20bdc17b030e0794102cb4d03e3080c5d541e583ca07c45c081f384062ffa0f8c041166206820f2c041034217dc29f81e503db2fac1018b7083cb01040d085f7034a202425e8505231615e40f282cb10120ea407b8203168a2dbc5b4899109d6179c201897b1306044441f850d0a160bd48ce41e5897a2fa45958bdf17a6049427585eb0806143447f89771b6a0b2c5d041a597f2080c5bd41879732080c5a0417b808224440d04169867e08dc2318fb8815713ac2f480aa82bb05740b4880f100a35aa0b4cd1d100234920aecd691ade202469141598082317a0a8c04119f1030606082528293010464b413980822fca097c5e90ece124c24a835d07e904ae37186e118f1041e0208cb681db01046a940e78082358a06dc0411a2d020601c83188083010404040c781b62dc2055c4030585018690581ed03e10106030880b0082082c5ff4061808218840bd82530272343c03086010f72391423f815d018d01867c1862b0c5204e452780410482343c31082530ffe1934494892103ca448c56d87630db6342405880b5022a039a020c0ab00c2204c31080410a2208445af8b7a8157018440980410ffe18842888a4f0292088a030c061008218842888b5f1f0501860208a4f0c4214443ff81491f05010602081390ffe018410580ed17d501860b4804182720104030826d01560cac0c340618ffe04bc68783e902a1010631587ff05ce010416780610816083a030c1a505ce1ffc02082cf190209b430e862b01a616bc11f8389071a082476a855b0f220aac390879b02b2041c11684a900c2437c1408fa680830b9c31586290ffe293c3928d2f071209b40208af9047e1424102812b03e60e8c254877d1a12098c15c841f042509b609c8d0e84c7166c86e42238416098a0e9c1d31a4902b609280ad064504be0978cca8273088c1058223040a04e45ae4223827230aa0d2c12b040a08fa0a0cb39168e08ac5974139949e04e43ff814116be052632281a48273293c09c81410ffe24a430283c50816193434683c704da077c29d8621124222348918adb06da0134120877f052a088c0a4809707ce0c2416f85a503aa0cdc13d82b11e66202c636427b8a7618842d2827b0519039e07384aa827304e40a0c4ed0c42050412942c38ece0b1a0a0c23f02820824155414180e6050215cccff102234e215acc77184a08ac65e4141949e05040b4c20b047d050628485e10ffe18840b481410182187c392864719d208fc3c28d2303ba05b430487b51a1213ac2ea8907121a1fe4433847912c6037c26841418c4605020b4c5090a761ffc3108169018234bc3238a07071207cc2d28379051b33fc05884a484db1ffc666826c82f305e43b4426d859a138a122c20717f902060408a4e84631fcc2198248844308c465683d519d905161eb83d119d1020604082051fb9020604082cf028908760628514828b08747c2822104da347430680810c8a035c06886a7028a0f0c0f78131048a340c26d8081018a00ac077827901ee0a3428d86c1185d0a363608c3684db08845e3424581023324062802b01de09e407b86c1182d08867c2808101ae03441e181ef0262082c062802b01de09e401f80f6843b020443c8b5d010221e47bc412b82562d720e9c53b0a9506be1ea8244800b0014228417b89c6382a0b9c3d105a905ae35382b482bb03bc0d740c5818a05aa0a4c7bd02e5032e1d482fc8193101c0e740798a4e01e45f4409b92ee2ffc2a08bea8103020404d8c80816334242018cfe8137020404d8f85016218840a487c1043a1ba40ae80cb01921df425481d30c4e05ec86f874f21c9074e06484a90efa166c0e990e70e9e43b2065c0f70442032c4ea4221924e25c442b897310c61ba413684d7095e12b430680b50f262efa0aec21d029202047c280b10442050413d815c8283028c0a0415d81623e1404081490f6a1f042f1821d124e25a44b7890302ba088425780a3178e343c0ee828d0283050439e85a107e607441848376851b12a468484eb069d08860ae80f702d232c2065c1410e7a032c25141d38e1e209c0ad90eb0b2a074a10ec0810136340a0a4c0810292348c051809b1f0a248456d912305820b7c11141d38efa12a4879414981ee020404d8d031a4602047c2892115b6448c08a80b5029234220dbc22b185d0576304860d1781056e37485388103082c0408b98819305040ae81d30e7a105c06184708103082c7c2808102b60874064822082f71c3c41390f2819305ec0e980c882f705ec0bf81b70f2603265f4892712de21440648b8c844308845fe41d38282165427781f30e7a074c0e8838b0186025c046426d89ae178420184810b72129a110c20b1f0a2b6c8918081016a0454490815b013607945f4814917a5079656d91230446025c49082c106fd05262f084d70806160c0a489250c5a16e42db81e48293213c088836e81931d9c1d5822b06ca0bec1c082bc8103082c7c280c902821cf405a814902b602041368bfc82b7)) (q (ReplayFast.packedGroup 6 0x15e0b480f680a7006c00686890c2e00ec029403f803600fc00686890c2e477401d801100a7054c1be81a8800b151c002403f877a031400d803f00ae014c07f4057803603440fd405381de014c0d981fa80a707bc0fd403f80360b3c30b918b23ba18ec0c68011053a11d4219803f01fe1324029818923da0f8c55e81a880a7462c31d82cf0c2e063401f803b23ba11d4218820b059638fc219801b0022171c2e083bd00a606a41bd82db01c20a2c18e827500be061402b4053a31618ec1678617031a00fc01d91dd08ea10cc2fb80c50036032c037805308ed00fe066803e81970b3c30b803b23ba462c23a820b059638fc0c6829d003600442fb85dd0c761a2414880ff072a1ffc21884c90ffa032c1ab81e5037a08c65e3820116b906f60de83af10c208345bd86e116d1032e7c4914f166501be2e385c5077a15bc124837b054d00fe2e385c5077a031414880f9071e08c4206401b85d2006c8c5801b0bea032c17a83bd007e0ba4132806f018a11dc23a8331086604cc0eb81d106e6101c1258fd90639032e16782e9007e006c10f8689231617dc13280ab1a46477431d87ff1a1e34246658b5d178e032c681421f8c2e0a7410f42f5803600fc167829d06210a9e10582a70a860e4a105c33108ed032e30880ca807f0b3c01f8d1d007e006c344820a807f006c07b82f5007e0ba48c5863b01ee1a24132806f040617dc5bf83d10bba1ffc8ee8b69075e1b84430835703ae16340b4403f81ee0b3c01f42f18d822e0a174c01b0d120a9417486c105e10bd63608c3485e3006c34482cf05df069468e42e98036168c07b426584ca167c00d426584ca17cc00d4265a316006a037c0a300de0b3c0bdc26501ee00fc101817a85632f7c1018b688557170c45b4279815612a2139c5c315f9099613280f682f705ec5bd42659a3a1b041524235840e3472119c6590cc9087e2d1818c83c32d84010801083a7452c0f441ab8a96074c689418d8c760c3c31a417f96761b8c5b5414f8a262e443718be0828f14c45ee413b967e123c5b340c185b61e2409f86a7077e0632059c1a10181028613680db00fb081c09c401b83420b3c28881a1059e0314172807d0142003406b8827028e0ef4165801b016604cc0e7813b06623674270413b88e638fc17740b383420b3c03e80a1001a035c41386a701de09e414c80b3006d044e1af82b081af0b3c01740a180de0b7a00dc0c505e201f405081d5034200341678511104e006a050c07d05ca03140d0817f08e202740668113001a0b3c0a18cf70466150c444407d859e003416583730296003435381a10a22035c0e6882705560b94165800d06e6035c03e81a1038a0734413829b053208cc11a830101fe08740f0849f027600142e085c90ba213dc2d2842507ce028423982e90356159206bc1a1001a209c28883730d4e0b2c17280d7038222940ac827301f2053c14d82f504ca422c848821f1f2d0bd678a8f6b1ee2087e250821e84e70684413851101fe0a6415540d781ae028c01740d7801a03140178475086604cc0e8407d818a09cc23880d7038206040d0800d059e0b2c119807d0a22209c1554273818a068417a800d059e0b2c1b9807d0a22209c00d81d104e604ca00dc2e50b2a166c1ce801b01ed0bd606282f183d2068c006408d83820232177c46702b10bae1d7886085cb01cc16fc0db00f301e40ed42ab829e00da120c2ab06be0902020c041173d0036020800c834301040d04011808200420b3c04102cd00be020802e85b3010458242d780822f3a16ac041159d0b1e0208cf08587010453242bd8082351215cc04119450ac60208b508557010467a429580823392146c0411a7909f60208bda84f701045e1426f80823402136c0411619099e0208c7c84c701046084253808230c2120c041189508fe0208cb2846f0104653422d80823572111c0410a520042038c07f00e211ca109c47503e611ca107cb5b040e2ca2102c805170107ce2ce833083e31ffc666815c83db2dfc4078b7a83cb348c103820d1659058e20f86d700923c420afc041002206241218363201e057c0b18bc083b701045ba412f8bf22202065c5f10f6a076c09740ab8082008c13740798082099a011c0cb1662032c01181ed04fa18641d580ab03e207941018bfd17f2203c014807883cb18644ac802904062ff45ef83b717d102ae5a68b7f01562d345bf8b7b16560f443718619075607cc23481e483e7203c5b485ed04262182055c619103221644ac802909e215e45b48b6f01562d8a065c1ed0046032c2fb81f3040a080c5d58bff07a6183c4888bf91012083c5ef8b8d0362231c4bb861701e2243c963420f8dca185c28280f7005213641828be8840b032c0de820517562ffc5d0860f12222fe44048853130620fc0d88b8c840b032c10181f38bee24445bd850503cb2d8c0bdc6c1166d032e01183ab019607c40bd82cd02ba080c5fe8bf917fe17c437183d3046e218203ccb8d06ca01e20bdc1bd03e216241018bfd17fe12cc2f8880506160d9415240cb97022d345bf880507a6185c1114023808209bc0bd8023040a083c11681e502f6008c102820f045a07cc30c880f0052080c5f484b3024a1ddc065823786ca2e32116cb81165618645bf880f07a22dfc111c02916de0af4109c365166d084606a8832804707b40bd820f040a) (ReplayFast.packedGroup 6 0x27408c8183038207342c7863b00361b4c2fb823d0efa0ddc40f81e905c603ac06281750b5a06640658698830701e40e081cd030609440d181e90c76278c3f7825781d623620c1c0790382073412b818284b303dc68e4183812e028c0c1425780f2073430a81a303d2462c31d80eb031a1d340ba4251812e028c03c81c1039a060e8c5801b093e07a40758182849701e40e691dc847b127c3b48376809301e40e385f921f60e2c47181cd0186006c024407980f20dcc006407981b60ddc07e878900f103de36080f68443116407b4087810e03da10ec45301ed084e22480f68423111c07b420f888a03da105c44301ed07ee22080f683e7118c07b41ef88c203da056c5ef015907ae1d8853c814f0644176406580ca029a0eccca5044106f600983a28367480c0d04009801206820d4c6f50341062e40c818a808b17e447180451125067e22a80f6831303bc16a9119045a15ac04682d908460a320bbc00505a1051e0a78146824b30bc5978125182d05c60eb81a90021029600b801f014905a60b4847701ed05be5e3880917fd059e2508d3680a7014c07b415f8b7a06820aecd570ece33820abc57f1a11022604480f6807711d401d80f682a706d47cc84991f35020e239808301ed052e20180f6826f154c2db8550826b109c8d9405380a6117c2318ff2824f3c1c0cd8f74823310744a5841e821f055c0e8410b99ba35a43b38d548207059c13740ef875e0ee4133408d83421442024c097011900ee01d804908c6112c7af40d581aa31aa070c19b1e4902e632e80b881af17dc0d040d598ae1d9c61040d18bea11fc08740cd819a03446068c5081a31b8c3708c04819b352460586e918cd032e3a4870e808f1ee402340a78d524ad204fc3791ee60a8a04cc16f16fd024e002814881170684073407586d63472037c80f162500c60188f1904be3c5a018c26b0061017e005826b04be3cf2024c4610075011e3dd815d000d00ee1b38465179900be0668b25041a2ef200dc5c10205001600d802f000a01bc00880d50bea1ab2002c01b005e0014162868900bd001616582cf003600ec002802f0d12011c024837d011612f4458821100ea207c37b8e3f12ca067a045c37d0022022c176859d0b2e054c2128257066901d60ec88bb01ca01d2045c37d002221341bc841d05da0cd42c9825680eb024c1be8e1300d901261be80fd01f613cc03a88bb01160124236841c80eb11ac08c807506a202942af82568117450c02f408387ba042c0534077887210cc2d540478036011c25e801100df00bc344805c808f006c0178689059e0b2c023801b005e1a2403683bd000a0b3c06a88b11066207c149808b01c1011e02382310021017e008805d8462081c02bc20d1655014e78f84571e4100be006801b03f637941de80d103de04dc10e8052800b001400683bd003600ec06282cf059600bc0fd814b11c2379415680d103de04dc13f924f043a0d2c03b8082800b006c344800500d900fe07d840d054205d2002c2cf0036015c34482cb000a16f401f8047802201bc10681ec807f0b2c01d801b00ae004434480050b7a06140a580cb059e348c1bd8cab007e165c0f582990536049c0da86e1008d00fe008815f007d011e0de8b5a807f035c5d640058036015c0088185007603bc07d80fd00360dec31882cb0296185c34480570196004406282cf008e16742cb846b0696027c236809903120c7c26684cf0bae49b401f800504b204d41308293053e151402e881700bd01763ff801100de05dc3f9825104923b242548193202d001607780fb00760b3c00d805701961a24165814b06f603f4023846b063e026423685970c621ffc062805d000a06cc0da4047802207ac02e8047014a01d409381b501ee05c425084991f3107ae12c80f709b2079610781bd841a08045e240ef80360dec165814b01de384a02fc05f035506161b5836319d104d625084991f263e0412d8f9881df00ec02b82cb0296006c1bd81850c621ffc34480cb00220314167829905360a3c14b80ff159603bc002806f026a07920dad09b2146126c7ce413586f6052c0088135036a03dc04486e1195236ec6734005852e0a3c14d8817098e0f9c34a851d000a13f411e41b586f6052c09a86310ffe185c2ce85970426132421884c515e606cc26381b50eb212720d9c01100de07943708ca902be339a0c2ce13023f07cc093405780ae006c43c806c80af0b2c0a580d50076006c02b86171162450c41987ff06f61a3c14d808b1c2611b41fb91a280af21e402b40d784022d3a066c20701ad032e00d801101960334103827c819b006c06580110d1208341038b248197006c008826f177a1a2406b40c78ffe16f40ae405f841a031a029c05301fd00fe8538f9f0936427a01dc05f2316032c00d91dd002200fc30b803b01f6236431d8689019a2ef406bc20116a9033600d86890bee348c38a87ff0bba004407d82cf16ba0eec1008bbf178a047c17882770e8e03dc4b7897309fe240c41e8bc103d615fc27585688197017c31d87ff231617dc8ee868900360b3c165806f802201b40f2820d040e0dac1d78b2516360f2c594405f803600fc07e80fb001a014c0fd4057803607ea029c3bd018a0ab40f781b300ea103201fc01b007e00448ee887903f500fe01f805300be185c8ee803b073a015a02fc03f01ad))) (q (q (ReplayFast.packedGroup 6 0x37c4828563009502661ab820316fe00141e883ad01322dc45b7800d0c320f442f482eb0ffe07b41668b3716a62da45a2854902da052c12190131ee64042031c00d0b3e0d5c5f48bc716562ff42f58005001a2e345cc8bdf176e02ec1e683eb05d62fe43ff82cd1742261c44c88a30a4606bc38a80a0808700342cf8be9000a02746918b21177a2e3c1db8ba2802b005c00681e106ed000600691d90022000400a800d04e6123410f874d1bb5005600692b70002005c0088015001a18540c6858f056605da00ac015001a18ec00282cd00921d3c2b9816900c6009c1524015800a010c16680490ae605a403182a500be07bc7994001802e004400080148137332c5ae8d031956036464040158092005404d841f02d1026e094800c8003005c00880a302d202cc32d800d014618ec00a87ff04e60d5c00280630d1e00ec97986170866462c10a85c50bee0ddc5038037059a01543a681d907ce13441c780eb125a09241d3800107de02644638203013500060d58001054a053c6814037801a00dc0bb40b3801a028c00a91f302d1005600a8013080e07440998376807f00fc85140ad8efa0014387812b09520232021c005024500fe7a78221213500ae8ec800c8047003401f918a802f00340088043002e00ac488802b01f6003401181130c75008e01580fb001a008c025407f800a2fa45c78bbd17462f040a584eb0159012e30b840d099e1d3431c4023801a03f40e488e30b3e070c166895f012e028c07d800506a610f4497818b0cb22b44082800f0636008c13c81ab056a42bc8108325212500ae05180fd0056012c0e4800d11c605ea025c0a3001a00fc468402b81fa448c051817a802f0044021800d00fe168c2cf80170192020a00bc01702ee004403f8043005602fc00b817700220034021807f0b460014025861701e2256c03c404b8022010c03f801702ee00ac00685a30daa167c06480050c5e18c4078807903c201840258e131662033406a870f042e02368638f6d0442437a03cc0ff01663f82025c04300fe003431887ff0022168c00b800503c201847098079186a3084636811d185100ae00685a3000a073c7f283390c2e03c4359917b01fe024c1268adb103d005e008800d008601fc2d1859f0192001439b82cd01da020c08487ff10321d343a786311036001c3d580170056073c7f286850a02196456883ff011a08ec533882b009500ae0088043001a01fc2d1859f0e6e03240418109103218c440d87ff000e005c3d5874f0e9a18bc16680ed000a00ac07f84d1090e03740f08061042e012e70980d5018a43dc000909300ca3f3a015c07b01d61314099802b026206b200bc7ab002e004c2038dcf087a073c568804b027a050c07f80ab04f220ac0d58efc8193107c2c680c882130034002895b02be4844059875102ea32bc393407f8022075402181710212063c03f803a824704ac091814680870044021813b82ee00342cc8615031a0acc2c74123840604ea021c00d0b3218ec369874d008605c40b481230b19010e006859904e61854021415183aa05c40b481090969053e02f84a11f1e3e5412e8f12818b031462d409996fe08141f788c912d602620a4c1b502ce054a093c127034e064c784413b82762d04372817e82570014691812b029231fa070c0e1034e064c79540e181c23f5a0a4c6e302b6352209fd0db21a23f9480d41398712459a083cbe90402081c5ab40d7801a17d406b8011020e017206bc00d01ae16641b981a303020bdc0ea81e90c7603ac40f81138e9a2362083c5f90019040e90b8341065103be1b982db09720e2401e40e78a4a450a071c1b11192242c454808481b745c46ef40cb9f92083c7e340c598521e3c63640658d9e019435482af1291030636a835081671acc264843d003b007407f40a181be024e0ba92108117018c46980e3226101f640f82f280830b340d240378c2e168c8c582b3031900360068037014205ac16f4037806e09ec1638005006e022c05985e9019601f4020822d059a0b0c17580c501960af2020c08b0342053c16a82ea806f024c02082710552032c03e800d000a022c1dc803704de0a5412986e9124e25a44b888a3113e06bc29180c10512037c38a83bf016a05d48e940378116036c16b8241044e080c05a8789022600da06dc08b00a20af2020c093019602cc03e80db059a022c1318237008208fc15c85e906be1ba417540db81b6001406581a1016601f407384fb03420b1c0c440cb81b60b94065826d041a076a076ce3f12be020a065c021001902ce05980ec818b1ba40a440c1846e040c49e40b3801a238416f408f87760ee45a0408d839e075c041824d07fe140441580fe80fb056416f800d00fa0d5c05080c1058e036a03ec00d0166008406d800501160af40a881490bda1ba4046807d0021023604682cd020e00140a48271048603bc3da800d077e1ffc09f8789037a02d409c82891c720cb444c876305a6228c18e8523011e244a04ec599004501e66ac80f718b5015640c84f08093092c0248079038207340e380a3013a025c0c180c5256e006c11e81e90196015413c80690efa067c0dc90bd041643720dcc21303f6430a0cfd0d7216a067c86940558be601520ccc033041e42f208cc6170371032e4978256818b060c03c81c1018a0ddc3d289e2818b092c0518079038e) (ReplayFast.packedGroup 6 0x29c1be822b207d00560038005002232040018d230dc600040068d09089a332c00a88ed046100560088d0909d600040ab80031a4617b4003800519021b8c1dc87b502c218440ee800d016a03e400e801b127a25a465581f11155000e008800102c218440ee8191000a00342fb801716ba2d7c8918b310ace2b6c681801501fa349408a87b70006055c1608d0909d6179c00c8577003623fc28680b123b201dc239401d8bce13ac44c801b920a20a42a684790269006600b8b5d16be340c68485e709d600040ab83df0f6e2b6c08a9123016a29540b0861103ba064466581550032040444c889d10fa2414414890303fe153c2a6847b08fa14343c3878d00ce0fe2001c011001a005c5ae8b311a4a448c06180fd016a00145af801515b614ec00088e1012a332c0268019113221241978ce90036031c001401b800206441278c3506fa384a00cc0051902033c61a401784020002008c2070001001e11a80018002001c00b8041003500060038001001e3472003c019000201cc39b80010022007400680070032168c07b8c34803b000400687370032001c00e862f00fa167c2fa858f000a027414183c102ee11fc07882dd011613440ce8246803b0034458800080332bd400d82cd1622006456983d1000200140068ae316262b7c03782030dc62b0c0f0831915de0454071401b8002003c0bb401980022d7c07a4017800e0004002800d03be16bc18c8b5f0722185c23f800f00720594068851908de0432008c33b02ed003e23f800d0c2e22c43a7874d106603e42684007801a4774000c011000200dc003800e802b347464086e51a05003e015800d000a005c07e8169009e0374012800f03021b4c087400f801a4adc015800d002e03e407e8005241605a4027801907c2003c16680dd015e078c01d82730c760f2440f88d1082a1eec30c85f301b615d400a4019801a006431d401780560034002801702ee06a400e80fb02d200ec2ab8e3f0036185c014877d002b02ac13c80148037006c0c086d303aa12dc081841e803b003431d80170033044c0bb4017859a03c407f80a30276008a007c00d01fa16240a84007801a00442cc859f0b4600dc0008007003a003c1a48018801f00440008037000e00740068599002e02ac007859f0b46020c084815f015900760068599002e02ac0e281bf001e167c2d18005003a020c02986d51f8a049432c82391c250076007800d0b3e168c1bc86d71ee61a4c07f801d001a18c431785991662131c0d980b907160e240bb82bf0699007600687ff0b3202ac0028030800f00440008037001e00342cc859f0b460014003801d0ffe18bc318808307e20de436b8f7301561a4c07f801f0063010c6918031059a20640b9809a806300342d1817a803f00342cc8b31098e06cc05c8177057e113a00ec011000200dc0038019801a0aac00785990b3e185c4ad91b302be132c055877d04f20394041811f002b02a461a4007801a167c00e80190efa17e4002806103be168c2cc83490daa109c0078579000e0d5c0e588e321f603e41c483a7071a0e4422787850d6e10f430b895b003e1ffc3ae85db09860b240bb8737025a1d3c00a80d5096612a401883d107de07e40fe88c712ee241447d813702ba356a00ac0a90079001e006859f003a00643be85f9000a01842d1859906921b5400781cf06a2384c09886b7082203543ae843d0c2e256c08d807b0ffe001c02c84c3002a1cdc3a7803d811a00f4866908700ca3f1a01ec30708263da200ac0cd0e1e005200cc00d0b32168c36a800516622b6c0e583510d6e4bec05c87a71222006200ec00d0b4616642cf83490daa003c00280ab003a10f432c86b7160208e41a8844f0396014c09280a904f224440488224801f00342cc859f0b4615e400280fb01fa012404b85ad03860724034800f11c602ac0a0804b02ee01fc02a803d072a01e40318353018101e640d81b3055617243b481d280c71df413c8199019607e480c405581fa0e6c17088dd03d1012e07e804b05c203cc0f4404b801a168c2cc80fb0386012403188cf23dd00de000800d002200140f080370146025c02581c3039203bc166817a8097025c07e80fb001a001400d8273009607a4099817880970dcc16d914b03ea0e541c68799037637a201bc01100020dcc00681e100f207540be8037118a00ec19988d8806f0dcc00681d502fa05c4099827302320dcc00681d502e2050c0c09105009611dc198842501d20e4c8b3803700aa02e203cc01100020dcc16d800d03c200142d1859f0b323ed403c808f0106042400e881b087a1adc09c8232811f1b5404140799f6a0b6c0bb808300c70f8436a89a123dd012e36a800d000a007421e861700f21adc07582b706a1007603d801c802f06fc18488e2802b1df400a90c7218a42ec39f810a802b0c1c2098f66800700146658d0f1902340c68e8d251956184437283b101790006008801700020054001800d0bee07342cc859f0b460ddc1e0809f02f6206c084808280070054008801700020014001804b00c6023c3748186811f082402540638022000400b801500060ac4025c0051a4632043748d02800700342cc859f038a168c2bc806301322d7400280991a46023c6878d03186a001464086111a46003405d8145016233a452a8d0902da13ac12c82cd195609c449e80031132)) (q (ReplayFast.packedGroup 5 0x2009c00d0b26165c000801700b9002e00685930b2e00041f8802f001a165c2c983791ee6006400d875b109a0b9c1f886590cee107c01680130dae01a400a8001000a007400f800b004202240438195045e221c8a8893500b615e409f80231ef6157c7d1402384320a045a080b7022e103a010c75b00163dcc03481631ece0a040f38b40803f00342cb800103e600cc00f855f0042128407040218abe049a00fcf0f09423d8200ec015001a165c000819103ca0b3403682550112009c02f84a11e0d006e19380008033005400685930b2e000400d8069109a107c1bc8f730dae004c32c801d003e3d2c0cb821d0031007e0f98f0d09423d3a00ecd49059a095403580068037005400685930b2e1854000801d2132006c00f814b002e041a00fc02100010076000801d003e008600b802e803f03f407d8001000a00340a4801f0e9e1d2c049401f83ca448c387401d8002007400f80210002007c6198207171500860008191001a01b42fc86390e9e00fc24c81f31e8d0076000801d003f02241838f46803b30b41038b8680373d2c84c819b0422405400cc55f2141002604184390011005e0008191001a03f40528044802b00342cb80f7000d00262fc8576800f30d400082071719000e0038001040e000400380570006003c00382cd00020014006895b12221ffc1228207171a2e845cc8bdf06d60142003c003001a14ec0008191000a001c00485f923b2256c48887ff0e9a348c2d5801500c2029c254877d06fa005c6629043036e31ea00bc121199500560068617025e23b407c8570801308c40004007801a000400182cd000a30d46558c81046209c400488e11a46332c007895b0456340c3ff84c08007000c5e3800100ae001c0018bc7000a2e641d58bf9000200345af912316622df456d8bdf016a03f40618bff02de045437283d30c1e0aec05e8bb71742185c5c6836b01ee086c90288c711922fa41608977121622a408885e70a1e23ec0fb82870ec61e145d58229006a01c4142400780062f1c5fc800117fa001c5ef85ed0ad608345958b8d12e2227c0028b990dc62f1c4078001001a0dac175842d070602d40f588ed1755001e0018bf9000a2e645fe86e3178e203c00685f5000e2fa400a88691656034c18c80e711a100560028b990dc62f1c4b7897110a2227c00a8b2b00420c645d58115010a2e3200acbc7041a0002003cbc7000211345d5802100ad000e00080110462003400a85f5000e00140088c810006348c37180010042034c18c88d1199611340738d08802b001c00280111902000c69186e300020034681870f002a17cc11888e1199632040c88061186a) (q (ReplayFast.packedGroup 2 0xc0088bea800b000c68780018002003430a814d002d00060068597000a011c0008081000a00541774005801e000600a800d0c2a00040c880050012001c111807506d606141668d03190232ac06b827100020dac006863903661ffc6918269098100260058019001a00040c88013002e00241be401780ba) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31333 : (runProg 6 (evenMask 217) (s31333,get4 s31333 0) p31333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [12] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h52 h60 h72 h79 h80 h84 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have good : Claims4 f s31333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3266,(R Z7312 u104 104),(R u1 Z3 1)⟩,⟨(R u16 Z778 16),(R Z4266 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1712,(R Z5312 u79 79),Z1712,Z1712⟩,⟨(R u109 Z2363 109),Z6216,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3469,Z7583,(R u65 Z130 65)⟩,⟨Z1114,Z4659,Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2527 49),Z6508,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3708,Z406,Z406⟩,⟨Z1335,(R (R Z5018 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2145,(R Z5720 u96 96),Z2145,Z2145⟩,⟨Z2776,Z6705,Z2776,Z2776⟩⟩,⟨⟨Z548,Z3885,Z548,Z548⟩,⟨(R u29 Z1473 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z5964,Z2247,Z2247⟩,⟨Z2997,Z6949,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3313 u96 96) u124 124),Z7395,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4359 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1761,Z1761⟩,⟨Z2435,Z6278,Z2435,Z2435⟩⟩,⟨⟨Z182,Z3533,(R Z7697 u104 104),Z182⟩,⟨(R u88 Z1137 88),Z4714,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,(R Z5521 u96 96),Z1940,Z1940⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6556,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨Z1360,(R (R Z5062 u79 79) u96 96),Z1360,Z1360⟩,⟨Z2175,(R Z5749 u96 96),Z2175,Z2175⟩,⟨Z2818,(R Z6756 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z573,Z4103,Z573,Z573⟩,⟨(R u93 Z1497 93),(R (R (R Z5232 u60 60) u79 79) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2283,Z6016,Z2283,Z2283⟩,⟨Z3042,Z6994,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7518,(R u1 Z45 1)⟩,⟨Z936,(R Z4514 u96 96),Z936,Z936⟩,⟨Z1819,(R Z5377 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2491 49),(R Z6370 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3595,Z7749,(R Z270 u8 8)⟩,⟨(R u88 Z1181 88),Z4916,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1976 u104 104),Z5592,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u52 Z2647 52),(R Z6602 u104 104),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z498,Z3813,Z498,Z498⟩,⟨Z1396,(R (R Z5099 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2197,Z5800,Z2197,Z2197⟩,⟨(R u52 Z2851 52),Z6813,(R u52 Z2851 52),(R u52 Z2851 52)⟩⟩,⟨⟨Z599,Z4163,Z599,Z599⟩,⟨(R u93 Z1533 93),(R (R Z5262 u79 79) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z6062,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z7091,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3413,Z7536,(R u1 Z92 1)⟩,⟨Z997,(R Z4548 u96 96),Z997,Z997⟩,⟨(R u52 Z1835 52),(R Z5410 u84 84),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z314,Z3647,(R Z7810 u104 104),Z314⟩,⟨(R u93 Z1292 93),Z4961,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5651 u60 60) u124 124),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2748,Z6652,Z2748,Z2748⟩⟩,⟨⟨Z519,Z3857,Z519,Z519⟩,⟨Z1419,Z5152,Z1419,Z1419⟩,⟨Z2225,Z5865,Z2225,Z2225⟩,⟨Z2942,Z6851,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4213 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5283 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z6132,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7207 u104 104),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3273,Z7317,(R u1 Z7 1)⟩,⟨(R u16 Z784 16),(R Z4294 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1733,(R Z5322 u84 84),Z1733,Z1733⟩,⟨(R u45 Z2383 45),Z6238,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z161,Z3489,Z7596,Z161⟩,⟨(R Z1119 u24 24),Z4694,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1917 109),Z5471,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z5044 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2156,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2156,Z2156⟩,⟨Z2781,Z6715,Z2781,Z2781⟩⟩,⟨⟨(R Z561 u79 79),Z4052,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5203 u79 79) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2264,Z5980,Z2264,Z2264⟩,⟨Z3012,Z6954,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R Z7493 u104 104),(R u65 Z31 65)⟩,⟨Z883,Z4402,Z883,Z883⟩,⟨(R Z1787 u39 39),(R (R (R Z5360 u60 60) u84 84) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u16 Z2454 16),Z6350,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,Z7724,(R u1 Z195 1)⟩,⟨Z1148,(R (R Z4722 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1946,(R Z5538 u96 96),Z1946,Z1946⟩,⟨(R u49 Z2588 49),Z6568,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,⟨Z1370,(R Z5069 u79 79),Z1370,Z1370⟩,⟨Z2179,Z5757,Z2179,Z2179⟩,⟨(R u103 Z2823 103),(R Z6771 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4112 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1501 29),(R Z5243 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2291 u124 124),Z6026,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3047 u124 124),(R Z7015 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7522,(R u65 Z65 65)⟩,⟨Z959,(R Z4526 u96 96),Z959,Z959⟩,⟨Z1823,(R Z5383 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2496 49),Z6392,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3615,Z7761,Z282⟩,⟨Z1200,(R Z4922 u79 79),Z1200,Z1200⟩,⟨(R u103 Z2022 103),(R Z5604 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u52 Z2652 52) u60 60),(R Z6614 u104 104),(R (R u52 Z2652 52) u60 60),(R (R u52 Z2652 52) u60 60)⟩⟩,⟨⟨Z502,Z3825,Z502,Z502⟩,⟨Z1406,Z5117,Z1406,Z1406⟩,⟨Z2209,(R (R Z5811 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2868,Z6830,Z2868,Z2868⟩⟩,⟨⟨Z606,Z4176,Z606,Z606⟩,⟨(R Z1552 u96 96),(R (R Z5267 u79 79) u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2318 109),(R Z6072 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3181,Z7142,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3424,(R Z7543 u104 104),(R u1 Z102 1)⟩,⟨(R u52 Z1004 52),(R (R Z4579 u60 60) u124 124),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1848,(R Z5414 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3672,Z7825,(R (R Z325 u8 8) u39 39)⟩,⟨Z1309,Z4979,Z1309,Z1309⟩,⟨(R Z2056 u8 8),(R (R (R Z5660 u60 60) u96 96) u124 124),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2754,Z6681,Z2754,Z2754⟩⟩,⟨⟨Z528,Z3873,Z528,Z528⟩,⟨Z1427,(R (R Z5162 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2233,(R (R Z5869 u60 60) u124 124),Z2233,Z2233⟩,⟨(R Z2967 u60 60),(R Z6860 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z688,(R Z4227 u79 79),Z688,Z688⟩,⟨(R u16 Z1618 16),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u45 Z2335 45),Z6150,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3233,Z7213,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3280,Z7322,(R u1 Z18 1)⟩,⟨(R u16 Z793 16),(R Z4326 u96 96),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1737,(R Z5335 u84 84),Z1737,Z1737⟩,⟨(R u45 Z2395 45),Z6252,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z165,Z3501,Z7626,Z165⟩,⟨(R u88 Z1124 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1930,(R (R Z5478 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3726,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,(R (R Z5051 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2160,(R Z5741 u96 96),Z2160,Z2160⟩,⟨Z2785,(R Z6723 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z565,(R Z4059 u84 84),Z565,Z565⟩,⟨(R u93 Z1488 93),(R Z5213 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2268 u60 60),Z5992,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3020 u60 60),Z6958,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,Z7498,(R u1 Z37 1)⟩,⟨Z908,(R Z4428 u96 96),Z908,Z908⟩,⟨(R u103 Z1797 103),(R (R Z5368 u84 84) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2473,Z6359,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z232 65),Z3581,(R Z7733 u104 104),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),(R (R Z4727 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,(R (R Z5548 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2612 113),Z6576,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z486,Z3773,Z486,Z486⟩,⟨Z1388,(R Z5078 u84 84),Z1388,Z1388⟩,⟨Z2184,(R (R Z5776 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u103 Z2832 103),(R Z6798 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z581,(R Z4126 u84 84),Z581,Z581⟩,⟨(R u29 Z1505 29),(R Z5249 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2298 45),Z6038,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,Z7054,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7527,(R u65 Z69 65)⟩,⟨(R Z983 u84 84),(R Z4538 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,(R Z5388 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2500 49),Z6406,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3632,(R Z7771 u104 104),(R u72 Z287 72)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),(R Z4932 u79 79),(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5620,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2708 113),(R Z6626 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,Z3843,Z507,Z507⟩,⟨Z1410,Z5133,Z1410,Z1410⟩,⟨Z2213,Z5843,Z2213,Z2213⟩,⟨(R (R Z2887 u104 104) u116 116),Z6836,(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4190 u79 79) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5273 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3197,Z7174,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,Z7549,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4602,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u104 104),(R Z5432 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3689,Z7846,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1321,(R (R Z4999 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z5667,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2762,Z6686,Z2762,Z2762⟩⟩,⟨⟨Z534,Z3877,Z534,Z534⟩,⟨(R Z1439 u60 60),(R (R Z5180 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2238,Z5874,Z2238,Z2238⟩,⟨(R Z2972 u60 60),Z6877,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4240 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5303 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2339 45),Z6182,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3245,Z7241,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3298,Z7367,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z5342 u84 84),Z1755,Z1755⟩,⟨(R u109 Z2411 109),Z6260,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3527,(R Z7689 u104 104),(R u72 Z174 72)⟩,⟨(R u88 Z1133 88),Z4708,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1936,Z5501,Z1936,Z1936⟩,⟨(R Z2574 u116 116),Z6543,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z463,Z3735,Z463,Z463⟩,⟨Z1356,(R Z5058 u79 79),Z1356,Z1356⟩,⟨Z2166,(R Z5745 u96 96),Z2166,Z2166⟩,⟨Z2796,Z6735,Z2796,Z2796⟩⟩,⟨⟨Z569,(R Z4080 u96 96),Z569,Z569⟩,⟨(R u93 Z1492 93),(R (R (R Z5219 u60 60) u79 79) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2275,Z6002,Z2275,Z2275⟩,⟨(R Z3024 u60 60),Z6982,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,Z7513,(R u1 Z41 1)⟩,⟨(R Z931 u84 84),(R (R Z4458 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1809 103),(R (R Z5372 u84 84) u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6363,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z265,Z3589,(R Z7741 u104 104),Z265⟩,⟨(R u88 Z1177 88),(R Z4904 u79 79),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1972 u104 104),Z5579,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2616 113),Z6592,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z492,Z3797,Z492,Z492⟩,⟨Z1392,(R Z5091 u96 96),Z1392,Z1392⟩,⟨Z2188,(R (R Z5786 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u52 Z2841 52),Z6805,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z585,(R Z4147 u96 96),Z585,Z585⟩,⟨(R u29 Z1509 29),(R Z5256 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2303 45),Z6047,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7086,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3384,(R Z7531 u104 104),Z88⟩,⟨Z988,(R (R (R Z4543 u60 60) u96 96) u124 124),Z988,Z988⟩,⟨Z1831,(R Z5401 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3639,Z7789,Z291⟩,⟨Z1278,(R (R Z4941 u84 84) u96 96),Z1278,Z1278⟩,⟨Z2042,Z5645,Z2042,Z2042⟩,⟨Z2731,Z6640,Z2731,Z2731⟩⟩,⟨⟨Z511,Z3850,Z511,Z511⟩,⟨Z1414,(R Z5143 u96 96),Z1414,Z1414⟩,⟨Z2220,(R (R Z5857 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u113 Z2927 113),Z6841,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,(R Z4200 u79 79),Z618,Z618⟩,⟨(R u29 Z1566 29),(R Z5279 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2326 109),Z6100,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3206,Z7202,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,Z7559,(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R (R Z4611 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z5455 u96 96),Z1871,Z1871⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6496,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3694,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1328,Z5012,Z1328,Z1328⟩,⟨Z2133,(R (R Z5699 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2771,Z6698,Z2771,Z2771⟩⟩,⟨⟨Z541,Z3881,Z541,Z541⟩,⟨(R (R Z1463 u84 84) u124 124),Z5186,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2242,Z5954,Z2242,Z2242⟩,⟨(R Z2993 u124 124),Z6918,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4246 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5307 u60 60) u79 79) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2359 109),(R Z6202 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3260,Z7307,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3267,Z7313,(R u1 Z4 1)⟩,⟨(R u16 Z780 16),(R (R Z4270 u84 84) u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1723,(R Z5317 u84 84),Z1723,Z1723⟩,⟨(R u109 Z2364 109),Z6220,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z139,Z3471,Z7585,Z139⟩,⟨(R Z1116 u24 24),(R (R Z4662 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5462 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2528 49),Z6514,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3710,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R (R Z5026 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2150,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2150,Z2150⟩,⟨Z2777,Z6708,Z2777,Z2777⟩⟩,⟨⟨Z558,Z3886,Z558,Z558⟩,⟨(R u29 Z1474 29),(R (R (R Z5197 u79 79) u84 84) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2253,Z5974,Z2253,Z2253⟩,⟨(R Z2998 u124 124),Z6950,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3314 u96 96),Z7490,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R Z5351 u84 84),Z1762,Z1762⟩,⟨(R u16 Z2444 16),Z6286,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u72 Z185 72),Z3536,(R Z7707 u104 104),(R u72 Z185 72)⟩,⟨Z1138,Z4715,Z1138,Z1138⟩,⟨Z1941,Z5527,Z1941,Z1941⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6560,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z477,Z3758,Z477,Z477⟩,⟨Z1362,(R Z5063 u79 79),Z1362,Z1362⟩,⟨Z2176,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2176,Z2176⟩,⟨(R u103 Z2819 103),Z6757,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z574,(R (R Z4109 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1498 93),(R (R Z5236 u79 79) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2286,Z6018,Z2286,Z2286⟩,⟨Z3043,(R Z7001 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7519,(R u65 Z62 65)⟩,⟨Z941,(R Z4518 u96 96),Z941,Z941⟩,⟨Z1820,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2492 49),(R Z6372 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3596,Z7751,(R u72 Z275 72)⟩,⟨(R u88 Z1183 88),(R (R Z4918 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2015 103),(R (R Z5595 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u52 Z2649 52) u60 60),(R Z6604 u104 104),(R (R u52 Z2649 52) u60 60),(R (R u52 Z2649 52) u60 60)⟩⟩,⟨⟨Z499,Z3818,Z499,Z499⟩,⟨Z1400,Z5110,Z1400,Z1400⟩,⟨Z2198,Z5807,Z2198,Z2198⟩,⟨(R u52 Z2852 52),Z6815,(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨Z600,Z4170,Z600,Z600⟩,⟨(R u93 Z1534 93),(R (R Z5263 u79 79) u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z6064,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3169,Z7092,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R Z7539 u104 104),(R u1 Z99 1)⟩,⟨(R u52 Z998 52),(R Z4550 u96 96),(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R u52 Z1837 52),(R Z5411 u84 84),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2511 113),Z6424,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3649,(R Z7811 u104 104),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5654 u96 96),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2749,Z6674,Z2749,Z2749⟩⟩,⟨⟨Z522,Z3861,Z522,Z522⟩,⟨Z1421,(R (R Z5154 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2229,(R (R Z5866 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2946,Z6855,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4215 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5284 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2332 45),Z6136,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3228,Z7208,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3274,Z7318,(R u1 Z9 1)⟩,⟨(R u16 Z787 16),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1734,(R Z5323 u84 84),Z1734,Z1734⟩,⟨(R u45 Z2385 45),Z6240,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3495,(R Z7611 u104 104),(R Z162 u8 8)⟩,⟨Z1120,Z4696,Z1120,Z1120⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z5047,Z1347,Z1347⟩,⟨Z2157,(R Z5736 u96 96),Z2157,Z2157⟩,⟨Z2782,Z6717,Z2782,Z2782⟩⟩,⟨⟨Z562,(R Z4054 u79 79),Z562,Z562⟩,⟨(R u93 Z1485 93),(R (R Z5204 u79 79) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2265 u60 60),Z5986,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3015,Z6955,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,Z7494,(R u65 Z34 65)⟩,⟨Z894,Z4418,Z894,Z894⟩,⟨(R Z1788 u39 39),(R (R Z5363 u84 84) u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u16 Z2455 16),Z6352,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3566,Z7725,(R u1 Z206 1)⟩,⟨Z1160,(R (R Z4723 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1947,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1947,Z1947⟩,⟨(R u49 Z2589 49),(R Z6570 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z482,Z3765,Z482,Z482⟩,⟨Z1380,(R (R (R Z5070 u60 60) u79 79) u124 124),Z1380,Z1380⟩,⟨Z2180,(R (R Z5758 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u103 Z2827 103),Z6774,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z578 16),Z4114,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5244 u60 60) u79 79) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2292 u124 124),Z6028,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3048 u124 124),Z7017,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R Z7523 u104 104),(R u65 Z66 65)⟩,⟨Z960,(R Z4528 u96 96),Z960,Z960⟩,⟨(R u52 Z1824 52),(R Z5385 u84 84),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u49 Z2497 49),Z6396,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3617,Z7762,(R u72 Z284 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4926 u79 79) u96 96),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z5605 u60 60) u96 96) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R u52 Z2653 52) u60 60),(R Z6616 u104 104),(R (R u52 Z2653 52) u60 60),(R (R u52 Z2653 52) u60 60)⟩⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,⟨Z1407,Z5122,Z1407,Z1407⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨(R u88 Z2870 88),(R Z6831 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z607,(R (R Z4178 u60 60) u124 124),Z607,Z607⟩,⟨Z1553,(R Z5268 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z6074,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3182,Z7165,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3425,(R Z7544 u104 104),(R u1 Z103 1)⟩,⟨(R u52 Z1005 52),(R (R Z4580 u60 60) u124 124),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1853,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3674,Z7826,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1311,Z4981,Z1311,Z1311⟩,⟨(R u45 Z2084 45),(R Z5661 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2755,Z6682,Z2755,Z2755⟩⟩,⟨⟨Z530,Z3874,Z530,Z530⟩,⟨Z1430,Z5163,Z1430,Z1430⟩,⟨Z2235,(R (R Z5870 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z2968 u60 60),(R Z6862 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z696,(R Z4234 u79 79),Z696,Z696⟩,⟨(R u16 Z1622 16),(R (R (R Z5300 u60 60) u79 79) u124 124),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u45 Z2336 45),Z6152,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3234,Z7214,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3284,Z7327,(R u65 Z19 65)⟩,⟨(R u16 Z796 16),(R Z4328 u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1749,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1749,Z1749⟩,⟨(R u45 Z2398 45),Z6254,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3503,Z7630,(R Z166 u8 8)⟩,⟨(R u88 Z1125 88),Z4702,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1931,Z5489,Z1931,Z1931⟩,⟨(R u113 Z2556 113),(R Z6538 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3729,Z455,Z455⟩,⟨Z1353,(R (R Z5054 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2161,(R Z5742 u96 96),Z2161,Z2161⟩,⟨Z2786,Z6729,Z2786,Z2786⟩⟩,⟨⟨(R u16 Z566 16),Z4062,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1489 93),(R Z5215 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,Z5996,Z2269,Z2269⟩,⟨(R Z3021 u60 60),Z6961,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z7499,(R u1 Z38 1)⟩,⟨Z926,Z4434,Z926,Z926⟩,⟨(R u103 Z1798 103),(R (R Z5369 u84 84) u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2482 u104 104),Z6360,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z244,Z3582,Z7734,Z244⟩,⟨(R Z1170 u24 24),(R (R Z4728 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1967,Z5554,Z1967,Z1967⟩,⟨(R u113 Z2613 113),Z6582,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z3793,Z488,Z488⟩,⟨Z1389,(R Z5079 u84 84),Z1389,Z1389⟩,⟨Z2185,Z5779,Z2185,Z2185⟩,⟨(R u103 Z2833 103),Z6799,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4130,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1506 29),(R Z5252 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2299 45),Z6040,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7082,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,Z7528,(R u65 Z70 65)⟩,⟨(R Z984 u84 84),(R Z4540 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u52 Z1828 52),(R Z5389 u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2502 49),Z6408,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3633,(R Z7773 u104 104),(R u72 Z288 72)⟩,⟨Z1254,(R (R (R Z4934 u60 60) u79 79) u124 124),Z1254,Z1254⟩,⟨(R (R u103 Z2028 103) u104 104),Z5633,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6628 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,Z3845,Z508,Z508⟩,⟨Z1411,(R (R Z5135 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2214,(R (R Z5844 u60 60) u124 124),Z2214,Z2214⟩,⟨Z2893,Z6838,Z2893,Z2893⟩⟩,⟨⟨(R Z614 u80 80),(R Z4194 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5274 u60 60) u79 79) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3199,Z7177,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,Z7550,(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z4606,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5438,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2519 113),Z6446,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3690,Z7847,(R u103 Z342 103)⟩,⟨Z1322,(R Z5007 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2763,Z6688,Z2763,Z2763⟩⟩,⟨⟨Z536,Z3878,Z536,Z536⟩,⟨Z1442,Z5183,Z1442,Z1442⟩,⟨Z2239,(R Z5922 u104 104),Z2239,Z2239⟩,⟨Z2979,Z6887,Z2979,Z2979⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4242 u60 60) u79 79) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5304 u60 60) u79 79) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),Z6192,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3246,(R Z7249 u104 104),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3304,(R Z7372 u104 104),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z5345 u84 84),Z1756,Z1756⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6264 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z176,Z3528,Z7692,Z176⟩,⟨(R u88 Z1134 88),(R (R Z4710 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1937,Z5502,Z1937,Z1937⟩,⟨Z2575,Z6544,Z2575,Z2575⟩⟩,⟨⟨Z466,Z3737,Z466,Z466⟩,⟨Z1357,(R Z5059 u79 79),Z1357,Z1357⟩,⟨Z2170,(R Z5746 u96 96),Z2170,Z2170⟩,⟨(R Z2810 u39 39),Z6737,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z570 16),Z4086,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1493 93),(R Z5220 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2277,Z6004,Z2277,Z2277⟩,⟨Z3037,(R Z6984 u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R Z7514 u104 104),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),(R (R Z4459 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1810 103),(R Z5373 u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6364,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z267,Z3591,(R Z7743 u104 104),Z267⟩,⟨(R u88 Z1178 88),(R Z4905 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1973 u104 104),Z5580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2617 113),Z6596,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z495,Z3799,Z495,Z495⟩,⟨Z1393,Z5093,Z1393,Z1393⟩,⟨Z2189,(R (R Z5787 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2843,Z6807,Z2843,Z2843⟩⟩,⟨⟨Z593,(R Z4148 u96 96),Z593,Z593⟩,⟨(R u29 Z1510 29),(R (R Z5258 u79 79) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2306 45),Z6048,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7087 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7532,(R u1 Z89 1)⟩,⟨Z991,(R (R (R Z4544 u60 60) u96 96) u124 124),Z991,Z991⟩,⟨(R u52 Z1832 52),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3642,(R Z7798 u104 104),Z293⟩,⟨(R u93 Z1281 93),(R Z4942 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z5646,Z2044,Z2044⟩,⟨Z2734,Z6644,Z2734,Z2734⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨Z1415,(R Z5144 u96 96),Z1415,Z1415⟩,⟨Z2222,Z5862,Z2222,Z2222⟩,⟨(R u113 Z2928 113),Z6847,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4206 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5280 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2328 109),Z6106,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3207,Z7204,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,Z7560,(R u65 Z127 65)⟩,⟨Z1091,(R (R Z4612 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z5457 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6498,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3696,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1329,Z5014,Z1329,Z1329⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨Z2772,Z6700,Z2772,Z2772⟩⟩,⟨⟨Z542,Z3882,Z542,Z542⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z5187 u60 60) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2243,Z5956,Z2243,Z2243⟩,⟨(R Z2994 u124 124),(R Z6924 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4248 u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5308 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6204 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,Z7309,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,Z7315,(R u1 Z5 1)⟩,⟨(R u16 Z781 16),(R Z4277 u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1729,(R Z5318 u84 84),Z1729,Z1729⟩,⟨(R u109 Z2365 109),Z6224,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z141,Z3472,Z7587,Z141⟩,⟨(R Z1117 u24 24),(R (R Z4663 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5464,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2529 49),Z6516,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3716,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1342,Z5036,Z1342,Z1342⟩,⟨Z2151,(R Z5723 u96 96),Z2151,Z2151⟩,⟨Z2779,Z6712,Z2779,Z2779⟩⟩,⟨⟨(R Z559 u79 79),Z4050,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1477 29),(R (R Z5198 u79 79) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2257,Z5976,Z2257,Z2257⟩,⟨Z2999,(R Z6951 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3315 u96 96) u124 124),Z7491,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4364,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R (R Z5352 u84 84) u96 96),Z1763,Z1763⟩,⟨Z2452,Z6288,Z2452,Z2452⟩⟩,⟨⟨(R Z191 u84 84),Z3540,(R Z7709 u104 104),(R Z191 u84 84)⟩,⟨Z1140,Z4716,Z1140,Z1140⟩,⟨Z1943,Z5531,Z1943,Z1943⟩,⟨(R u49 Z2586 49),Z6564,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z478,Z3759,Z478,Z478⟩,⟨Z1368,(R Z5064 u79 79),Z1368,Z1368⟩,⟨Z2177,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2177,Z2177⟩,⟨(R u103 Z2821 103),Z6759,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z575,(R (R Z4110 u60 60) u124 124),Z575,Z575⟩,⟨(R u93 Z1499 93),(R Z5238 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2289 u124 124),Z6020,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3044,(R Z7009 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,Z7520,(R u65 Z63 65)⟩,⟨Z943,(R Z4519 u96 96),Z943,Z943⟩,⟨(R u52 Z1821 52),(R Z5380 u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2493 49),Z6374,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3613,Z7759,(R u72 Z276 72)⟩,⟨(R u88 Z1184 88),Z4919,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2016 103),(R Z5601 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u52 Z2650 52) u60 60),(R Z6610 u104 104),(R (R u52 Z2650 52) u60 60),(R (R u52 Z2650 52) u60 60)⟩⟩,⟨⟨Z500,Z3821,Z500,Z500⟩,⟨Z1401,(R (R Z5112 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2199,(R (R Z5808 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u52 Z2857 52),Z6817,(R u52 Z2857 52),(R u52 Z2857 52)⟩⟩,⟨⟨Z601,Z4172,Z601,Z601⟩,⟨(R u93 Z1535 93),(R (R Z5264 u79 79) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z6068,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,Z7093,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3420,(R Z7541 u104 104),(R u1 Z100 1)⟩,⟨(R u52 Z999 52),Z4554,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1838 52),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3651,(R Z7816 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨Z1304,Z4964,Z1304,Z1304⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5658 u96 96),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2750,Z6676,Z2750,Z2750⟩⟩,⟨⟨Z524,Z3866,Z524,Z524⟩,⟨Z1424,Z5160,Z1424,Z1424⟩,⟨Z2230,(R (R Z5867 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2952,(R Z6856 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z671,(R Z4218 u79 79),Z671,Z671⟩,⟨(R u93 Z1594 93),(R Z5293 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2333 45),(R Z6138 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3229,Z7210,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3278,Z7319,(R u1 Z11 1)⟩,⟨(R u16 Z789 16),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1735,(R Z5325 u84 84),Z1735,Z1735⟩,⟨(R u45 Z2386 45),Z6242,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3498,Z7617,(R Z163 u8 8)⟩,⟨(R Z1121 u24 24),(R (R Z4698 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1925,Z5475,Z1925,Z1925⟩,⟨(R u113 Z2553 113),Z6532,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R (R Z5048 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2158,(R Z5739 u96 96),Z2158,Z2158⟩,⟨Z2783,Z6720,Z2783,Z2783⟩⟩,⟨⟨(R Z563 u79 79),(R Z4056 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1486 93),(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2266 u60 60),Z5988,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3016,Z6956,Z3016,Z3016⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z7496,Z35⟩,⟨Z906,Z4422,Z906,Z906⟩,⟨Z1789,(R (R Z5364 u84 84) u96 96),Z1789,Z1789⟩,⟨Z2456,Z6357,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z221 65),Z3572,Z7726,(R u65 Z221 65)⟩,⟨Z1165,(R (R Z4724 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1948,(R Z5541 u96 96),Z1948,Z1948⟩,⟨(R u49 Z2590 49),(R Z6572 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z483,Z3767,Z483,Z483⟩,⟨Z1381,(R Z5071 u79 79),Z1381,Z1381⟩,⟨Z2182,(R (R Z5771 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u103 Z2829 103),Z6793,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z579,Z4115,Z579,Z579⟩,⟨(R u29 Z1503 29),(R (R Z5247 u79 79) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2293 u124 124),Z6032,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3049 u124 124),Z7029,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7524,(R u65 Z67 65)⟩,⟨Z962,(R Z4534 u96 96),Z962,Z962⟩,⟨Z1825,(R Z5386 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2498 49),Z6398,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3619,Z7763,(R u72 Z285 72)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R Z4927 u79 79),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5606 u96 96),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R u52 Z2654 52) u60 60),(R Z6620 u104 104),(R (R u52 Z2654 52) u60 60),(R (R u52 Z2654 52) u60 60)⟩⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,⟨Z1408,(R (R Z5124 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2211,(R (R Z5814 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u88 Z2875 88),Z6832,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z611,(R (R Z4179 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1554 29),(R Z5271 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),Z6076,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,Z7166,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R Z7545 u104 104),(R u1 Z104 1)⟩,⟨(R u52 Z1009 52),Z4594,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1859,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2516 113),Z6438,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3675,Z7831,(R u72 Z332 72)⟩,⟨Z1315,Z4986,Z1315,Z1315⟩,⟨Z2107,(R Z5662 u96 96),Z2107,Z2107⟩,⟨Z2756,Z6683,Z2756,Z2756⟩⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,⟨(R Z1437 u60 60),Z5173,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2236,Z5871,Z2236,Z2236⟩,⟨(R Z2969 u60 60),Z6875,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z715,(R Z4236 u79 79),Z715,Z715⟩,⟨(R u16 Z1625 16),(R Z5301 u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2337 45),Z6178,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3235,Z7216,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3292,(R Z7345 u104 104),(R u65 Z20 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4334,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1751,(R Z5340 u84 84),Z1751,Z1751⟩,⟨(R u109 Z2409 109),Z6256,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3505,Z7631,(R Z167 u8 8)⟩,⟨Z1131,Z4704,Z1131,Z1131⟩,⟨Z1934,Z5499,Z1934,Z1934⟩,⟨(R u113 Z2557 113),(R Z6540 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3732,Z459,Z459⟩,⟨Z1354,(R (R Z5055 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2162,(R Z5743 u96 96),Z2162,Z2162⟩,⟨Z2787,Z6730,Z2787,Z2787⟩⟩,⟨⟨Z567,Z4063,Z567,Z567⟩,⟨(R u93 Z1490 93),(R Z5217 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2272,(R Z5998 u104 104),Z2272,Z2272⟩,⟨(R Z3022 u60 60),Z6969,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z7500,(R u1 Z39 1)⟩,⟨Z927,Z4450,Z927,Z927⟩,⟨Z1799,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1799,Z1799⟩,⟨(R (R Z2483 u80 80) u104 104),Z6361,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z247,Z3585,Z7738,Z247⟩,⟨(R Z1172 u24 24),Z4730,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1969,Z5577,Z1969,Z1969⟩,⟨(R u113 Z2614 113),Z6584,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z3794,Z489,Z489⟩,⟨Z1390,(R Z5083 u84 84),Z1390,Z1390⟩,⟨Z2186,(R (R Z5780 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2835,Z6801,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z583 16),Z4138,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1507 29),(R Z5253 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2301 45),Z6045,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7084,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,Z7529,(R u65 Z71 65)⟩,⟨(R Z985 u84 84),(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,(R Z5398 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2503 49),Z6410,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3635,(R Z7775 u104 104),(R u72 Z289 72)⟩,⟨(R u29 Z1255 29),(R Z4935 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),Z5643,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2714 113),Z6634,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,Z3847,Z509,Z509⟩,⟨Z1412,(R Z5139 u96 96),Z1412,Z1412⟩,⟨Z2217,(R (R Z5847 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u49 Z2895 49),Z6839,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4196 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5276 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3200,(R Z7180 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,Z7551,(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4608,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5441,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2521 113),Z6448,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3691,Z7848,(R u103 Z345 103)⟩,⟨Z1323,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5675,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2768,Z6692,Z2768,Z2768⟩⟩,⟨⟨Z537,Z3879,Z537,Z537⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5184 u60 60) u124 124),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2240,Z5935,Z2240,Z2240⟩,⟨Z2990,Z6901,Z2990,Z2990⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4243 u60 60) u79 79) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5305 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),Z6194,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,Z7285,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3311 u124 124),Z7390,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4356,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1759,(R Z5346 u84 84),Z1759,Z1759⟩,⟨(R u109 Z2420 109),Z6268,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3530,Z7694,(R u72 Z178 72)⟩,⟨(R u88 Z1135 88),(R (R Z4711 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1938,(R (R Z5507 u60 60) u124 124),Z1938,Z1938⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6550,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨Z469,Z3739,Z469,Z469⟩,⟨Z1358,(R Z5060 u79 79),Z1358,Z1358⟩,⟨Z2171,(R (R (R Z5747 u60 60) u96 96) u124 124),Z2171,Z2171⟩,⟨Z2815,Z6753,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z571 16),Z4100,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1494 93),(R Z5226 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2279,Z6010,Z2279,Z2279⟩,⟨Z3038,Z6987,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,Z7515,(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R Z4470 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,(R Z5375 u84 84),Z1815,Z1815⟩,⟨(R (R Z2487 u80 80) u104 104),Z6366,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z268 u8 8),Z3593,(R Z7745 u104 104),(R Z268 u8 8)⟩,⟨(R u88 Z1179 88),(R Z4910 u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1974 u104 104),(R Z5587 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u52 Z2640 52),Z6598,(R u52 Z2640 52),(R u52 Z2640 52)⟩⟩,⟨⟨Z496,Z3800,Z496,Z496⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2193,Z5797,Z2193,Z2193⟩,⟨(R u52 Z2845 52),(R Z6810 u104 104),(R u52 Z2845 52),(R u52 Z2845 52)⟩⟩,⟨⟨Z594,Z4154,Z594,Z594⟩,⟨(R u93 Z1531 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z6050,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7088,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3386,Z7534,(R u1 Z90 1)⟩,⟨Z992,(R Z4546 u96 96),Z992,Z992⟩,⟨Z1833,(R Z5408 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2508 113),(R Z6418 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3644,(R Z7800 u104 104),Z298⟩,⟨(R u93 Z1286 93),(R Z4947 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R (R Z5647 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2742,Z6648,Z2742,Z2742⟩⟩,⟨⟨Z516,Z3855,Z516,Z516⟩,⟨Z1416,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1416,Z1416⟩,⟨Z2223,(R (R Z5863 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u113 Z2933 113),(R Z6848 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4210 u79 79) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5281 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨Z3208,Z7205,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,Z7565,(R u65 Z128 65)⟩,⟨Z1095,Z4614,Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R Z5459 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6500,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3697,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1330,Z5015,Z1330,Z1330⟩,⟨Z2138,Z5701,Z2138,Z2138⟩,⟨Z2774,Z6702,Z2774,Z2774⟩⟩,⟨⟨Z546,Z3883,Z546,Z546⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z5188,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2244,Z5960,Z2244,Z2244⟩,⟨(R Z2995 u124 124),Z6946,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4253 u84 84),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2361 109),Z6208,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,Z7310,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3272,Z7316,(R u1 Z6 1)⟩,⟨(R u16 Z783 16),(R Z4280 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1730,(R Z5320 u84 84),Z1730,Z1730⟩,⟨Z2382,Z6232,Z2382,Z2382⟩⟩,⟨⟨Z150,Z3488,Z7594,Z150⟩,⟨(R Z1118 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5470 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3718,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1344,(R (R Z5039 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2152,(R Z5734 u96 96),Z2152,Z2152⟩,⟨Z2780,Z6714,Z2780,Z2780⟩⟩,⟨⟨(R Z560 u79 79),Z4051,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1483 29),(R (R Z5199 u79 79) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2263 u60 60),Z5978,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3011,Z6952,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3316 u96 96) u124 124),Z7492,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4378 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z5353 u84 84),Z1765,Z1765⟩,⟨(R u16 Z2453 16),Z6292,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z194,Z3559,(R Z7710 u104 104),Z194⟩,⟨Z1146,Z4720,Z1146,Z1146⟩,⟨Z1945,(R Z5537 u96 96),Z1945,Z1945⟩,⟨(R u49 Z2587 49),Z6566,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z480,Z3762,Z480,Z480⟩,⟨Z1369,(R Z5068 u79 79),Z1369,Z1369⟩,⟨Z2178,(R Z5752 u96 96),Z2178,Z2178⟩,⟨Z2822,Z6768,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4111 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1500,(R Z5242 u79 79),Z1500,Z1500⟩,⟨Z2290,Z6024,Z2290,Z2290⟩,⟨(R Z3046 u124 124),(R Z7013 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7521,(R u65 Z64 65)⟩,⟨Z957,(R Z4520 u96 96),Z957,Z957⟩,⟨Z1822,(R Z5381 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2494 49),Z6382,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3614,Z7760,(R u72 Z277 72)⟩,⟨Z1193,(R (R Z4921 u79 79) u84 84),Z1193,Z1193⟩,⟨(R u103 Z2021 103),(R Z5603 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u52 Z2651 52),(R Z6612 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1403,(R Z5116 u96 96),Z1403,Z1403⟩,⟨Z2205,Z5809,Z2205,Z2205⟩,⟨(R Z2864 u24 24),Z6829,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z605,Z4175,Z605,Z605⟩,⟨(R u93 Z1536 93),(R (R (R (R Z5265 u60 60) u79 79) u96 96) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),(R Z6070 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3180,Z7134,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3422,(R Z7542 u104 104),(R u1 Z101 1)⟩,⟨Z1003,(R (R Z4578 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1846,(R Z5413 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3671,Z7824,(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,(R (R Z4976 u60 60) u124 124),Z1307,Z1307⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5659 u96 96),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2752,Z6680,Z2752,Z2752⟩⟩,⟨⟨Z525,Z3868,Z525,Z525⟩,⟨Z1425,Z5161,Z1425,Z1425⟩,⟨Z2232,Z5868,Z2232,Z2232⟩,⟨Z2965,(R Z6858 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z682 16),(R Z4220 u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5294 u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u45 Z2334 45),(R Z6140 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3232,Z7211,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3279,Z7321,(R u1 Z12 1)⟩,⟨(R u16 Z790 16),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1736,(R (R Z5329 u84 84) u96 96),Z1736,Z1736⟩,⟨(R u45 Z2394 45),Z6244,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3500,Z7625,(R Z164 u8 8)⟩,⟨(R u88 Z1122 88),(R (R Z4699 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1928,Z5476,Z1928,Z1928⟩,⟨(R u113 Z2554 113),Z6534,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3725,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨Z2159,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2159,Z2159⟩,⟨Z2784,Z6722,Z2784,Z2784⟩⟩,⟨⟨(R Z564 u79 79),(R Z4058 u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1487 93),(R (R Z5211 u79 79) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2267 u60 60),Z5990,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3018,Z6957,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,Z7497,(R u1 Z36 1)⟩,⟨Z907,(R Z4426 u96 96),Z907,Z907⟩,⟨(R u103 Z1796 103),(R (R Z5366 u84 84) u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2467,Z6358,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z7730,(R u65 Z226 65)⟩,⟨Z1167,(R (R Z4726 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1950,Z5546,Z1950,Z1950⟩,⟨(R u49 Z2591 49),Z6574,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z485,Z3769,Z485,Z485⟩,⟨Z1383,(R (R Z5077 u84 84) u96 96),Z1383,Z1383⟩,⟨Z2183,Z5774,Z2183,Z2183⟩,⟨(R u103 Z2830 103),Z6795,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z580,(R Z4124 u79 79),Z580,Z580⟩,⟨(R u29 Z1504 29),(R Z5248 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2294 u124 124),Z6036,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3050 u124 124),Z7039,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7526,(R u65 Z68 65)⟩,⟨Z979,(R Z4536 u96 96),Z979,Z979⟩,⟨(R u52 Z1826 52),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u49 Z2499 49),Z6400,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3620,(R Z7769 u104 104),(R u72 Z286 72)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z4928 u79 79),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5614 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u49 Z2682 49),(R Z6624 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,Z3842,Z506,Z506⟩,⟨Z1409,(R Z5127 u96 96),Z1409,Z1409⟩,⟨Z2212,(R (R Z5815 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u88 Z2881 88),Z6834,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4180 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5272 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),Z6082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,Z7170,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3428,Z7548,(R u65 Z115 65)⟩,⟨Z1042,Z4596,Z1042,Z1042⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5417 u84 84),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2517 113),Z6440,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3677,Z7844,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1316,(R (R Z4988 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z5666,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2757,Z6684,Z2757,Z2757⟩⟩,⟨⟨Z533,Z3876,Z533,Z533⟩,⟨(R Z1438 u60 60),(R (R Z5175 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2237,(R (R Z5872 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z2970 u60 60),Z6876,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4239 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1628 u24 24),(R Z5302 u79 79),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2338 45),Z6180,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3242,(R Z7240 u104 104),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3293,Z7350,(R u65 Z21 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4336,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1753,(R (R Z5341 u84 84) u96 96),Z1753,Z1753⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6258,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3506,Z7688,(R u72 Z172 72)⟩,⟨(R u88 Z1132 88),Z4706,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1935,(R (R Z5500 u60 60) u124 124),Z1935,Z1935⟩,⟨(R u113 Z2558 113),Z6542,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z460,Z3733,Z460,Z460⟩,⟨Z1355,(R (R Z5057 u79 79) u84 84),Z1355,Z1355⟩,⟨Z2164,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2164,Z2164⟩,⟨Z2789,Z6734,Z2789,Z2789⟩⟩,⟨⟨Z568,(R Z4078 u96 96),Z568,Z568⟩,⟨(R u93 Z1491 93),(R Z5218 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2273,(R Z6000 u104 104),Z2273,Z2273⟩,⟨(R Z3023 u60 60),Z6970,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,Z7512,(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z4455,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,(R (R Z5371 u84 84) u96 96),Z1800,Z1800⟩,⟨(R Z2484 u80 80),Z6362,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z256,Z3586,Z7740,Z256⟩,⟨(R u88 Z1175 88),Z4732,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1971 u104 104),(R (R Z5578 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z3795,Z491,Z491⟩,⟨Z1391,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1391,Z1391⟩,⟨Z2187,(R (R Z5783 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2840,Z6803,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z584 16),(R Z4146 u96 96),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1508 29),(R (R (R Z5255 u60 60) u79 79) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2302 45),Z6046,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7085,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z7530,Z87⟩,⟨(R Z986 u84 84),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u52 Z1830 52),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3637,Z7779,Z290⟩,⟨(R u29 Z1261 29),(R Z4940 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,(R (R Z5644 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u113 Z2720 113),Z6636,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z510,Z3848,Z510,Z510⟩,⟨Z1413,(R Z5141 u96 96),Z1413,Z1413⟩,⟨Z2219,(R (R Z5851 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2921 113),(R Z6840 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4198 u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5278 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),Z6098,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,Z7183,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,Z7558,(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R (R Z4610 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5443 u96 96),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2522,Z6494,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z380 72),Z3692,Z7849,(R u72 Z380 72)⟩,⟨Z1327,(R Z5010 u96 96),Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2770,Z6696,Z2770,Z2770⟩⟩,⟨⟨Z538,Z3880,Z538,Z538⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5185,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2241,Z5950,Z2241,Z2241⟩,⟨Z2991,Z6903,Z2991,Z2991⟩⟩,⟨⟨Z722,(R (R (R Z4244 u60 60) u79 79) u124 124),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5306 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),Z6196,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3259,Z7286,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3312 u96 96) u124 124),Z7391,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4358 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1760,(R Z5347 u84 84),Z1760,Z1760⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6274,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3531,Z7695,(R u72 Z180 72)⟩,⟨(R u88 Z1136 88),(R (R Z4712 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1939,Z5516,Z1939,Z1939⟩,⟨(R u52 (R u49 Z2577 49) 52),Z6552,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩⟩,⟨⟨Z472,Z3741,Z472,Z472⟩,⟨Z1359,(R Z5061 u79 79),Z1359,Z1359⟩,⟨Z2173,(R Z5748 u96 96),Z2173,Z2173⟩,⟨(R u103 Z2816 103),Z6754,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z572 16),Z4102,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1495 93),(R Z5230 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2281,Z6012,Z2281,Z2281⟩,⟨Z3041,Z6990,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7517,(R u1 Z44 1)⟩,⟨Z934,(R (R Z4503 u60 60) u124 124),Z934,Z934⟩,⟨Z1818,(R Z5376 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z6368,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3594,(R Z7747 u104 104),(R Z269 u8 8)⟩,⟨(R u88 Z1180 88),Z4911,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1975,Z5591,Z1975,Z1975⟩,⟨(R u52 Z2644 52),Z6600,(R u52 Z2644 52),(R u52 Z2644 52)⟩⟩,⟨⟨Z497,Z3811,Z497,Z497⟩,⟨Z1395,Z5098,Z1395,Z1395⟩,⟨Z2196,Z5798,Z2196,Z2196⟩,⟨(R u52 Z2846 52),Z6811,(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩,⟨⟨Z595,Z4156,Z595,Z595⟩,⟨(R u93 Z1532 93),(R (R Z5261 u79 79) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z6052,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7090,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3390,Z7535,(R u1 Z91 1)⟩,⟨(R u52 Z993 52),(R Z4547 u96 96),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 Z1834 52),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2509 113),(R Z6420 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3645,(R Z7809 u104 104),Z300⟩,⟨(R u93 Z1287 93),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u39 39),(R (R Z5650 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2743,Z6650,Z2743,Z2743⟩⟩,⟨⟨Z518,Z3856,Z518,Z518⟩,⟨Z1418,Z5148,Z1418,Z1418⟩,⟨Z2224,Z5864,Z2224,Z2224⟩,⟨(R u113 Z2934 113),Z6849,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4212 u79 79) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R (R (R Z5282 u60 60) u79 79) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2330 45),Z6130,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,Z7206,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R Z7580 u104 104),(R u65 Z129 65)⟩,⟨Z1101,Z4616,Z1101,Z1101⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5460 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u52 (R u49 Z2526 49) 52),(R Z6504 u104 104),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3707,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1333,Z5016,Z1333,Z1333⟩,⟨Z2144,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2144,Z2144⟩,⟨Z2775,Z6704,Z2775,Z2775⟩⟩,⟨⟨Z547,Z3884,Z547,Z547⟩,⟨(R u29 Z1470 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2246,Z5962,Z2246,Z2246⟩,⟨(R Z2996 u124 124),Z6948,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z750,(R Z4262 u84 84),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5311 u60 60) u79 79) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2362 109),Z6214,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3264,Z7311,Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31333 ok31333)
