import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293463) (lf 1130537662727225452) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1116988373153112110) (lf 140753998102616) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 16912711804) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 139654620758136) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740061023700435124228) (lf 3359063) (lf 7674584201973245181964) (lf 9740061023700435124228)) (node (lf 3154485291) (lf 15033172035) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 94569274638376) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 738675560569667598) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387275) (lf 3441023) (lf 82469278236694) (lf 96216999387275)) (node (lf 64325255864371) (lf 7084333429808762830864) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 9150449846254446313516) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150688575524852891828) (lf 137999715713060) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1237015) (lf 810734798842003486) (lf 1153049059096592422) (lf 1237015)) (node (lf 2056383) (lf 1134993977985957918) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 105565330604086) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 138001863344196) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3309863) (lf 1153002877594271752) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 954870335600754742) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 6641602572536254922782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1130511267736879112) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342585993) (lf 3440993) (lf 1107962482066653196) (lf 11342585993)) (node (lf 130303739076749) (lf 711654512695427088) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9150404808059149271080) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 140747891392526) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1140973577) (lf 819744752043212816) (lf 90164651556900) (lf 1140973577)) (node (lf 9002857884217955877012) (lf 7379517363785671557136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986536471) (lf 139649520484396) (lf 7986536471) (lf 7986536471)) (node (lf 140204444672183) (lf 140754334023716) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10067542152) (lf 1135014319085289502) (lf 1108015258624950328) (lf 10067542152)) (node (lf 12953559213) (lf 864785696924631084) (lf 12953559213) (lf 12953559213)) (node (lf 53332555800657) (lf 138550679928886) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099197104318) (lf 127553751547974) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 140746615619592) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1135012667535679552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 6715425577628246376478) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004648) (lf 1130538755527983112) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887797105876965343236) (lf 3342697) (lf 1044913185855569934) (lf 9887797105876965343236)) (node (lf 1071961176664260774) (lf 6420178585559972954128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783577230) (lf 116559507521576) (lf 130856783577230) (lf 130856783577230)) (node (lf 16577880243) (lf 1071941933398343700) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940553) (lf 1134986279256612880) (lf 1107975676206039076) (lf 14026940553)) (node (lf 1107989974220161190) (lf 109960827043856) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 7822320302841473335342) (lf 761931) (lf 761931)) (node (lf 66528440164409) (lf 1130537658029604902) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10551960982613777399822) (lf 13087604776) (lf 9076861041537218084932) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 864790094971142196) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 136352327729216) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1062963871671484496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 140746615881736) (lf 2617319431)) (node (lf 57727112224777) (lf 13691543628) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249731208) (lf 112160789856286) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129196200) (lf 85221546967052) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112711552966797) (lf 3309943) (lf 9076861015148939018260) (lf 112711552966797)) (node (lf 1369129474180087848) (lf 92368640737296) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1008921229187940496) (lf 7527082324569524437036) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576213) (lf 1130531059885998102) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925139) (lf 112163273539660) (lf 9076861023945032040484) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 136349106503696) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2056395) (lf 100067638165556) (lf 2056395) (lf 2056395)) (node (lf 140754200461544) (lf 138004547862584) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1843345) (lf 1008900880973979692) (lf 1044949469739286608) (lf 1843345)) (node (lf 1441187619047702584) (lf 1144019868938387520) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 9150539935839179931724) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 138005219033176) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 140754334613612) (lf 548871)) (node (lf 125905692598437) (lf 1144009973803499566) (lf 9076897092324469669996) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 1144052854287220860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 698134917183275016) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205152083120300038) (lf 3539287) (lf 7674593209172499939340) (lf 9740205152083120300038)) (node (lf 15772000427) (lf 16643981347) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 6715398561528040243240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 882790748645785614) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 1597475) (lf 1044917583902081046) (lf 96217938911371)) (node (lf 64325255864341) (lf 9150368766067990708240) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 7822320301741961707564) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523817079) (lf 137999715860516) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691241495) (lf 918823944785068062) (lf 107756837699640) (lf 3691241495)) (node (lf 1400987) (lf 810740302372831272) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 109963377180726) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 1130533261996294212) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3309867) (lf 7674584199774221926408) (lf 1597587)) (node (lf 100617059377319) (lf 12214362166) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 7527046288075924013086) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130517864806744072) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 1153055654421626892) (lf 7379454313395251101828)) (node (lf 1062952877763674252) (lf 810733704497758224) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 9298023796645367906344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 1130494775867523092) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 900799095143686160) (lf 1062939679261130788) (lf 44531361882121)) (node (lf 65424767508519) (lf 9150404794865009737744) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 9297969756748374245422) (lf 6510288981) (lf 6510288981)) (node (lf 1144050661371822310) (lf 1130511269750145062) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1269907) (lf 783718705078321192) (lf 936856480001867844) (lf 1269907)) (node (lf 12685058205) (lf 11544002604) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 9371846814931498893376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 130852286480454) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 8560172030501967134728) (lf 11074084997)) (node (lf 22542605918217) (lf 954873085252239432) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7379517371482252951582) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 140754333794312) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112709673787531) (lf 3309933) (lf 9076861011850404134926) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 7379409277394614468624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 136350717116456) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415253) (lf 738675561106538518) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 107212988186654) (lf 8707800041680603316260) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 112159850332176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 9298077843139431333934) (lf 1827037) (lf 1827037)) (node (lf 66527500640313) (lf 140754334040102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966579343) (lf 878297596391964716) (lf 140751447654470) (lf 14966579343)) (node (lf 12953575607) (lf 918834390011314230) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 9372062987713613070400) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 1098992668690514000) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1153055654153191432) (lf 4764852231)) (node (lf 57728185999369) (lf 1135019264605519939) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 123155906297886) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 137998105247756) (lf 7449960523) (lf 7449960523))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 738672806019235862) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 6420241635954756255760) (lf 3691421747) (lf 3691421747)) (node (lf 1089987672217763986) (lf 9150395803058917769260) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139104933028053) (lf 1130534358420930582) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283283) (lf 1335452) (lf 1062940778772758566) (lf 117110136283283)) (node (lf 1007677) (lf 9372062961325334003728) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 9150485879449511854132) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 138005084799032) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 1135001675037114412) (lf 140751447720016) (lf 319523)) (node (lf 1597507) (lf 1135017067730141256) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 139651667968076) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 1130533264412213352) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 140753461534830) (lf 1106053)) (node (lf 125906229502117) (lf 900818892459933748) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 6715371534432717832222) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 698140414741495816) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520455) (lf 3359067) (lf 1062926485121597452) (lf 11342520455)) (node (lf 1417261) (lf 16913031292) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7379508369780556333096) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 85221681332238) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 878288798419763216) (lf 747687701855387684) (lf 10671480967)) (node (lf 134702322573477) (lf 7084360451406527102992) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 116559775957036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260727) (lf 1130533259848810532) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671546503) (lf 1008893184392585246) (lf 17180442680) (lf 10671546503)) (node (lf 1548349) (lf 918826693429919784) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 112162400469046) (lf 778271) (lf 778271)) (node (lf 14093884496544365527102) (lf 1107993270875504708) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 8560036922513145774088) (lf 1409359877)) (node (lf 127005875314855) (lf 1144021519950659638) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 9371720695450234617886) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130531058946473992) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3260771) (lf 738668408912248846) (lf 9597722763)) (node (lf 3154468879) (lf 954848892573876240) (lf 3154468879) (lf 3154468879)) (node (lf 14966988943) (lf 9150485872852442087464) (lf 14966988943) (lf 14966988943)) (node (lf 17114718383) (lf 85222083837972) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 1008885487811190800) (lf 7674728330355460833316) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 7527136352371890192400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967257) (lf 9297978763947629002798) (lf 8120967257) (lf 8120967257)) (node (lf 1144050661371723958) (lf 1130517866820010022) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12684861581) (lf 900812295390167080) (lf 936856480538820676) (lf 12684861581)) (node (lf 16980091037) (lf 819750800162471982) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 9371864829330008408128) (lf 17248821471) (lf 17248821471)) (node (lf 141304224555201) (lf 135250333057094) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 74772696842248) (lf 13221601413)) (node (lf 31338833174537) (lf 13423370312) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 7822284265248361283614) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 738675560435449868) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95117487743109) (lf 3285391) (lf 738671708655091732) (lf 95117487743109)) (node (lf 4362461225) (lf 9150296708473952649232) (lf 4362461225) (lf 4362461225)) (node (lf 1513262256791027728) (lf 9372062974519473537064) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 66528305913909) (lf 85222217941014) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 107213927710764) (lf 1153035864822644772) (lf 14161436819)) (node (lf 35737953558569) (lf 116557896908816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 123156980039726) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 16844898360) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1302673) (lf 900814494413422636) (lf 134148203937862) (lf 1302673)) (node (lf 12819292335) (lf 1135007172125491254) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 9150503904843137646664) (lf 1892581) (lf 1892581)) (node (lf 3391749) (lf 127553751547992) (lf 3391749) (lf 3391749)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 8707529812508821061644) (lf 9597689991)) (node (lf 128104447385737) (lf 1008922871206674499) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 139648580960286) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 1130533258238197772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204107) (lf 3416479) (lf 738672808166719510) (lf 17043571204107)) (node (lf 12148170899) (lf 7379472327789397770256) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 7822239236948668891180) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641074869) (lf 140754333909014) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147925125) (lf 138551552606332) (lf 91265371258918) (lf 12147925125)) (node (lf 1564861) (lf 783713207050420254) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 9371864822732938641460) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 17181925432) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1144021519279570988) (lf 1071984262045827160) (lf 1368227)) (node (lf 680003) (lf 1135019266753396812) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 138552693194836) (lf 7315726437) (lf 7315726437)) (node (lf 3211535) (lf 1130537662458789992) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 140754334695542) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1135006070465912884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 92369580261406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1130494775062216712) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 3539291) (lf 76971720097804) (lf 110510650499205)) (node (lf 7315234829) (lf 1135043453861691459) (lf 7315234829) (lf 7315234829)) (node (lf 130306960662733) (lf 7379517376979811090472) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413527748780) (lf 1062934733740933134) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1187857) (lf 878296495001272336) (lf 8560036937906308562980) (lf 1187857)) (node (lf 846776247694688404) (lf 9150395787665754980368) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973270551) (lf 123156845821996) (lf 5973270551) (lf 5973270551)) (node (lf 113039213253971786519593014) (lf 1130537657895387172) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1237141) (lf 13087522846) (lf 129749620555832) (lf 1237141)) (node (lf 4094074925) (lf 1134999475544096808) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 123157516910646) (lf 2089183) (lf 2089183)) (node (lf 141304358887647) (lf 114359611818054) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 74771488768008) (lf 2483134469)) (node (lf 127005338427527) (lf 12885426211) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 7822203200455068467230) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 1130534357481406472) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3211625) (lf 78071231610894) (lf 1155085)) (node (lf 96218744414351) (lf 1134992877669023760) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783577290) (lf 112161460944936) (lf 130856783577290) (lf 130856783577290)) (node (lf 16577896691) (lf 1044920335634071572) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026940559) (lf 9664225296) (lf 90165859631140) (lf 14026940559)) (node (lf 135801968418967) (lf 9298023783451228373008) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769417) (lf 105564793733166) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440393817) (lf 1130531060959739942) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117414155484147122316) (lf 954870334661230632) (lf 1071964470836396100) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 1116988375569465390) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 9371900858127027437632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9482770506747171569856) (lf 114359611883600) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 1153035862943596552) (lf 7231862348606289805445)) (node (lf 2751766537) (lf 1144024269602144328) (lf 2751766537) (lf 2751766537)) (node (lf 128106595131529) (lf 9371810767442782191646) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 85221546852364) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552868493) (lf 3195253) (lf 81369766608916) (lf 112711552868493)) (node (lf 3020234769) (lf 6420223621556246741008) (lf 3020234769) (lf 3020234769)) (node (lf 15101206729) (lf 95669054717996) (lf 15101206729) (lf 15101206729)) (node (lf 112434528969722038816768052) (lf 137998776188950) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801122309) (lf 107214464581684) (lf 1098968476817227812) (lf 46732801122309)) (node (lf 66524816023605) (lf 123154966773776) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 9298276001523035996206) (lf 1826971) (lf 1826971)) (node (lf 1153058410315284712) (lf 16845045816) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286289) (lf 918841537910636588) (lf 1108015258624950342) (lf 1286289)) (node (lf 17114325167) (lf 954868684588482624) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 138551887888456) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 130852286480472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 8707538819708075819020) (lf 11208351879)) (node (lf 1044928033423917192) (lf 14228676692) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663115) (lf 7084324435803647606824) (lf 1663115) (lf 1663115)) (node (lf 68726792429613) (lf 1107970729880502284) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961376916589078724614) (lf 3539325) (lf 1153011674626949142) (lf 9961376916589078724614)) (node (lf 16308920467) (lf 9150359758868735950864) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 9371765739143089799212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 137999715598372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525670533) (lf 774708756708950046) (lf 1044926379995103270) (lf 117108525670533)) (node (lf 2056381) (lf 900806797362266142) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 136351522422836) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050138345532) (lf 1130517868833275972) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 954870335063883822) (lf 140753326932056) (lf 29140078370853)) (node (lf 1613893) (lf 1135023664799907924) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 138553498501216) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 140754334580840) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 1108015261108060268) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1116999921649516590) (lf 9076861061328427384936) (lf 88255274414891845003001860)) (node (lf 55530505150469) (lf 17046929534) (lf 55530505150469) (lf 55530505150469)) (node (lf 6778560549) (lf 139654889193596) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205138888510980100) (lf 3408215) (lf 738667310608580620) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 15033983072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 9150359772062875484200) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 747682759824424974) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956875) (lf 3506559) (lf 140747555258390) (lf 9731956875)) (node (lf 64324987412501) (lf 7527055287578597376016) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 9298023798844391161900) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 936838892849070116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650327059) (lf 878300893987373086) (lf 9076861025044543668262) (lf 30238650327059)) (node (lf 1466539) (lf 1144001177240715294) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 9150449851752004452406) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 1044942876092203076) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3326247) (lf 675614716802023432) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1008913531129298998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912811079) (lf 6715389548831227346974) (lf 6912811079) (lf 6912811079)) (node (lf 7986864231) (lf 85221278531592) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490069641) (lf 3473761) (lf 140746884317196) (lf 13490069641)) (node (lf 846771849111306380) (lf 756690508969213968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132676) (lf 7822284270745919422504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182190) (lf 1130485979774369812) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 44531361898505) (lf 878301992559493136) (lf 936838887815708708) (lf 44531361898505)) (node (lf 1098981675319459988) (lf 7527091316375616405520) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104422856315781190) (lf 9298276000423524368428) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 136905775440055) (lf 91269867438118) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 253979) (lf 1144021518340046878) (lf 140753326932024) (lf 253979)) (node (lf 12953559197) (lf 900814493943660588) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 139650191573046) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 138004279394374) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 78582687194285503361908741) (lf 3309881) (lf 882780298453483528) (lf 78582687194285503361908741)) (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 7084360459103108497438) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 140746615382024) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 1071934784022446094) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 6641539514444890226704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528078) (lf 9298113868637915480104) (lf 130856783528078) (lf 130856783528078)) (node (lf 16309182643) (lf 1130537656821645332) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 1144003925214478352) (lf 140748494782500) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 9150485859658302554128) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778315) (lf 109962840309806) (lf 778315) (lf 778315)) (node (lf 66528306077785) (lf 1107976778201088038) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86441664369572064459407374) (lf 1116999921246863400) (lf 1153051260133146692) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 12080873524) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 138551351017536) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 1130533262801600592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1153049057083326472) (lf 4764803079)) (node (lf 3825541129) (lf 13690830915) (lf 3825541129) (lf 3825541129)) (node (lf 127556839309448) (lf 9298077834343338311710) (lf 127556839309448) (lf 127556839309448)) (node (lf 1117020815994978472) (lf 137998105100300) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 1153051256911921172) (lf 6346382602072256233604)) (node (lf 1369119578441187344) (lf 9150341744470226436112) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 696403) (lf 7822230229749414133804) (lf 696403) (lf 696403)) (node (lf 139104664576181) (lf 1062934734277804054) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408787) (lf 116561320050772) (lf 9076897052742051069988) (lf 14295408787)) (node (lf 11511308769138242404392) (lf 138548129792016) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1663131) (lf 9371765743541136310324) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 130852286480440) (lf 2056315) (lf 2056315))) (node (node (lf 1843393) (lf 11544059948) (lf 1062963868517204048) (lf 1843393)) (node (lf 17248559295) (lf 918844285615964232) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 9371900864724097204300) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 17181139032) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 1099009161364930670) (lf 155659)) (node (lf 99517145063557) (lf 1144021519413788718) (lf 1153056760375722092) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 6346436652957855711262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1130480481410842632) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205152083120300036) (lf 3211609) (lf 8707610877302113878028) (lf 9740205152083120300036)) (node (lf 11745452171) (lf 16643981379) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 7379481348182792060968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 85221681184782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480971) (lf 89620667826192) (lf 140747555405846) (lf 10671480971)) (node (lf 64325524299797) (lf 9297942718657935556624) (lf 64325524299797) (lf 64325524299797)) (node (lf 990909030104334484) (lf 109962706092076) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69827109511223) (lf 1044925283906158628) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256632915856606773254) (lf 918841536971112478) (lf 107758045659192) (lf 10256632915856606773254)) (node (lf 2056363) (lf 819747501627588648) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 9150485880549023481910) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 1071964473856475204) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 8707601867903835865096) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 13087719478) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 94568603549726) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 85221278679048) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3162467) (lf 6051207674188580175886) (lf 1138699)) (node (lf 8707709974640019669132) (lf 819740903752515600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 7527172394363048755240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 137998641856532) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 900827137522073616) (lf 1098968476816965668) (lf 5435957261)) (node (lf 65424767508503) (lf 9297978747454954586128) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385289) (lf 7084369475098456277038) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 91269867552806) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269899) (lf 878297596123529256) (lf 107758045675588) (lf 1269899)) (node (lf 16980091061) (lf 1116987276057837612) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 7822338327135587500096) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358969569) (lf 138004682096710) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 9076680864566774104072) (lf 13221568645)) (node (lf 3825541159) (lf 1008916280780783688) (lf 3825541159) (lf 3825541159)) (node (lf 57730333810761) (lf 100066161770526) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915977) (lf 698136016963354636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049483) (lf 3162479) (lf 6051207677487115059220) (lf 95118293049483)) (node (lf 3154485289) (lf 7526983229984559317008) (lf 3154485289) (lf 3154485289)) (node (lf 53331750363153) (lf 138549740404776) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329415221) (lf 1130493676490096662) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161191059) (lf 92369916756008) (lf 8781587017975575740452) (lf 14161191059)) (node (lf 35737953558581) (lf 9150503874056812068880) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 116559910174766) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 107762541953080) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140077751713934) (lf 810742501865848876) (lf 127550328864838) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 954863187030343734) (lf 12953575599) (lf 12953575599)) (node (lf 876611) (lf 9372081002112122585152) (lf 876611) (lf 876611)) (node (lf 3293443) (lf 1130537660848177232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 6051171644292049518604) (lf 2617434119)) (node (lf 92919941079177) (lf 1135019269370642508) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 9298167906335885885470) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 1044920335097200652) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7231862349700968775702) (lf 7527046286980775231620)) (node (lf 3691405331) (lf 6641602564839673528336) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 9297969755648862617644) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 1130537656955863062) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312389) (lf 1278019) (lf 140748628885542) (lf 10537312389)) (node (lf 516123) (lf 9372080975723843518480) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 9371846808334429126708) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 135250333057080) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1135001672419401772) (lf 9076861048134287851600) (lf 352291)) (node (lf 565315) (lf 954875281658249292) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 9372062994310682837068) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 1071984265065775208) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1108019659154571380) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1008905279020490804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111478853765) (lf 7084306415907579953182) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 738675560167014408) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004103) (lf 3391835) (lf 140746884055052) (lf 13490004103)) (node (lf 7315234859) (lf 17046986878) (lf 7315234859) (lf 7315234859)) (node (lf 121510062301381) (lf 7822230227550390878248) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 137998239465486) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 756694357259911184) (lf 747687702794911780) (lf 11745222791)) (node (lf 134702322573461) (lf 7527082309176361648144) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 9150539918246993887276) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800679) (lf 1071946881670430756) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 1008913529518686238) (lf 114355115524152) (lf 12282224791)) (node (lf 4362575925) (lf 954855490448949288) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 9371864823832450269238) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 1130538759554515012) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 8707610875103090622472) (lf 2483101701)) (node (lf 127004935774343) (lf 918839882200670272) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933703852103) (lf 6715398556030482104350) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 1062934733338279944) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3309923) (lf 7674584203072756809742) (lf 11476770955)) (node (lf 3154436111) (lf 1008892088102420496) (lf 3154436111) (lf 3154436111)) (node (lf 16040730767) (lf 9298059825442386935848) (lf 16040730767) (lf 16040730767)) (node (lf 1144045712696983726) (lf 137998641971220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697059469) (lf 1008913528579162128) (lf 882795692824231972) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 7822284257551779889168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 9371765740242601426990) (lf 8120901705) (lf 8120901705)) (node (lf 1144050111280365750) (lf 91269867700262) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14832345229) (lf 900827139132686376) (lf 1153035866970128452) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 864786796436258862) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305041) (lf 116561118134336) (lf 15101305041) (lf 15101305041)) (node (lf 141303956119745) (lf 138005219033158) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 1044909887320539144) (lf 11074183301)) (node (lf 57728185999399) (lf 1117002666804314179) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 105563719991326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 1130493675819008012) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112709673787525) (lf 3309935) (lf 747678907909849108) (lf 112709673787525)) (node (lf 3154452497) (lf 9297870661063897497616) (lf 3154452497) (lf 3154452497)) (node (lf 14027432137) (lf 6641611587432091074604) (lf 14027432137) (lf 14027432137)) (node (lf 68727329300533) (lf 137998776074262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7748434236364146507923) (lf 95667980976163) (lf 1044925280483475492) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 9150539902853831098384) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827027) (lf 136351119769646) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 114359611818040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581215) (lf 900827139401121836) (lf 135247849783366) (lf 1581215)) (node (lf 12819292319) (lf 1144014371380248630) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 116561655005256) (lf 1925349) (lf 1925349)) (node (lf 3416479) (lf 138004279394392) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 6051207673089068548108) (lf 10134560903)) (node (lf 92919873962120) (lf 1008922877850550356) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772262603) (lf 6420241649148895789096) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1071941932861472780) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 3441021) (lf 8560027923010472411158) (lf 17043571204103)) (node (lf 16308936883) (lf 7527046280379342618640) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 100067101294636) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 747687708499165220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 139648916750462) (lf 140748629000230) (lf 14295408773)) (node (lf 1548467) (lf 810734804814692382) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 116560312827956) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 107762541969476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 864786790262095907) (lf 140753058463832) (lf 1400995)) (node (lf 1614019) (lf 1144026466008154188) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 139652204838996) (lf 7852597349) (lf 7852597349)) (node (lf 3244303) (lf 1108013062084804712) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1152998479547695112) (lf 1138823)) (node (lf 8412526040113556504708) (lf 864791188308672547) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 9150341752166807830558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 85221278416904) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342520453) (lf 3318163) (lf 140746884169740) (lf 11342520453)) (node (lf 59926403915789) (lf 1144050657881211000) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 7527091329569755938856) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1071941932995690510) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 8707610890496253411364) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 9297969740255699828752) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7986683927) (lf 9371954890327439704108) (lf 7986683927) (lf 7986683927)) (node (lf 140204444672243) (lf 1107975678689460260) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10134659209) (lf 1116979577060089886) (lf 130849266401336) (lf 10134659209)) (node (lf 8389107765) (lf 1144006674798854184) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 9298167919530025418806) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 138002668585030) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 74772696727560) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 12886237248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964745) (lf 95668115193886) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 1098963530357309448) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626565) (lf 3228009) (lf 140747018272782) (lf 42332338626565)) (node (lf 131403384971431) (lf 1144000076923781136) (lf 131403384971431) (lf 131403384971431)) (node (lf 122059750981774) (lf 9150503887250951602216) (lf 122059750981774) (lf 122059750981774)) (node (lf 16443662547) (lf 1130531059751780372) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 13087408144) (lf 1044925280483328036) (lf 9731940489)) (node (lf 135802505322663) (lf 9371810759746200797200) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987481672) (lf 9150449847353957941294) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528440393785) (lf 1062940781927301158) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 1098986069003272260) (lf 1302559)) (node (lf 4362592287) (lf 1135002774078980142) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 123158187999296) (lf 843877) (lf 843877)) (node (lf 1157564759124213952) (lf 138002668650576) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1105927) (lf 3260741) (lf 1044909887320686600) (lf 1105927)) (node (lf 7046766629) (lf 954875284275494988) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035209) (lf 109961766567966) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425576) (lf 137998104985612) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95118293049477) (lf 3277173) (lf 140747421040660) (lf 95118293049477)) (node (lf 4362444817) (lf 6715371526736136437776) (lf 4362444817) (lf 4362444817)) (node (lf 14027399313) (lf 9297942734051098345516) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028083) (lf 85222218203158) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243022085866012676) (lf 100066498150454) (lf 1107975676206186532) (lf 1243022085866012676)) (node (lf 66524279119913) (lf 9150593946049359642640) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728715) (lf 9372062977818008420398) (lf 1728715) (lf 1728715)) (node (lf 140754200477940) (lf 127553751547960) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1581213) (lf 954857689941966892) (lf 140753326932038) (lf 1581213)) (node (lf 17114325151) (lf 12886179904) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 139651399532616) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 138004682096728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 1153003977374351372) (lf 11208417415)) (node (lf 127554691580040) (lf 1135023662652096579) (lf 127554691580040) (lf 127554691580040)) (node (lf 1679437) (lf 7379472340983537303592) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 140747891376140) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 140747555143702) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 9297933711458680799248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 7379562415175108132908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513108) (lf 882795697320525860) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117110136348821) (lf 774706001822973982) (lf 1062940778773020710) (lf 117110136348821)) (node (lf 1564851) (lf 954849992890810398) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 138550545711156) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 107758045659163) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528894275589) (lf 11678277678) (lf 1108016358136594520) (lf 55528894275589)) (node (lf 46734412161093) (lf 1144030864054665300) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 139653010145376) (lf 7315693637) (lf 7315693637)) (node (lf 3211543) (lf 1071986464089030764) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 1130538762238869612) (lf 90119)) (node (lf 99517413531813) (lf 1135002771930857507) (lf 1153056760107286632) (lf 99517413531813)) (node (lf 97926681115943860034904130) (lf 1135043456009207928) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 9372081032898448162936) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 8707601870102859120652) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 1135030259721961539) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 9297933724652820332584) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 85221681070094) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387271) (lf 3539327) (lf 936831191771381782) (lf 96216999387271)) (node (lf 31339638464533) (lf 7822203192758487072784) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 9371810775139363586092) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040562678857908) (lf 1130517866685792292) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080563219) (lf 864777994370547742) (lf 1153051258119880742) (lf 2080563219)) (node (lf 1466523) (lf 774711505353801768) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 9298023804341949300790) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 1130531062973005892) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3162411) (lf 1153003977105915912) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 12214255651) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528711) (lf 7084324430306089467934) (lf 4899528711) (lf 4899528711)) (node (lf 7449927751) (lf 137997836664840) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261177481) (lf 3490145) (lf 9076861010750892507148) (lf 110512261177481)) (node (lf 1062952877763674276) (lf 774704907478728720) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117504253868195217548) (lf 105564391079976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 738675560972320788) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957263) (lf 900799095143424016) (lf 90165859516452) (lf 5435957263)) (node (lf 1499191) (lf 7822239221555506102288) (lf 1499191) (lf 1499191)) (node (lf 12617996333166321254422) (lf 7822230230848925761582) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 140204310421687) (lf 137999849816102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286299) (lf 774711505823563816) (lf 140753461166136) (lf 1286299)) (node (lf 16980123837) (lf 918828892453175340) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 109964048269376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002361) (lf 129752774836294) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 7674728314962298044424) (lf 9463472261)) (node (lf 2751782949) (lf 1144021520621748288) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745221) (lf 7527082316872943042590) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 140747891343368) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797121270329483268) (lf 3195245) (lf 1107963581578280974) (lf 9887797121270329483268)) (node (lf 1071961176664260750) (lf 6715326490739862650896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 123156577386536) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 1130538756333289492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 1144021517400522768) (lf 936838888352776228) (lf 1543675923)) (node (lf 1107986125593821334) (lf 9371846788543219826704) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680011) (lf 9150485876150976970798) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 1130538757541249062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546511) (lf 1144006675268616232) (lf 1153055658179723332) (lf 10671546511)) (node (lf 8523341871) (lf 1144013271868620852) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 139650862661696) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 1071971070926241872) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 9076861008551869251592) (lf 1543626759)) (node (lf 7046897705) (lf 13691805772) (lf 7046897705) (lf 7046897705)) (node (lf 127557309112456) (lf 116558836432926) (lf 127557309112456) (lf 127557309112456)) (node (lf 1925227) (lf 936833944040112140) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 1153055654958497812) (lf 7526974222789667537028)) (node (lf 1369129474045837328) (lf 9297915697060171284496) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 16309199059) (lf 8264952087519248678956) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 1130533258909286422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626131) (lf 123158389817440) (lf 91265371144230) (lf 99516339626131)) (node (lf 11511308769138242388008) (lf 139647641436176) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9224371956932425629850) (lf 105565196386356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 138004682096696) (lf 1024123) (lf 1024123))) (node (node (lf 1008911880251736208) (lf 13087637548) (lf 1098992666073038928) (lf 1008911880251736208)) (node (lf 17248559293) (lf 13423050824) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 136353133035596) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 17181925464) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 1108016360619688046) (lf 548883)) (node (lf 125906229469349) (lf 819754099167117364) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 6420223629252828135454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 698136016694919176) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907719) (lf 3293529) (lf 1153012773467504652) (lf 9731907719)) (node (lf 15772016811) (lf 16644595832) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 95668786282536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 137998239318030) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222795) (lf 107212853870608) (lf 9076861016248450646038) (lf 11745222795)) (node (lf 64324987297813) (lf 9371729694952907980816) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 7822338316140471222316) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 1130531060825522212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 954849988058832926) (lf 140750642249784) (lf 10671546515)) (node (lf 2056347) (lf 864783497901375528) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 9371846809433940754486) (lf 6510338079) (lf 6510338079)) (node (lf 69826975227999) (lf 1098986071620747332) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1153011673687425032) (lf 1089541)) (node (lf 127005338443943) (lf 1116999922186387510) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 9150359766565317345310) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 137997836812296) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3195235) (lf 6125057700878335901710) (lf 1006739467)) (node (lf 1062952877763625100) (lf 864776900026302480) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898083468) (lf 7822320299542938452008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 882790749048438804) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957257) (lf 918841536031588368) (lf 140748494667812) (lf 5435957257)) (node (lf 65424633258007) (lf 9371765723749927010320) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 100067235512366) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822262) (lf 137999849930790) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10537312397) (lf 878301994170105896) (lf 1044942872669372484) (lf 10537312397)) (node (lf 12684992669) (lf 1135001674567352364) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 112163071557696) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358969537) (lf 134150821412934) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 1153029265873731592) (lf 10000375941)) (node (lf 2751782921) (lf 13422362659) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852041) (lf 9150404802561591132190) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915945) (lf 698139315498287116) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112710479093899) (lf 3211631) (lf 738671707447132180) (lf 112710479093899)) (node (lf 4362461229) (lf 7822131135164449013776) (lf 4362461229) (lf 4362461229)) (node (lf 1513254010118275088) (lf 139649252048936) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 68727597867093) (lf 747682760361295894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 107213659275304) (lf 9002947946860493013028) (lf 12013723795)) (node (lf 31339772813353) (lf 9298077826646756917264) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 9150539919346505515054) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 138001863180344) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1302685) (lf 810742495423397932) (lf 129749620555846) (lf 1302685)) (node (lf 12953575583) (lf 12215091254) (lf 12953575583) (lf 12953575583)) (node (lf 942147) (lf 7822338331533634011208) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 1107999867945271376) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3457353) (lf 1152999579327774732) (lf 4764917767)) (node (lf 128104447402149) (lf 1144026466477916236) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 9371954882630858309662) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 1130531059214909452) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582788) (lf 3375485) (lf 738672806958759958) (lf 7527046286980976582788)) (node (lf 92487031301390908245950482) (lf 6715389541134645952528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076821) (lf 9371756731943835041836) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641205973) (lf 1107970730551590934) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12147990677) (lf 1597596) (lf 882796792335859750) (lf 12147990677)) (node (lf 1007679) (lf 756691609286148126) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 112162266251316) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 138005219033144) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1144008874291871788) (lf 1153055658985029712) (lf 417827)) (node (lf 581699) (lf 13691486284) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 9372081008709192351820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 1130534363923857512) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1130538762775740532) (lf 1204357)) (node (lf 8412526040113757855906) (lf 1008913530995081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 7379454321087469649950) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1130493675550572552) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907717) (lf 3440987) (lf 882782497476739084) (lf 9731907717)) (node (lf 3020201997) (lf 17046683715) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 98967321215016) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 1044920335231418382) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745353871) (lf 878294295977984016) (lf 7674593222366639472676) (lf 11745353871)) (node (lf 134702859460773) (lf 7822230214356251344912) (lf 134702859460773) (lf 134702859460773)) (node (lf 7986683987) (lf 9298113870836938735660) (lf 7986683987) (lf 7986683987)) (node (lf 69826975162423) (lf 1130534359360454692) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12282159239) (lf 10940039198) (lf 140751447654456) (lf 12282159239)) (node (lf 4362575917) (lf 11275567144) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 116560447045686) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 140750642962500) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 1153012773199069192) (lf 4630585349)) (node (lf 100617059360903) (lf 954870336271843392) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 7084333437505344225310) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1130533257969762312) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3342691) (lf 738668410120208398) (lf 11476787339)) (node (lf 7449468967) (lf 10470162448) (lf 7449468967) (lf 7449468967)) (node (lf 16040681615) (lf 9371846801737359360040) (lf 16040681615) (lf 16040681615)) (node (lf 1990771) (lf 85222083985428) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 9663963152) (lf 1153029267752779812) (lf 9731956873)) (node (lf 93696104730988573316399126) (lf 105562780467216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 7527136368864564609070) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 137999850078246) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 918841537642201128) (lf 1044942872669519940) (lf 14832607389)) (node (lf 1564735) (lf 954858788983832622) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 9150539929242110165056) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124410592) (lf 17181139014) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 140746615734280) (lf 13221666949)) (node (lf 57727112241161) (lf 1117002671837872200) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 9150449838557864919070) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 747682759690207244) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293082253) (lf 3342703) (lf 140747420925972) (lf 95118293082253)) (node (lf 4362461201) (lf 9371657637358869921808) (lf 4362461201) (lf 4362461201)) (node (lf 15101206733) (lf 7527055302971760164908) (lf 15101206733) (lf 15101206733)) (node (lf 68727329169461) (lf 1130511268676403222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 95668451639342) (lf 1062939679261392932) (lf 1220629)) (node (lf 66524279136297) (lf 9298113855443775946768) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827019) (lf 138550143057966) (lf 1827019) (lf 1827019)) (node (lf 141303956300009) (lf 138002668585016) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1843359) (lf 918828887084204067) (lf 17180590150) (lf 1843359)) (node (lf 17114325175) (lf 900825489059938368) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 9150539933640156676168) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 129752774836312) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 7674521151578461880332) (lf 11208302727)) (node (lf 127554691580068) (lf 14227767331) (lf 127554691580068) (lf 127554691580068)) (node (lf 13758980235) (lf 6641602578033813061672) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 1098963530625744908) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 25840603766799) (lf 3473789) (lf 8707601875600417259542) (lf 25840603766799)) (node (lf 12282388627) (lf 7822194185559232315408) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 9150404810258172526636) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461493) (lf 1130494776941264932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295670933) (lf 139651064234110) (lf 936839987864404006) (lf 14295670933)) (node (lf 1548459) (lf 819742004069449758) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 9150539922645040398388) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 138001863196740) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 900827139535339566) (lf 1099008059235991640) (lf 1466531)) (node (lf 1663171) (lf 14228357204) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 9298276022413756923988) (lf 7047258181) (lf 7047258181)) (node (lf 3326223) (lf 1130538761970434152) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1152999579059339272) (lf 1204359)) (node (lf 1368103) (lf 900827140072210486) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9371702681051725103134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 137997836550152) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3375457) (lf 1044912086343942156) (lf 13490004101)) (node (lf 95119232770189) (lf 1144052852273938499) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 7822239234749645635624) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324271) (lf 1130534357884059662) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140973581) (lf 878297594512916496) (lf 1153012775078117412) (lf 1140973581)) (node (lf 1098981675319574676) (lf 9371756716550672252944) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7986634823) (lf 136350985551916) (lf 7986634823) (lf 7986634823)) (node (lf 136905775538359) (lf 1130538757407031332) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237129) (lf 1116999920575774750) (lf 17180590136) (lf 1237129)) (node (lf 8389107757) (lf 783720903631814700) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 9371954895824997842998) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106302) (lf 10402594886) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 1044909887320424456) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 12885450816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 9297942726354516951070) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1130537656016338952) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217707533) (lf 3260777) (lf 882783598196326414) (lf 42334217707533)) (node (lf 131403384938639) (lf 6198817656675055681552) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855844003982) (lf 9298077839840896450600) (lf 130855844003982) (lf 130855844003982)) (node (lf 16443662515) (lf 1062934734143586324) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 1116971880478695440) (lf 1062939679261245476) (lf 114908697043081)) (node (lf 135801968320663) (lf 7822320286348798918672) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 9298023799943902789678) (lf 778333) (lf 778333)) (node (lf 66528440295513) (lf 1130533259983028262) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10551960965571011592206) (lf 11274616867) (lf 1107993268392230980) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 1144009973333737518) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 9298167925027583557696) (lf 876645) (lf 876645)) (node (lf 1157564758855778496) (lf 1044949473161969744) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1098953083654438920) (lf 1006706695)) (node (lf 31338833158153) (lf 1008918473160097859) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557309112516) (lf 9150485867354883948574) (lf 127557309112516) (lf 127557309112516)) (node (lf 1049465172316979368) (lf 882790748511567884) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093893) (lf 3252619) (lf 1044916484390453268) (lf 112710479093893)) (node (lf 4362412049) (lf 7379454313390888255504) (lf 4362412049) (lf 4362412049)) (node (lf 123709085556937) (lf 6715425585324827770924) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641320661) (lf 137998776336406) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645083369476) (lf 107214598799414) (lf 140748494929956) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 9298167898639304491024) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 9372080992216517935150) (lf 2056403) (lf 2056403)) (node (lf 136905708437736) (lf 138004279394360) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1843357) (lf 954870334929666092) (lf 140753461166150) (lf 1843357)) (node (lf 1581121) (lf 1116998271174115392) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 9372062992111659581512) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 138005084799064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 747680011046158471) (lf 3391829) (lf 6125057699778824273932) (lf 747680011046158471)) (node (lf 127554691563656) (lf 1144030866671910996) (lf 127554691563656) (lf 127554691563656)) (node (lf 59928551710789) (lf 7527046293573482151976) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 698139315632504846) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961448981879765196810) (lf 3383707) (lf 882787996242837526) (lf 9961448981879765196810)) (node (lf 1482805) (lf 9371720687753653223440) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 7822284272944942678060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513076) (lf 1130511269615927332) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136283269) (lf 878296495940796446) (lf 1098969576328855590) (lf 117110136283269)) (node (lf 1564843) (lf 10604478494) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 139650057355316) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 107762542116932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88253503491431971867082756) (lf 11677491246) (lf 140753461166168) (lf 88253503491431971867082756)) (node (lf 46734143692805) (lf 15033663584) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 9372081019704308629600) (lf 7315693605) (lf 7315693605)) (node (lf 3227927) (lf 1130534364192292972) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 140753327317100) (lf 155655)) (node (lf 95119098552453) (lf 1135002771931029550) (lf 9076870070726705397868) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 1144050655263965304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 138004547862555) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205152082650513412) (lf 3490135) (lf 1153011673955860492) (lf 9740205152082650513412)) (node (lf 11611234443) (lf 1144037463741677664) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 9371720700947792756776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 137998239203342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745239183) (lf 107212047671312) (lf 1153035863883120662) (lf 11745239183)) (node (lf 64325255864357) (lf 95667175669776) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 7527172396562072010796) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 90170356072484) (lf 2023543) (lf 2023543))) (node (node (lf 2080563207) (lf 900827138461597726) (lf 1153055656166457382) (lf 2080563207)) (node (lf 2056371) (lf 783718704608559144) (lf 2056371) (lf 2056371)) (node (lf 9298167940976408625308) (lf 9371810780636921724982) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513899808129212) (lf 1062957274601717828) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3195179) (lf 738665109437841416) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 12215148598) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 7379472335485979164702) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 936833943771676680) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490266249) (lf 3514795) (lf 1153051256375050252) (lf 13490266249)) (node (lf 1062944631225090188) (lf 783712106733486096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 9150449844055423057960) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 1130493676355878932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 900809545336029200) (lf 1044925280483213348) (lf 1140957193)) (node (lf 31339772698647) (lf 100065222246416) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856315781142) (lf 98967723868206) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 140204310323383) (lf 882796796832153638) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302683) (lf 878296496611885096) (lf 140753863868472) (lf 1302683)) (node (lf 12685058221) (lf 954857689472204844) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 9150485886046581620800) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 138004547862598) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 882780299661443080) (lf 10000343173)) (node (lf 31338833174565) (lf 918844280247222307) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 98966650126366) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757367775272) (lf 140746616168456) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 95117487743115) (lf 3244397) (lf 140747018534926) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 7084261372214724771856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 9150593959243499175976) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 140747891441684) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 89620802142238) (lf 8560226089090658467876) (lf 10134659219)) (node (lf 1107989974220062870) (lf 7822338300747308433424) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608356753915930) (lf 112161863598126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528305946681) (lf 140748629696550) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14966579351) (lf 783720904101576748) (lf 114355115524166) (lf 14966579351)) (node (lf 8523341855) (lf 864791194482769974) (lf 8523341855) (lf 8523341855)) (node (lf 843811) (lf 9298276011418640646208) (lf 843811) (lf 843811)) (node (lf 3227907) (lf 1130534362313244752) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 1153051256106614792) (lf 2617368583)) (node (lf 7046766601) (lf 1117004865827602499) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476249731208) (lf 9150539910550412492830) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 85221547114508) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 6125057705276382412822) (lf 7527046280383705464964)) (node (lf 1466419) (lf 9371702673355143708688) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 98967589650476) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028069) (lf 1071941933532561430) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108525670547) (lf 1277987) (lf 1044926379994841126) (lf 117108525670547)) (node (lf 499739) (lf 9298275985030361579536) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 109963242962996) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 134150821412920) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 1116987273641484332) (lf 1107999865461997648) (lf 303139)) (node (lf 140750441922748) (lf 1117002669220626504) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 138552156323916) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 1062977065811017832) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1130538762373087342) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 878307492533633076) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 6641584558137745408030) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 698139315229851656) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 3342681) (lf 936825693676175372) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 16912449603) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 9297942731852075089960) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598604) (lf 936833944174329870) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938911367) (lf 711647910458277904) (lf 1153055655092715542) (lf 96217938911367)) (node (lf 99517816152213) (lf 6715425569931664982032) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 112161729380396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800691) (lf 1062939682415673380) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282159251) (lf 954870333990141982) (lf 5906153528) (lf 12282159251)) (node (lf 9224227824150015983770) (lf 900812294920405032) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040479) (lf 7822338321638029361206) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902398014) (lf 1130537660042870852) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3244337) (lf 747672308692598792) (lf 872488965)) (node (lf 100616656707719) (lf 1135007169977540662) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 9297933719155262193694) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1044920334828765192) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3228003) (lf 7231862345302922264590) (lf 5033287691)) (node (lf 1433647) (lf 900805697045331984) (lf 1433647) (lf 1433647)) (node (lf 16040845521) (lf 109962437656616) (lf 16040845521) (lf 16040845521)) (node (lf 16040911023) (lf 1130511268542185492) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 954870333050617872) (lf 882795691616272420) (lf 79724190736521)) (node (lf 65424633159703) (lf 7379562399781945344016) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 9150404811357684154414) (lf 6510288969) (lf 6510288969)) (node (lf 1117028513516142774) (lf 936839992360697894) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 14832345237) (lf 878307491728326696) (lf 140750642266180) (lf 14832345237)) (node (lf 16980091053) (lf 1144008873822109740) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 9298077853035035983936) (lf 15101321425) (lf 15101321425)) (node (lf 141304224751809) (lf 138005084799046) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 936823494653034504) (lf 11074117765)) (node (lf 7046766631) (lf 13423108168) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874249) (lf 7379562407478526738462) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 698140415009931276) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835723) (lf 3244399) (lf 7674584206371291693076) (lf 112711552835723)) (node (lf 3154485265) (lf 86871082516496) (lf 3154485265) (lf 3154485265)) (node (lf 1513262256791060496) (lf 9298275998224501112872) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 68727597867061) (lf 1130494776001740822) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 94568940011564) (lf 9076734923155465437220) (lf 14161207443)) (node (lf 66524279136309) (lf 9371864802941729341456) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056413) (lf 9298113871936450363438) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 10402447416) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12953313437) (lf 819749701120606252) (lf 130849266401350) (lf 12953313437)) (node (lf 17114341567) (lf 1116992773615976502) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 112163608428616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1130538760359821392) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 7674512144379207122956) (lf 4765048839)) (node (lf 128104447402121) (lf 1144026468625399884) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328511995280900106) (lf 138549069316126) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726059) (lf 1062934733606715404) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3391869) (lf 7674584207470803320854) (lf 1171471)) (node (lf 12282405043) (lf 7084324422609508073488) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 7084369473998944649260) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 1130538756467507222) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295474325) (lf 136352529350776) (lf 1153029267886997542) (lf 14295474325)) (node (lf 94905178124558540946620442) (lf 774706007795662878) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 9298077846437966217268) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 17181139000) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1144008871808360492) (lf 1062977062656868440) (lf 1351843)) (node (lf 614467) (lf 1117004868243882060) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 136353669906516) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 1099005862830047336) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 140754334679156) (lf 1335429)) (node (lf 8412490009117514285188) (lf 13087703092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 7822176178857304195102) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 747682759421771784) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454789) (lf 3490139) (lf 882782498684698636) (lf 92918464454789)) (node (lf 7315234853) (lf 17047249022) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 7084369471799921393704) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1130531059349127182) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6420178585566483398790) (lf 774708755769425936) (lf 747687704002871332) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 98965710602256) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986683975) (lf 9371900847131911159852) (lf 7986683975) (lf 7986683975)) (node (lf 8523800631) (lf 1098968479434702884) (lf 8523800631) (lf 8523800631))) (node (node (lf 819742003734659206) (lf 10603749406) (lf 127550328864824) (lf 819742003734659206)) (node (lf 8389140541) (lf 1116985077034582056) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 9150539923744552026166) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953183) (lf 140754334285892) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 882780298319167496) (lf 1409392645)) (node (lf 127005875364007) (lf 1008911876090257472) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 7379481342685233922078) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1071941932593037320) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 8707601871202370748430) (lf 7453250302387237781643)) (node (lf 7449468943) (lf 1116978479159509008) (lf 7449468943) (lf 7449468943)) (node (lf 16040845455) (lf 7822338313941447966760) (lf 16040845455) (lf 16040845455)) (node (lf 7986913395) (lf 137998642118676) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697059465) (lf 10939924496) (lf 936838887815823396) (lf 114908697059465)) (node (lf 135801968418983) (lf 9150449830861283524624) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769429) (lf 7822284274044454305838) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393833) (lf 1044926383417786406) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572181645) (lf 954855485616750627) (lf 1062957271447437380) (lf 121506572181645)) (node (lf 4362592311) (lf 11678220334) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 9298113881832055013440) (lf 17248821457) (lf 17248821457)) (node (lf 1157564759124410560) (lf 17181925446) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 936823495189987336) (lf 13221798021)) (node (lf 3825541157) (lf 1135017065582231619) (lf 3825541157) (lf 3825541157)) (node (lf 114912455598217) (lf 9298023791147809767454) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 1130494775330652172) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112710479126669) (lf 3482023) (lf 882786896731209748) (lf 112710479126669)) (node (lf 4362444841) (lf 6346436645261274316816) (lf 4362444841) (lf 4362444841)) (node (lf 14027432081) (lf 7822203208151649861676) (lf 14027432081) (lf 14027432081)) (node (lf 112434676557187077582389300) (lf 85222218055702) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801122323) (lf 107214061928494) (lf 1071946878650351652) (lf 46732801122323)) (node (lf 35737953542185) (lf 9371900831738748370960) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 139649654702126) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 10402594872) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15101075615) (lf 918828892922937388) (lf 140753058463814) (lf 15101075615)) (node (lf 12819226783) (lf 918839887569453120) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 136352864600136) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 138004547862616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 675616915825278988) (lf 10134610055)) (node (lf 1044928033423917192) (lf 14227767363) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 6715389554328785485864) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 1130537656284774412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25840603750411) (lf 3506557) (lf 9076536757075279380502) (lf 25840603750411)) (node (lf 16308953267) (lf 94567664025616) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 9297978762848117375020) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 90170355810340) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 878294296917508126) (lf 1153035864956862502) (lf 99516339626117)) (node (lf 1548443) (lf 864778000343236638) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 123157382692916) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 936856485035114564) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 918841538044854318) (lf 1108015258624950360) (lf 1351717)) (node (lf 1728707) (lf 1117009266290393172) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 9372062998708729348180) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 140753058881640) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 666607517547266056) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 918834390481076278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 6420241643651337650206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 882790748243132424) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261111941) (lf 3408225) (lf 1071933684510818316) (lf 110512261111941)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 100066832859176) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 1098963530759962638) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 882795691481956388) (lf 44531361898509)) (node (lf 1098977826827436180) (lf 7084369458605781860368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7986634775) (lf 138550008840236) (lf 7986634775) (lf 7986634775)) (node (lf 140204444672231) (lf 140748495478820) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220745) (lf 1134993975838007326) (lf 140753058463800) (lf 1220745)) (node (lf 12953559221) (lf 819749700650844204) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 136351656640566) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 16845045830) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 1062924286098341896) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 13087801408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852101) (lf 9371729702649489375262) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196222757368004680) (lf 1107970729612066824) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9887652990688889487364) (lf 3309929) (lf 140747018387470) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 6346391609265000529936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978771065159822) (lf 9371864816135868874792) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 1130533258775068692) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940557) (lf 1116999919636250640) (lf 1098968476817080356) (lf 14026940557)) (node (lf 855784546461073558) (lf 8265042144118633463824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761939) (lf 9371810776238875213870) (lf 761939) (lf 761939)) (node (lf 66528440295481) (lf 1071947981182058534) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960982613777399830) (lf 11275624488) (lf 140750642413636) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 819754098697355316) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 9371954901322555981888) (lf 827459) (lf 827459)) (node (lf 1157563659344150720) (lf 1130531063778312272) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1107960283043397640) (lf 1543577607)) (node (lf 57728185999397) (lf 13690830883) (lf 57728185999397) (lf 57728185999397)) (node (lf 114362699776136) (lf 7822338308443889827870) (lf 114362699776136) (lf 114362699776136)) (node (lf 9150634525732254580904) (lf 1130511268005314572) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552835717) (lf 3277175) (lf 140747421188116) (lf 112711552835717)) (node (lf 11215908652483279650832) (lf 7822176171160722800656) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 114912724066449) (lf 7379508371979579588652) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641320629) (lf 1044920335768289302) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312403) (lf 109964250284104) (lf 1153049058962374692) (lf 10537312403)) (node (lf 11511056563710617616424) (lf 9371954874934276915216) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1728667) (lf 7379517383576880857140) (lf 1728667) (lf 1728667)) (node (lf 140754200477928) (lf 129752774836280) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1581201) (lf 1008900885470511148) (lf 140753863868486) (lf 1581201)) (node (lf 4362575929) (lf 1135012669683630144) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 116561923440716) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 135250333057112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3424597) (lf 738667309400621068) (lf 1122313)) (node (lf 1400875) (lf 15033720928) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 7822194198753371848744) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845393964) (lf 698140415144149006) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9961448981879765196806) (lf 3408255) (lf 1153029266813255702) (lf 9961448981879765196806)) (node (lf 31339638579221) (lf 6715398548333900709904) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 105564659515436) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618382004) (lf 90170355925028) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7822230220957683957892) (lf 783713199668355102) (lf 140748629147686) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1116979579476443166) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 7822284278442500816950) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527037) (lf 107760394633284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274414894044227608610) (lf 13087653934) (lf 140753863868504) (lf 88255274414894044227608610)) (node (lf 55531042086981) (lf 16644276344) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 138555109113976) (lf 7852564549) (lf 7852564549)) (node (lf 3277079) (lf 1099008061853302892) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x452440b911526ab018c04493538fca4cee424886b25d1205e89b8063228a022428b914f0fc6226c418863303e201fc40b90b30a3243bc19e8241055e4d4c09882e30532420240bd13700c645140448517229e1f7447588570c6607c41f6807f01de4d44877833d047e09048a593530286205c8988035081613c499d4817867a18cc0f883f30c12014420f841d0af603240158147029e14343a98816a6a718cc0f8833d047e09048a58b4322a31d548a85351a26e4d3e28c914491832304411534da66a021a9a5c8e926931f6c0435347913620829a2c5e30d654d0e3229341a5ce4cfe96488b6a67b00c499dc199219d4ce615a8222a66f1dec34893338bc61bea992c3eb0bfe13bc205514b8452090c22f84650cae40a42149137228a4ccc8a5913700c614648779337010e02240168031264a048486781ad2166071415c53378c4a018c99ac7e5109221ac9735333a28a145c8a7872d0f2a454215cc119024242cc97c82bd05724c342508491054a12e41d0859503c94cc60938080a65f1ae430985eca65b13c4205522387e6488a995c035010d4ca60269327835a4be298bc32f262d230642488c10c814c96019802f21014c8e9888063264322fc98fc087068f226c3f14345868a0dec1a3531d808a04bc39852bb83ce4aea98bc1e9262d4c6e0f4832904a608949698646a63320743f9c8dd0fe54c5e310806b04491ffe46887fe8647082c0be831f86460dcc18f531583461d9c2c583c70f1e48540df531382de15fc286525b87b2496a382c4550c12196237fc39707260e5467545038e42140a34cc47109751a5638285d50dfd174e34c85d30d294c4630f8644a61f185c10d45018a021592986c0b101c54c2e35c86130df94c261e8833ea60f17ac01553058c1e128434c53039092230214dc8e910c24b9a100c1e700720a6c100530182f60c7297fc0b1022d1cc605880e68e5b1cb42ee8730a5fb18e412052fb87964982472c9011077239441d52f98162039297bc1ab034a039297ac4e50d89236647588d8a5e707cc143802aa5e31e5435952efa5ce23ec04452cf80c64b3a976c32904494bae00f85eca5d318b4973c3ed084d236e46888daa5cb0bbc1c752e386ee0e2415152e183e218dc2f652df844a4b7642887daa5b70214407c80f25b323ac3ee482f91ba20ba96bc64325ab088c969c851116d20ae474882aa5a34b2443b52cf87da109c04288fb90c223a43ed487b91f623f443d52cd850a0afa965cf69060a3b0a479c4f911e621fe472887e91df1ac408b84ba91c718bc32d47d391de1f4c44f85a68fab1f54471440987d61022964c8e910c14b1e2a8856309494b161948c98a587079c10047758eca1dd23b9c7650ee54af63b692bca5830fac2fa844108114afe3f58810a57b1aec2b252bb860a17dc01e8202a57317d42228644a56f0d8440c88e910794ad637b878481db16741ed87a081d303a400980eca56715ec20784a4a5630f3c3b5871b0f5a1e7a957c6f30dc217b22a0c39d0cf61de2246c8a5114e213a244c4890a821232956c5690a6a168a955c7690afa1ba43c44885879e1e82293c527110a201a3c3c5810f0d4aa623b876f0b321a943d0837d0ce14a9e3b487850f0e1ae430685ec8f8b015420d47c3801e1f143e152a58ed61c6c3cf85530d894a8e2d487912543484c44e529f87b21e8a94ec60908314a6e305826d0cb94a6630d8646a52f17dc100450387aa1e7227fc4ff0a06159294ac59f03c902d605a82b9022d4a4e303865aa4eb00240009274a523160c270528f85ee0e3a946c57b09514a2e378875ca5130bbc1a05287a4ee20fa939c1a524e51e8e3b587a2a50b2344420528187e64a02941c3f303de015c01552818842134c20f527f8af615923fbc8eb0fed232e47488caa4fb0e7c0f24e9d9d3a3a6c2b2527ba4ee22e293cc61700ae107242ec89b10b949de475880e902f1ae439747cf8f9e205a05bc1ab016d49d62fa8645248a102a939c56506f206e2938c3110c2a1af43815269840e00aa401d269100549be34d82c48fb3200c3ec889d0b5149b631c823ea4d707c4120526991fa2272933c16302e600aa932c5e30df9498e08a9261850a0b1292fc57b0a15497692785a8a4b71dac2cc86b10f4149662ba84dd0949495e42c87eb91ba1faa3fcc8d10ff1231e46e88c6a4ab1da43c3525391d6215a928c89d110323f4440524fa436227a443c8a7110d22163ea8884a493492462c81db170549260e99248a49b217444d8814a4971604255488b90ae23ac4455249839a2f82923c6570ebd1e763b5879ca48b215c47588b88d9f1b3c1cd8776a48719ac3485241850a0b02331c2850d16082415246618cc21744331523fa42623b21a4c349247b0e0c164523b83e607d41c75239850a0aa291bcb4105b6342a91ac769075e1a343c44825a44a0f823e0c7c1104a0a0a919c205074e0a8a918c3f507ee1592493c92b124e00aa917c52d09c613f2916c4e30a4d48ae20a802aa4530bbc913c285074e0e3a912d21b1099488e309841ea4432034428c8e910311f5e3eb885091571f0445585cea43f051c015521d841609e290dc8f111dd4866425921791fa200a90ac9031013229c404521391fa23ea908c3a7054916b647d88fd109516ae0d1858d077606fa29ec5ad0a7a16aa907c67107121592906c4770971) (ReplayFast.packedGroup 6 0x20023f6c89b0fd921d646b887490db235c436482791e2209a1b7c8f106dd010e478804290e723c4439483591fa20d241bc8fd106d224646888de88df2374237487991ba21e2176c8eb05d91f2647587c88fd323ac3f445cf9166173a438c8b10b9d21be45785ce8a8f22642a34847912a151a41ac8910a8d20a644b8546904f224c2a3446f90de11ba3e8c87108dd0dbe423836e85db20d4176428390520a0a3e4c8270505010e3e88042801f1f2400747c78f8e003a3e5c7cb001d1f363e6800ea29b01a48a6536180de4d82987c1ef261d4bd63b692f4840317f410052e980de4ba23c3c7690f0d4aee12f92ba8f8b0fcc3e248858ed6221294ec3f325394a6e319929a816b01e405a41538352054a362c76d0d890a3e0f9828e8f371dac3cd479f8ed61e7a3d0c76b0f4108f60f8823c847707c411d41b9834a06e210dc1ef043508660f78218842b07bc10a421783de085a20dc3f3083510861f984208ce31dbc33847858ed21e123c1c7690f051e063b4878085f707d417d44e987ee13a2109c1ef0425072e0d381ca8f131da43c4441d87e6107220cc3f3083149b603d926c91d3166447440ed8ed603b293cc3f324f148d62c09234a15b01a403790aca75b125c20e53ab87060df41a053a9831a00aa9d3c7ef10a94e8622293a0855b1ef437487ba854f0a9c1ba82ac81ef03dc0c553a5815a03ea996c03f265945161279144a74719ac34751318c1e44c2914c3d12451208e4248822a7270994321514b84a6452a96ac24f03d24a6415a92d4a6b311c425452d78c6a4e4a8a2c1e9056a4b5a89bd137228a4d640ce81c8a74300fc95c924526594e7e129873f047e4b4c322526d83e20cf4936539da682190a9cdc7c310c54e6623884b8a72f13e49cac89f10fb23c443e532d87d617d49964505a57a15940a784e88a031414280440b87d6102a112c1e90449452e0f4862122954e4e3ca8728a723046c04252fd80f607c419e92fca6d318349b4538f8c3e4b9a9c6c5f30e864c429abc031010d4d3e086802aa67307a499c53038c424c9a814c5f50c36190a430c4fb26ae21f20e4c1c9226d109e30f9340839340a403181c9087a187c1f68861084d4a7e3f293030c85452698187e491d31ac494f4861839210f430f826710d2218444d88e9117e1f6c0438089269e45242f88642a7174b6404347e381020a643f182e3113620c245ac8230b9e212445a4819903223a43ed8080a713048404048ad8d42173c46688eb11594e1e2bd850ca547162c951538586121cec9b748c591d623129b8c4710ac9155630484c184de197225ec4bd0aaa13029b7c25126cf0ca495b823ea6bb03ec3f7c8e90fdd233e46e88cea28f0a642fd84851e09072689b81c9228a10ec8148519228d4d4e350882310922352422c8fd108a0dba420c84111a21f82867c6530bd9087e0f481210566022496e821e8393433c0e45351828a13c401f815ca64f07a4126935ca2471ae43945115a67a4532867d137219e01cc99350ef8c0a022a867d029226e016c877807b222a06648918251219e4cee018934a8a270c9c9b0450f8a1e152c28952ed80de4cec11f50efa6a243ba0e4c1c925da40a220fc3f3083d4d1e973933d81f61fcc43252eda6a2451a8a8c6310cb5453e1c182be90af215c475806f26dd451e0ce90ee905720ac40c481781462b8a0e4d1470392205a2e0c5c10b76452e1938224a2630fcc0289352a16713cc36c41c9a6e20722840c471097d08fe0f492ec839344dc11f9151229e448c03181c926b644549b388689e0b199c33e4f03835a039211fd371047e44da120c5df0bc200aa11fc23f229e1484877933d04810ae69a38868848308fc8a7806304824d6a0e4c1f100c604647828f030242049c859908101624d6c43088e90fb64e140168035006244c486783f3229606b4015849f0922052c2b281c905724bfa9c2c063010d4d6e31492e6a6a7128420e534f824e420401a80312262433c250914a847f44dc11f911500c245149a98061010e146499e90eea6774cec411534ba5d209069a58860847f44dc0f88631048208fc19e9327a69e43ba977c6250d41453631292e6a297013408c8121264e42ca120d14500c618c403f82412262117c01a8659010e181c3ee914d11d6215c9924241a28a07c431886090cb2452c9ad8240902f205c9b892eea70718cc32d5381903223a43ed8088a6ff018c973537d8e3617b219dc6bd071d0cde19b833b071d4dee2dd92cea5df44dc03185bb25dd205e9b88816a6f323ac45685cea6ef1814121865aa6eb07c411f5373a5b2020a9b8c26322454dbe43192e8a6db018c9a98082a6d707a403092ed8c564bb2045c66b0d250226044800101154d7e1f580350815205e40b935f22294d9e194889b10424d8240bd147102e44dc8a2851726cd205e8a3863303e244dc40b860500fe45149b5823f0482452c32c536b8a2e4d6c8a75337a66e1dec14292330d294cce999868ea6d31ae43bd86faa6cf45448a75365851a0e3a96cd2d910ad4d8e01a9324902f205c8a3536183d218b4112535791e2227c2d252df83d20c9c96f8088902f44dc8a2881726ae448a9afd355226d4d761598222a6af1cd403187410e8e02248a7914d0fc618c435c889b10424d5c88a872f26b70cf49acc51921dd4d5e0f4862d044a0c943974817a26e)) (q (ReplayFast.packedGroup 6 0x222a99ec0ad09024e9a968c47b0d1d4a4e2d390f3904e227a268d137024a13423f9c069229a0adc99e44d18fe6454c268819d0a3243ca3f9c11f08ba12f426880f70c6e01a408f84290c3e4b9c43287f300960fcc03a80a7033e067411e82af01f602ac9c69082a2770bbc18c48bb85ee4bd2268c11f085244dc89d9139276e4f940928649117621e426880a3228644dc0929139023e029c0cf819d21da14a425e92b5271a4e1456f93dd0a1912fe14685ec81ff154c2ad84be81fb03fc00280fca4af22e431f5163a5a24b9a8a0c7350e8e1d049499162a22715642b184baa1cf0adc35050ad8a0e1082835c61f0bea4d0a494c59b0395205e9c290ec81ef03dc40b90b490cf4f6c9d7481781ee067483542278bf602b401d82990186495c20440f7823e10a40ce881721ce4f3c08f8429033a205c87383ed044e116431692e91252218c433886b0ffe208c28c80f6902f047c89b93df033a089c21493b9222643b489c9141024a450c9c28755102d089e2149073044e4f4428c90ac844f444c839822727ca44e2113c429044d4cde31786050cb524a699b911e844f24a489d40f780ce07a40ce819f224a43c48688327028a00fc11380f70f854f9e89f93dd22854f9689d87492241222e29d888b080d4f8e1ea838ea7c317c431f514b80d6452a9efc0a7023d4506033914126de44e28a0d0b722421d1c3a0913f27be45022b9c5730a154f7e8a193dd09794506033936f22814ece9d993b092534ec44288928a7bb1ae43a892d6a7b722dc9ecd2c925d122663358898a74f03ec9d38406a5a34b4426653d782d2054a9eac5f30e8a19129d6c03b27594c0e2ff840a8b7b23ac40e85bd26054cbe266864308f64f5a98cc2b3044515562aa80faa62b012c304841ca1d30acc98c50e780d243a499790e6823f067408f9314a2331d24324411fa232047c09d93d4a7af17bc20e533fa5ce4cfc32453d5a26e04945a053d38a42456a87bd0f10a2e43da9e8d0e700ce43b4879824f26dd4f3e28c9116a78f0c9c15c53c583122c8288cd1372646047c0229137033e4b7c304841f223210729e1c26f00ea02a29cfc6310ea6448a88cc57b226e4b7c0ce93c3097a4e3428693c7270a456c2909138a1970624593508383e218dc9ba802b05ea054a839d119224e093c8884a478b7610222aac7f30f8d047e0ce9315033e44dc2aa9323033a4ad49c6850b273e41cc89c9133210643c486883ed00d200ec08f80ad0902051452393cea0e7067c8398519225e41fc9e290cca0e741cc87590cb278b12042788dcca73f11c4252539b89e22cf29c2c5190a3645022aac19d0aaa4c5685a906ba1561464858455580961554304841d083e0fcc0cf84bd0c5e13049e245558096067c2aa92b5271a165434c841b883a106c309850c925322dc324c6490b76191a2aac19f0aaa012c0ce9137097a24a498a8119014241ac28c912522a60994657506ba1e243cc874874904ca41aa98ac06907da04944928b3f262a14648a9908321a2187c0568145006e4e6c973531580d243cc9c788650fe601a483990f1015a145c07c90f921ee4c543ca8b449253067c876907f22424334032811f015a4e7c0a28037125202849c28cae9253249449493cf8f8e21e426653cd916e18fa911c60f26b131262839222982b3054624835518b9451639f9144a79718bc32e53bf833e14322aad3bf279618cc2aa53cba77e012c304841d083e0fcc0cf93c4a79316740e553c78c5e18243a98658a78b15ec25e938d08e21a64317850d0952166433586590d661b7437485ed0d2207cc1518371057d4f0e878843321d94f0677f8f010ac90d261e88348a77f4b7c89b53bd890210229ddc6050cb94ee6889824b22414ede9c29120a76b49149d753b3a5a64eba9d8c0670566188411153af8bea190a15cd2e905724d829d6c48125814cb63b086b90ebd42b685690b526de445a85bc06926dd42be99692e8a0d7187c32388b711764b2443c92e7099a01a423d906b0902120c8579393216d4e7e23d8481090644bc89e93938c1e10729c6c5530ab612ea9c2c26522754dbe974862d05664cb29b4c3250e654c6607d931904454b7e96f9139086a454a99bc069265f4ba431682b304964cb6435882304454466132824b22314c9e31b823ca6474c8c89c842b22654c8e21f8433225d4ad62a492b4a63717c4320400f8ff2003a981c8cf0d414b7e225843322754b563a493a0a56b153425d52978c1a4cda282d2310a09483e31c8728843f093410f51458c424c6a47ec43d264523c612892de91d718848a248df8be24e4a46ec62125a9235e310939e91a301849b748b38ede483a458c3f3275922be21c938c914f017498148a580c24e1244dc061264d170603585c091330fcc997451380de144a44bc1e7252d15063b28540912b1da495a41c1834607020ffc1e703fd07f60f381fc8407079c101440587d61012203c3eb080d10361f5840c8387068c0e141bf834606fa0dec1a30379089e0f48226844707a4111422183d208823c9c7670f251e3e3b3878e8d9f1d9436747778eca1dda3bcc7650ef11e463b387909127111499648538ea24da2405c853101520a645388289093229c45247cd90921f32419c84910651fd642487f48fcb21243f247d191361f423e5c89b0f95223644d888c90d3226c43448019136) (q (ReplayFast.packedGroup 6 0x17411291a1126a460ca16832703324432060d0c916b6419408d802f126a460c02e91f723b218b421d80c111f64ffa060d42d23ee2d6c83291d908761824323862f2192046c056802f00aa107423d865d048643b43ee87e90181511e0188447227d51160278216a8874ba48ec41fd860a07f2a16d0e116b641948d089352306094401890c900ba048404087db10a24c6431691d8a7f3185ca16520b84b218041868081101e080a49ad20b12694d761368218a64f2d6c9fc9064a4174c9c90190c90c8e18dc03d91a126ba4dd4136916124160c140cc90e0a8571af417d520b96b6419413180330242017404087dd24ee503c90487db2592080c2dd93ff282e482a9ffcb5b20ca01749ff535d96b6419499392032342098c03d90c90242191c31b805d200a400c192935d2856458430590cd04da00b447180810e6a1f849428360a8572d6c832805d006602043ee87db0fc249dc964928504060d842dd85ef0e6a19649ffc42928554d7699392032342191c0cc90e106120c1490491610c0e09b49ff88e2a64f43249ae8b5b20ca099c0908089068e22fc9935441868e0202a1fc0530c2a0c5c10c543d9106148aa1dc121259d50660909418a8732d6c0449064a86f17dc9e954358c2e015c2105433868e22fc32454318c3e10f401994258bee50a29fdc02f259d4e465ad9065085210c49fd865ca40f06641a150f18bee186c95a93d2a1db00bc02e93908c8f191c8fb477f80c24ce2323c77f068e22fca12920721e2480c30d93eb21da191a3bfd4250efe42949f58b5b20ca50be0938088a85b015c20f542ba5ce4762a14d29f0109509e9228408a6bb2d6c9ae9064a84b2d6c83290f126ba480a3bfd0f124062d6c832877f26bb11448fb516388f610223bfc77f23b13c0e45f834701111dfe90390f12406186c9f58b5b20ca018c781811925ce4b3c434802d006a22fc8e0916323d611943bf4f0396b64194031920721e2480c30d93eb1e0601448e085f527393c0e5ad906500c6481c9f58f032192453443588690fca22fc04384bd22c743c490193eb16b641940198035006245848e090e10c2e125c210850723ee22bc9044f0381622d6c8328063240e43c4901861b26ba00d401891c121c23c0c23d849723d604b48b154238c364e729aed0f124062d6c8328063240e186ca1050f196b641949ae812d23d6049c852941b238200d48ec90f1240e18940319421a7d64d32a0fc29b1019506e304845511614d765ad906523b24d7421d91f6a6bb481c8ec93eb26ba1fdc8c1535da836470490391d90c4a2d6c832935d27d640148018079283e458401992cea83f015c866541d80aa3122458c0511161506e90391d90c4a2d6c83293eb283300d496750cd84da433299cc627267150560d6813126194d769ae90c8a7e7021426688790fbd4d765ad906502424fac90393f3214a50540168003006600d48b091c10c1647dc9ae87db011210a422688b123d54d765ad906502420adc02e935ca82b4fcc8528b5b20ca0484903805d27d650543ed92c923b243c48a6540f860e503aa0bc6070eae19629f9cb5b20ca048490382b700ba4fac01780ad27e650565ad808120c9504e23d94118c061022a07c60104055036312940b88624b9a9dec60327795026312802f02524b3aa03c175063911ce2398670a80b0bbc1a15287a50e0d82a01c4f121a150069ec87daa1e32d6c83290f1086201448e053ff8eae482a9fecb5b20ca11348fb53fb8c1247029fcc44723ed4fde24084cca7eb21a497353f3a6ba1f6a9f8c07b21994fbe017811b27d14fb647d92e6a1e32d6c8328429086e10c487853e980ba4fa29f5d1a116b6098c83253e9a29a23ee47d8082a7cf10d432153e580ce4eda9efd3d923054f4e01c829525854f4601f830504054f3e9428364a77301ac1938224a76f02b408e90e8a76b10bc036906aa767185410c53a7808210bc101927b26214e1617783d106854d0e1d39238a67b182c10b532f849e4c6496992b8a64f47dc8768648a56b49dc45c8642a2830104301913f060a217c3e78202a27f13c4205513da7b6190a890c25b088a434287bd28706c943c68f591c10c1222c2876c749234143ae17a8342a1a3180c961924d081524d68ec893523ed4336319860b21634dd411e82192452085a855c61704312d6e8fb8b5b23b1420e0258457015141fe30b8216801f00fc1f58145001e4d425adc19d126b1464886488b8c424eca43bc62104aa088a256c06104aa4d5a253c4a70a9a12b23fbc62d00de0ad485747f196b614a45a9477f8c3e10d49738865259221e445b932e89a30af499341bba1ee14649e941b1a76a4eb208fc145031503de07b90b101ee42d40ce8519215503f636d85ec81ef44dc092819d033e047c04e80a301ee134413780750c6608f41578459085244dc07e83ed00d206c425e92b5271a142c49d893516a2420c055847901f612ec3f887ef0b2a21dc5ac84cd0a52100486890f1028a1f0a0d8d1330a3243aa07ec19d033e047c04e80a301ee1344137807508b244e489090ed219a44bc319823d26ea0abc2149137097a0aec07e874727ce450207ec4f1007e019499e907f028a3c0477f9385066e03f43f892530fee101c992840b02ba11fc89f85ef05fa44f43a986b90efe1bf207ec1b101f603f405581bb01ca038c23d83a1252a) (ReplayFast.packedGroup 6 0x9c4719812708624b3a9fac2431e763e94037862d07e63e1c21785f529424fd4037862d0356069c41088bf2762088c9f38e99055e3f04a54c137022d528631d827a92a306a40d581f100560fcc2eb94a11cde3e1c7d2803b12a23c3c10b824304d609b47198fe7024e1124a53c61f259d25460d2829512a15286a5089c8a94b096ca51d2b5112d528614b89e49393175c1f989c9053227924e4ce5d1cc239442fd8217048609ac1368e091cd600d422480630c3e4c8432149c7835206ac4e489c70055527e14b8e50a93b06ac0d492831cba00b40248e090892190ca4dc8bf068e526604380631cc122562be83ab1129525e0ba81a0968714d429b8b42a92b2d4429b8b60a92715b44128778a92307cc0f882bea91f0c5ca3b548d85160b12a45c6e30dea17b2a44c58b22c24a842d354878bba1744380516187824582a42c613283a107ca41c0dd037152060e0947f9006169a62cc58b0b1a3162a3ec22f068951ee1d88784a8bf1614a2f547982da0c7a9ffc37506e208ac9ff54778c2a086a163c22b04e50b0e163837d058551d61148344a8e705bc2855471a7560b02a37c3d90f4151b62b686ce8387164c1e38717038551ae1e385930f2111e623c80b6a8d30e745f442258c1a089434953458bba4d12a33c6bf09d1127e360849e838706243c99215038549be077926ea8cb184410a546386ea0dc41b9822905821e541a054618c2a18443c451618b164582a2fc3b124a915062b88540a8bb1bac3c2410388f2040c05b545b846a4c229fec58f27f951661de878ea8af0e6c36a877690f7138c296870909fa21ec3c7544d81a25132a29c285020e1ac4a295455850a514e1ec82c4a8a313441a2544f840a0c62a26c0c70055512e0828196a8930bbc18e54438c1e107aa1cc70703020d12472c8e50f1d20ee0ba850c900f20ec403542da4261e42a10c4e702a54ffe08282be91cf1f5c47353fd8e121e3a9f5c16d06394f7e3bd82a4a727081418d538980f200aa943c09104f9482647b88490b45480e298853ca3ef0f1c3c79215038147ae1c182a4a3b315bc3668776a38348fc3bb49018e9a1f5448048299052240a43fc87f09f146861e582c4a3071c5c3c751618e161e3a443c8871205443630a821491eb23d443a848aa1c301549c950a583021c1c1a1506584520afa802c60b0429312630193d296b7095c0a346558c16191e02482168a03095c9e944b7a81e0c1c94344b58c0e4e2a248c05d271106de9e8880f0111051e020940f249a4c92060c655092203043238b5b20ca401480184b7096a051c0168033006a00c48b091c121c2182c280841e828f051c32380c123b22d6c83284b323d610dc90193eb27f9051e32380c10caa47645ad9065096647ac21b84b5096e480c248814727d6401480187dd0fb6494c93b92c925d24b9c8c185bb03e201e4136916123424f4c019940f2586080c852920905220c1405890e1009a31248e0840908f603ac0db92310aca052c0154655a40612440a393eb01822d6c83284290caa0fcc8ec91f727be1f743ed927725924ba497391830b7614640f8807904da44348b091a127a600cc10190a5060a02c4028921f21c14ff60968084a7bf124432a845523d610a49f58b5b20ca4f1e0968088a57b18b4111465596b641948e080350922051c32b86550852480c9f580c10c8e400c25984b7096a47ac8ec812d010a4b3c3ee85bb0c5a494c93b84090816460c23d848109d609b48529161234202c49618203281e4f4414882fd24124384380804d257a06dc0755391a7a6049c96d520396b6480c832449196b64194248920380c64762248c49123b1127e0a482fa89232d6c8329203005a00d48e0803121c200bc852939122c2051c060864716b64014801827b00f202c41f981ef0056052c0b19435093e124425b8564a4072d6c8329203087a187c99a93eb16b6021c832539196b6419490191d9087a187c031803328414c9e019812725b650da981c6210bee190a0a3d30316b641940a391610066191c06084d1230601849f59349264e47629c5c62f0eae196a993d3c726072d6c83291d9087a480c323862f2721051e3238b5b20ca051c21491d9087a480c317860b0cb9051e0a391d8a19300d49c59324828f2d6c832814721c200c432380c109a2460c03093eb269524d627b9302828f191c49a8b5b20ca0304268918300c24fac8648147278e1f6c9938086a78f191c06084d127bd4c9e01a802f238242940589282926b030403b91d916b6419449a9203087a432632380c109a2460c88693eb278e468249ac647018213448c191d900ee443400893eb0c16086417e91a10a260c9c40f928506c21cd447144d180f2134210fc6210e924ae2060d1a101822d6c83290c900ba24d48c19327221a0c9c10f5327833250b2112c5e30e01030606093272381030611280c123ed229e3ed8851114d23ee3f28088844b24d48c18b5b20ca09448d040c1818242948648b5b20ca23ec901941b23d6048c9fe822491f72d6c83290c908a20484112d439126a460c5ad906521921f6c4288225114e480a112c7db2592030485289352306506c8f593fd28850306a168055126a460c8648b5b20ca030490182550c42089462492090be647dc228874321da45243224225926a460c5ad90650182480c31090c904aa10a487687db10a2)))) (q (q (ReplayFast.packedGroup 6 0x1dfc72847e39c6e012478944cf8bf600b414b92c3101a204446588c7099e39cc71b877f890a026c63e44cf8cce1a848a38cd285cb0b9402b804b1c250b9670f80491df50b8e04b82af053600b426789d705ca17f4961880d1022232c41782e3055e049c739866719a61a82267c097055e0a6c0d481ab2506133c0938e731392199c730862500c61a84973886911a5133e02981ab03524a0c157802d099e1dfc3f189c99cba10c4730477f835606a4941877f0109133e0d581a92506133a3bfc7dd0fbe494c41782e3053219fe72e8e4d0bf6511c73344cf80c639847d4829905c620b446291471ee50b9601685630ab215442af89d71ca2049c1718831068e52e204bc9c9012e3a74a54877f1c26049c1bb838905520a6c56b866713ae158c2a881ab034e52ec3ee87df118a20bc43c8cd505ca0b8c74083b9022e04e42549137090613342678c290cfe11342b694bf8b1a5202a5dc127005a158c2ac85510abe52e60408063278152a67098243295a099c11e86331e153a7604b89c91d3a090ca56825904b608f43198e2e9d3b17f43bf809706ee0e24154829b13922b5c33389d70356069c1008811118e20bc33e8cd509063a7471389cd1c193a763bf89c9024e275c2b1855909720ddc1c482a915ee04e4639c5630ab2130a4e6c139022d1dfe04b837707120aa414d89c915ae275c2a885590ac6157c459802d1ca238242fe82592586203442889cd0efe39524e6c6671ca217f40168259258649dc45c880d03ce005c00c8377070a31cc735863324d639644e68e5d07d6334c45586b50bda181c73a831b060e339a669c6251cc1273672c8e5103ce005c00c8377070a01543048e4d063217b418286b5139a334c45586230d3e39e43928cec98e7186c32184511ccd025e1bb838905520a6c4e48ad713ae025c7288c730486096c1228e6b1d3a3952639c5fd0096199c01692c31022231c33e94af27ea392c15b809b18e54fd60d581a72951025e2a885630536012c255837707120aa44e48ad70cce275c0d581a727ea025c2fe82011022231c41791470cfa52bc66a94a91d11335615b811d05c5025e02581ab034e3bec2428cd518fa0adc04b81171d014fd602593f529723bea9fac2430096096c12293f5090a3e0c74e8f26a7eb33541698095812a2bca56bc9d70ac615447398f1329762b5c71b804b09563e2c2428c7d04b609149fa4ad7a97639cc016812704b22b5c1008811102a1faca5f54c1890a31f2a5fc3471ce6049ca5f813909223a6aa5fd4c11ce552ee2fe8e73005a090c1008815068e2174a5d804b1c6e049ca5f54c19f8a120ca5e54bf848602040318fa8a97b030c0028080a97739cc0168f8b090a1024a5d809b1c6d52ee2188fa893930ddc1c482a90ac606a40d2855103564a0c25589c91f1639cc242829917494fd679f8feb1d3b18cc11e49c98aa2158c0d581a9250612ac14d804906ee0e2415486671d3a4fd472e8e090bf6272472a823d0c663984735843100c6099ca1149c9849a27229fac29927ea52e62428d0ea7eb0a6470f93f51e4e08f43198f8304ce32029fac2b5049a31ca74ec049035606a494182431d3a0a649fa8e1f024e52e479382b50c4e0184171882b044552e612181ab03524a0c1368f4b1f06186ca4e88df296f4524a17549d88a23df29fac29926a706942428ba49d3b090c3338049035606a49418e5d1c1217ec4e48e5504da39ac30d949c93930ad4313806112af4d4c111429b86ee0e2415481a906fe06ac14d93f503de07dc94194b100563a744ab8299139239cc72a82c1056a27fa4abc389034a0dfc7378ffb1f0e3e94a5b82c11e760ad44ab54b78c4a00ec121826b04da38cc7f38127086252d60318085293f45249d74e9d86ee0e241548e9ca7eb0ddc1c482a913ae3a760d481ab296d275e4eb949f1cdd275e14a82991e1d271e4e382b705663cfa4e3c5630ab215442af8e83056a3a724a8c1ab034e135c08b429b86ee0e24154856303520dfc2a881ab12a24fd414d82bf296a52e494194b10956271c72a8e4b1cba3984033936f085e10c473582711c11271e14c89d7138d52e61bf837707120aa44a8829b057e4fd42b181a90aa206aca5d82992972271c01583f30956275e4eb84851e4e0acc74454bb9caa392c72882b3052e271aa5cc37707120aa49fa829913c552d64a881a9035652d414c94b793ca52daa58c1a9035652c2a5ac24329710a6e9fa837707120aa44a885630aa212cc254829b048652d4a5cce55048a093c728933d1cd552d60d481ab0532275ca57848325063cbc1229136853712cc0d481ab296a0a644eb94af09060fcc9418f2f1f3200ac89b862d00de1764100841d101a10a414d54b5896606a40d594b51ca20a5c4eb94af07e652de4f1802aa96b12cc0d481ab03de4a0c01594af14c952ce96e8084a963085c0f785d7005527661dd83e093af06a40d589d713b200aaa57d4af090611fc72e54af9cca12147bb54ada95a091412c8e16a95b3bcc1268e12a95752ac12d824f1de552ae78582451e6d4fd61bb8389055206a40d593f5005639bc0f78f0f052a06944a753f586ee0e2415489511e7639bc2b1855107e612ac7c38fa5007618b403793f51e1e0a54301824513b24b0c240880d1f82214498c84b31d314fd679d8fa50c5a0fcc7c3803b0bae085c12193f51fce) (ReplayFast.packedGroup 6 0x25612c87dd24ee07f47af400585360ddc1c482a9012e001424185510096158c255867f05324d4c0258299005a0b943ef8f77295e04ac04a47df8bfa0a643ef85011e951f7e40887eb09663a24056811d017d120e1bb838905520a6c04b80050cfe0a6471584831d3a388c683848505ca387c2fe805519a649dc45c87df1c5e096c30f84390c851f7e23d85510abe4a743ef850c9a0f001404b829b06ee0e24154867f09063a747118e2b053200b468382e519a6343640887eb1a1a3dbe056811d0185341e2b1855107f210b42558d069d3b0a6c04b800506ee0e24154867f0906158c2a88f6f07f212142558e9c9edf10a41728e1f0bfa11547178e2304b6187c95a82009d3b0a6c04b800506ee0e24154867f05321dfa241c29906ee0e2415485630aa212a471384831a1d34362598e0c99a717f43f1c5011c3519fe01685630aa238240258049008e12ac72e89d71ca219fc73587e319a652bc7268e5d0aa2157c733850b09e23432669c62f08b6505c73d47e39c9a394472e83770aa20e142af8e75064214443f1467f8bf6096c44b927711723984217861f0c8500160028e61000a025c14d8e9d1c963b1c33f843b1ccd19fe016812100c602143ee925324ee19fc72885fd19a519fe0d481ab2506014c33f4ec784c6396274ec02d02863b1c73584b31cca10dc74e8243049a134472a4e9d80c6021496787dd0b7618b493b8e5509a209b4669c9d7258639420a1c12d09663992002c097053600b409380050286334c74e8ec709663a52763c0630be2099c21e861f28513a760318127005a3a747638f8300ae3c2c12c820128822052763c1270862089a74ec5f104ce10f430f929f21d9334e0168fa104ce334c3ee84b309223a2a669c5f10ac606a42ac85510abe06ac929927704024f049418f73090a11242044ad7868e20c2461d2dd21d9050e0a188c30286158c2a884a9000a0a6c1bb838905523e6414c807f1852341c56b84609853113c7d04ad780ae3bfc7d089d584b20b8ea1b8815068e50ba0a1c5630aa212a4002829905360ddc1c482a91a1e018c0938483295e3ef402b8267286244da002c127053600b40a185fd04b24f4c40a834705c6275412c85fd27a620541a388110fd6049c14c802d0102001406188c389063e62171c14304b217f49e98815068e025c14d802d05c64e44876806309663a2a171c2e304b217f49e98815068e049c01688c313ab018c04048c386ee0a641c482a91f5a07dc1bb8551070a157c7ce84471ee601541908eb10a1a0c342798ce285c709642fe93d3102a0d1c40887eb024e0a6401682e3297922ce4598f99089a3e72459c43708763ee2171c2590bfa00b41bb83890552120c1718055116610a422a939100c63e62459c48304b217f49e98815068e0a643ef8fb9285e10ec7cc47df88f64a743178705282e1bc46738f6f060a3b1a171c4850bfa18bc17194171f290b8e12c84292722018c7b94143824e0a6414d802d06ee0e241548563035215442af81ab02860b8c12187df2506014c305820b095622cc3bf84851e963c9c03080810fb6214411f8f910d721d4c2858700916715442b184ab034a2e942428f4b1f1a3ab41848ce68fbf01fc13944cf80aa143494e42e382860a6403f837707120aa417194ad19010b8e04b829b06ee0e241548563035215440d5928300a6182c80284ab05c60a647918f4b049a5302171c29906ee0e1413187de82870a6404b829b06ee0e241548563035215441c281ab05c6098c0a184cf2506014c305900509561f7e18e8c7d271612147ca44cf8c5e08f4157937509a2098c093829906ee0e1474094bb1e3e02b43ef84b5099e20bc18d8c8305be0d6463a414385c6025c3178127053201fc14d802d003215442af826d13aa3a040a188c3015a22cc3ee87e9018611ec2428efb00aa182422a8705253a4b8436e850c93ab098c09394bb0fbe12cc43c91371dfe120c21b84cc91870b8c04b862f024e0a6403f829b005a3a040a180ad11661f743f480c3090a3bec38284cf0d5249aa459c263005a1242267c73504c6049c14c802d064a52ec3ee87e10fd24a1406184851df60154752836106123c7c3ab8f1685c70b8c1368ef685c7025c09381a90356134477b9283253610a47428f4b044f1214113414386ee0e2415485630aa212a40a1913709062bca04bc2e3099e098c72c8f630aa2158c14d85590abe22cc1c4837f012e0b0417184cf04b2099c1318ad709560b14016801700320ddc1548127118627542428f7293ab0a640838af29187230c7c185fb228e121421888c99192217420448c38c4a0fb414c86670c663bdc7a5860b0bf6451c24285ed1186275435a88aa95af015c77b44cf85c60a6c56b84cf07f20b944e4c2571c35133e56b8e090536025c17184cf0cce0abc4e48e1e95af0a6c02582e3099e2b5c17282571e952b5e1c48097053601244eb85510ac6012c255866705c60abc1bb82a90ab2157c56b8e51228e230c46586a10c4a4f0256bc2570efe121472c47e389ee0c34671477f834a2e92267c7e304ae3d8a171c097053600b417184cf05ca0a5c2fe92c3101a232c3bf8e3700963e2a3bfc2af0cce1a843128e2300963dca267c37707120aa415785630aa20fe425584cf0fc6199c3bf8e091393451c46188cb25de388a3bfc5510ac60fe4255804913ae)) (q (ReplayFast.packedGroup 6 0x205442e840905c6388a10ac0050cd6275442984830c0a022c348847b296a08546838243125638247098e1f052a312401c8d0c925700144298143125552e6019802f1ca124ae00286050116134c4954d078c5e341a495c0050cd618140458691296a07c431783770aa20e142af865929721e143aa86c50bda12cc26b9433125552e634886db14a217b210ac62f04da0852a5ac62f06ee15641bf8551268e134c32c87a50f0a1d4c3cf537f84b23122241c00513aa214c04b8e6b1c5e3e0c0178127293a120c785860324b24dfc9c8525988623e82241ce2f090649649bfc0631f414966308808b08f652744298f83010a1f7492984090b764b3c7d0421583de0ddc1c294b1042a0064029948b0639275604b838906ee0a8c4ea92591cd6527424181ab03524a0c7c183eb024e00bca5a8fa100c64dfc04282af0fb612cc3f793a51d2952d67e88ff30a2e3e82a4ec2631eb54dfe0178063010a1f6c3f792c90fba12cc74a92cf25d202b407c85c71e6e1f0c97e81851dbd49664ea837707120a8c241937f24b2399c7ce8fdf005e049c31492cf273b098c7ab537f8c5e2754002866b06ee0e241518611090607bc2ac837f0aa249649ce937f0f3e4d1c94d84d30d1e1e1436d86eb0bda00649ae537f8abe18bc0d581a906ee0e241519283000a18440f7866b0aa20e143ab85090d8a17b49bf934709664a6ca1984db09b224cca23c529125d4dfe00c862f000a0ddc1c482a30c2219ac3d2868f26fe48cc683539d8abe156431781ab03524a0c308866b034a0dfc2a88385034e196c32c826d040e08141a084d3032e1a3c9a3879f0ef614240bf81a0a68f0e241bf86b309660afa92cc62f13aa00141bb8389054618440d581a903de496432d8659040e00ac25984db286624ea92cc62f000a19ac1bb83890546184424181ab03524a0c0f78563034a0dfc2a881a70eaa1d4c1f387850d1e4d1c015937f2466197492c84df03c94dfe0d282190cae257a9a3c62f040e341a4eac097000a0ddc1c482a309063824717862f0c22275470b826d0cb63d9c878c7551c893d9e7158f671c4527564ea8e229ecf145c71f49d58c5a38ac28b8e3f1ece3912241c1ab03524a0c0a18e231c3e0b8e2168e2a8287050c21884471f39050e7b9843b1ef9025e04b814308a210f47ce4143812e388c21c8e2a817f1124a4e4097812e4d1c17189d5028606ac0d4928304ce50bc1a388bf1fb240a47be4097a68e025c4ea8143024e00bc0d581a92506001430882670cd6120c7b985f509663a2c05690ed0fba494c3f4840908f61a4c14880be89074d1c4ea8143024e511a0a1c1ab03524a0c72e8483028639ca241c1ab03524a0c72e82670c3640a445b8e6125924dfa0a1c0351cc2050c24148538c1e214a0a1c143286527569a3826705c6275409390f128623c1a4eac2671ca217dc730861f00c64e7204bc2e31cce4d1c04b934713aa0b8c7835327857a3bca878c2670c76158c2ac85510abe4f0499390f100c201747d48f2b1d1609f426854af9ee650c477d4097805e526c13381a903564a0c04b94a9a94e3dca04bc02f012e3e6430f94b4812f025c9d6549f8bc61a5aa4dc12d024e3992a23c02f090550c60319430a86704840938e4aa68f0b8c715522b8ac6156425c48eb80de23aa808c0ad023a1fca7b3c66b0c6a1e5425986b31c1a0abc056811d00d24d1a78fc25b286d0b8e002838903520ddc0d5944705c6382470f860f25060a8c709825b286e43c493b8e37117219ac78f87431c7639143bd86909e3f06ac0d492831c26096c32442e384ce0b8c7b38f1f1cb93d9e13381a903564a0c7b38e510066526c3244f6784ce3c7ea19942e90a7125404542e3800a0e240d4837703561d243a1873d1e964a0c151885305c63d9a429c2671cf23c6c99380631f610b8e0d581a925060fcc13382e310a639ec78f932721e2018480842e3835606a49418267245639ec1718f1ea4571dec30783f3035206ac34885d30bce48aaa23d4470e92386c133949e9e8752a431b86351e8552a680686391e7d527e00294470e9252bc39e87430fba494ca4f861f006a17d4205942989d650a2a23d4a904ce50cca549447295f099c01a8e59024e02140318f4ea953386ca23c5f50352069413294a90c8a4e8445c88bf24a649dc1a394471c12383c01d8c4908164c9470984eb1c76014c18b817ea953187c1328649117e0d1c7119447806a50bca4c50118c1a1ae442990111e8e510633592e0a8533ec47da88531f594e2e30792eea6a7187439e8644a60f06a40d585e9260d4bbe24a841ca53f018c12e8086a24313640f24e9d84a2021a120c1a903560902683c4d30cb90a6e2b185590c5e12e204bc85f0fca50ba04ac6e90a19001614d802d06ee0e2415485630aa20014737809509563e1c04b8e330092011c4eb8f0f1d7a341c04c8e9d1f82116c7f38fd509e2448274ec12b09022bca683cfa5034a2e8c669c42d1fa9025e002837707120aa414d80951f0e39bc0168127012e3f9c7d284490907099ca5340979f0e19fc24180968cff098c7af40979f0e19fc787860b012e1f6c3f092c9250a3e949748f3b04da18cc10a937505fa3d7c3efc32506c21cd432d467f84b2312440a8347285e120e2188fa4812b39bc0168057009601544eb8f0f1c663af412c8095012f3f54a17843b1f49) (q (ReplayFast.packedGroup 6 0x93413185630ab212e425d84d11e45291e04a949b012e2f8c03181ab03524a0c0178e9f1f224ba49738a471e4d3e460d581a91d6b4a0c73a4e9f80c64dca73ac45f2535020e04a8005012e2f8c14a80831d6a3bda041c0830fb64b24428829505220254002809717c618141318e751d3e502475a8f130cd643bc7a3c691258e08549748ef2842b0fcc31781a906ee15441c2855f035607c4970802b0822085432c4eb58522158c0d485590aa206ac94184a51d4343bc25c4e9f852a0a442b181a9034a15440d58eff250612948778fa926723cac1368b909ceb098c04a809717c6158c0d485510356018c0308f2b1dfe4a0c13684a51c6f117c6554083812a526c04180631e9e098c0444083805e0254a4d808297c739ac7178fbd1f42526c73a84370ac606a40d28551035638dc7859283094a11845f14e3780c610dc0178e369ceb018c21b802f035206ac2408f8325063c2c71bc259168b4dec9c8417d888605f49bf4b3f8b720f9c0f24ad78b2647da4eac4a50d25206604292dd26710b8e03088192671085636d86c50eaa1e120bed24d2779025604b80951c5e39ac093802f042a3fac0d481ab1f4218940be8feb1f4218947178127005e3e0c218806327d905f69418f0b04b23f4421d92ce812b0854002838903520ddc1bf81ab0c0a025415181ef250605f47048e371c3e2b5c7118b3f040e09b40158e1705820ad4171901113ea27547064b3f8cb638ac28b90f11c7d2b5e3188f6682fb05f410a8c7292a3395479f8f2b20223a0a0bec1ab03520ddc1c4809505464a0c0a1817c925739747308e6726c6145c73a87531cf1120e01780351cb905f60d58377071202541518291000a181410a81a506fe069c09c8117055e0b04319929b04da136432d81e507ba0f9c3aa817d0906098c9ce87b39e9e145c7b54483824e50bc56b82de82fb398473385171cf102560028605042a0e241bf809502fa120c26987b3024e50cc72e8e7312a200d473082c100c610c4312863325ce197443582430fca52623d9c215000a02540be848309a618141c4837f12560b0416286330cba196411487b30272050c91b8b2e8f6703bc1bb837f034e0f9c3d987ad0272050c5908ac9167e2d142c6871723ed24ae10a848312a231ca429c24d04c63c8a3f1cb07166a1c161668af68c4f499434844838906001404a817d0c4e090c3f18cea8c4f00142e9855106ee120c3c281ab0352181434985e50bce00ac01685db012a05f410a8389034a0dfc382885300a60b0449586590f5e189c4e38bb6925710a44ea9433125534967d6900b229a3a7a495c0890fba494c6928e5d125639d2692cd2512563e2c7b993ef1d1134967d6900b27de3a7a495c93526c63ad2382c005090606ac0d486050d2617942f3802b005a02540be8705085224ac7288efb1e0e3c5ca1792d926c524ae4958d248e0b0ddc2418005012a06ac0d486050d2617942f3802b0ba615443c285db02fa08541c4837f0cba196413987550f5e189c16287049a4b341c04487dd24ee503c7c68c491ce924ae0938e5d1cb239d40a38e66890700142e98377034a0dfc0d3877b090624ac09c83e72241343631292ce9a0f33ac72c8f4f1e963bdc0318603272133ae12c8ce984c63bda4eac1ab034e136c08b492b800a181434985db012a05f410a838906fe0b144958243049a098c11e8f2292570e2410a837f058a001430286930bb624ac11e89c7191924ae10a837f0ab200142e9877b0f424e7c1c4821506fe0b1400285d3035606a430286930bca179c01585db012a0e140d3892a939b39e47c8937f1e3524ae382834104e6065c02981a08e0b0dfc1c2885324d6481c02c4483800a174c3bd81ab0352181434985e50bce00ac01685db012a05f410a838906ee0dfc1c2865d0cb2090c3a983e70906214c02c8627058a481c9354627828604e491b8da48907001404a817d042a0e241bf81ab034e0b044e694330c4e403479f8e9b0c56120a313d4331e8e189c750848380ba226c2418821015a0d1c7338e5d088e0212241c05d21d1025630285510abe125422a90e108321a4c2e985db012a1c120bec2151c6e3824002838906fe120c2e9817d1c2e0b0431389511c1a02b408e806721d219961258e1a82fb085400286051c12120c2e986910cca176c0d581a90bce1794015892b1c3e2754269865d035606a400286050d22179c2f2802b0bc609b402c8e450eae4a5c0be86fc93ab11ec01d823d12a209b47068e131c3602b408e82950c06140495f80c29257387c71b892b08f6388c31289d504da1f8a4eace1b1c7617fc01d83eb06ee0e14709831b03ce0a54183850119d6203440a88ab10ba1b24206492b9c3e38ec2ff8e3707120ddc1bf8551070a157c70b82c1056a254470680671256014c7078511063a275470d492b9c2e384ca5693d324424ce2241ce1f1c6e18141c4837f0906214c160860510a6385c15a8e450ef6386c0f78e1f0aa2157c71d87e31256014c1058e0f0a22275627b83091a4924ae0d481ab13fe00aa3f1c377070a40143f194b090a70ddc1c2863304da196c80294b10dd61f8e029831c890738dc70989c90c0a384c241847b0d261994301829503ce0fac624880d1c8a1f8c45586251c451f8e70d8e1306ee0e143bd8e3b06361adc1838e3f0eaa33a43a38e2a8907180c3f186030076) (ReplayFast.packedGroup 6 0x13c45a84b45885a3f4204cc9a71f06020c0d285510abe02645a2819f1fa2142c75c8be389e22e4a04cc38906fe0b1404c4b45934e025c0418005071206a41bb8385035604dc5a2802b0152175c2f284d30d1e1a4c15182191fee1dec0cf831c968b020c4d380491e16095c7ad4099812e020c2b185590131269e04b8083000a158c1c4855906fe181422d865d0c5e18cc411c2c101334fd426140978106025c91589a701323ef41378b448133020c04b81f10536269c7bb8e65245606a40d58be309a23a3c08e8099009200ac7cc842f104609947a94823922a028c4d94099934e399404b922b17c61344747811d010607c414d8f77000a19ac2b18551094a0e241bb81a50abe0a8c411913704b6104463e8047013231ec1fd869318fe18342884be38106025c0f8829b000a48ac33585630aa212941c481a906ee06ac13582a3013600ac2eb8692934f020c04b81f10536269c5f1824304de09ac71b4e75813600aa71bce371f063c2c7d0848100760a5430192c3085649342044e378ac615642a8855f1c6e39d49d681b110be187c3e78f1f278139d67b98efb0c3e3c7c2fb92b49c6f10d42208f7297c7025c5a2922a9747134425d49a7812e48ac4d38b4589a2444a4d3c083012e07c414d8e5d048609bc1358e6b1cb2394404d80410bea11040d481a51cc2187c9f388b924a649dc2058203257613ac17e817f1c9924b602494b09047399414a9136813f24b472e4097813e0ddc1c488230546025c4d38e61155e04ac57b4aaf8ac615642a8855f1cc20a549e049f79d2a0acc79b49d59de60acc74048679de652ac9d88f0a853706a40d583f3009600aa09ac7a50f09027e2b18559097627541bb838910460a8c04b8083000a219c095922b05362d1404f843508563e0a04fd4ab025606944fb8099026a2aba04cc09f01322a8a4fbc1a9035627da5a2c1a90356012c4fbc02b025604d449b429b800a0ddc1c488230546020c0d481ab0c0a0a6c87792c700961164015865d13b7028449b4867835206ac72a8e51048a219c963804b0056276c7358459149e10cc73349db848a10d49ed930290cf06a40d588671cba183c025802b0bce1a4a433c62d08561fdc73990ef10ce39aa4eac5e506ee0e2441182a3000a175c2b1855107e62752496c2951df5208e2b185590976025c0d581a92506158c2a884a503de020c024802b125a276c72e8e55085604d4316806f0356069c08b82af25ce21ac4118223049639624edc1ab035207bc024802b025604d449d492d810639847b9812b090224b409a8f2b07120dfc15f8e8b056627da04bcf991e5e399404180050ac60e241bb85590356069c037862d012e046408e8e8f022e12e435782af0cd6276c1519137048a088c40d882124ee21a4a1b8c4927a64ba47de8f770bde180421486590096510c34886e91f91276e316806f035206ac94180491eee276c111882110d24ba4214842f015209c47de49db84963d4a04bc097134f020c2b18559026a12ea208c1a9035626944d3802a842b0a8c34940979e5e020c0d481ab034e025c08b82af042a07bc024893b00550856316806f1cca020c1c481a906ee06ac1519137052a091448b8919044600ac40d804b24ee31247bb40979e5e3994041838903520ddc1bf81ab057e3a3c159891d123600ac02482a3226e0a545744095860e31d2041c0950106389c7cc806313b6526c732809717c6158c2ac84b9097608549b68f2f09a210441218b45226d085604a80831166389a041c005012e02545f18563071206a41bb85590356020c23d82152936276c25c84bb21de0a8c941814308222e8c2408f7319d34db47934ba39cc24db472a49db835206aca5c928309050856041847b012e02545f180050ac60e240d483770ab206ac70484811c3e4a0c1518ea08107001404b809517c618142b181a90ab215440d580831c12388c10a8e132506129470f803b085648ac335868f097639143bd8e3b0bfe102442a92c925d2385c208c26d09a1085604189c906ee0e240fb82a30106382414a8005012e02545f18605035206ac2088e0f245619ac8778691258e08541f98055005609cc4d24411812a158c2ac84b906ee0e240fb82a31c120a540028097012a2f8c3028563035206ac335862f21de1a44963821507e605f495984111c5600ac4ed84f3148f39143bd8e3a82fb09cc32e4083812a22cc04a949b012e2f8c0d481ab010639840be824d04b2395475a8e5082fb018c0d481ab02fa394494184831cba1dfe04287dd24a64dec204417d80c600cc9f94083812e02545f180050ac60e241bb8551005e291c0fb825902fa0a8c04184a51ee643bca048f8a8107020c5238377071207dc151877f07e60ddc1c481f705460254a4d8005012e2f8c30281a903562e8c01581f10bce1a446748259005e3cac7da80610ef64e443008fac97470ddc1c481f7054606942088ba299d3096401780631689291e04a809717c600142b1838906ee15642a8855f148e0a8c9e08ce900c600bca4d86052812021478987db0cd643bc9648f46948f00bc04a949b000a025c5f18563035215440d59283094a291c7b98e37048609b47958f4f00c2101e04287dd0fb6494c4288409080e08fc2ff94289c6f06ac0d492831c6e06ac0d49283049a39d47954a47812a00bca4d8063148e21ac3f280850486))))) (q (q (q (ReplayFast.packedGroup 6 0x99c7f38cd31f0e124400881291f82506c121838906ee0aa412c933d1e1d334e2488e5d00ea38cc33f84911cba01d4719803500f23a640908fa519a6016c008838906ee06940d580850fba494c93b8e750b76187c2048fe708f64a6c78782a5258603ac4eb4e75892239747d280791d32334c03a94191c65397666984911ca238cc01a8e559e7638cc7d28fd5049a016c31685191dc601dc74c81212966226a728c4911c9b01cc7d28ee31c9714647ea4cd399a63e92248c00502523f0409f84911f4930a6028849725ed12462488fe702523f0466a84971f0e10bc0948fc119aa125c7c3847b09223f9c6148e331faa067471bc5191dc530a62fa861f006a30a42044cd587120ddc0d281ab01ca03a402782a49853018c42a8af1a592502a248c1291f8200142488e3315e230a2248c49102523f04002941b1f0e3e94218867f195d12460948fc1000a506c7c380350486335475e8e371e1e180c7af93d1101a2054964834709223a642598fa51ff6018ca064e37848604a47e0941b1f0e00d471b4cd5848604a47e0941b1f0e00d41c48377009a33541528e3784da3cec0308fa508624d2a66ac1a50356038c26b80ea90af215ca084c29827a2f8e02280a895e30e241bb81a5035609c404182a5027a0114071412997c604a47378af1098a0e241bb82a5027630a25f1ccd51d3238cc02e812315e23c3c019825917c602143ee87db1ebe49dc964940f1ffe3e94967914d0c523fec80193dd200d3826301804125b64b0a66acaf1025239bc262838906ee0a940988c298ac606942a881ab01d2038c02884a295e304a473784c50ac606a42a881ab009e2bc479d8cd51c124a0c7c384a325ee3e9408c8c29025e38cc01a936c9c1313142b18559097601c47198af11e763e9466a812d049a4d5266acfa508663f52578c4c50ac615645788079097531f6134808895e313142b18559097604a473781ab009e13142a8856303524a0c251882382624bda094c0b918fa3a6466a8af11c6604a463e8e99098a02e40028061043a01dc4114cd59e7601e40414af198fa3a6405c8af098fb03bc614c4c522252f8e2268fd4968b164c0e04af180e200124fac4371851274e7d48ee70a323f624e8c1890e2e3bb24d3d21907c1249e0d281a703c923ae1ee81e4905702248a488de90473cec7718fa51ebe3f04316843711e1199615a8d2c8133020c04c8e0d042b01dc7088e230a3238aa04cc0991c45027e19f824b064e322204cce2b0106027c70b807b0131027e33280830c5a3824056809700b643a204bc097013e04740908e08813f020c04f8e4b00ee398472785191ccd027e04b81271c1a025c0938e2b024e025c0418e2300ee049c04b80998a32384204bc08300e601c404c80970a32398408e8e8a8133393c08e8e7e812f399c08e8e908107025c041809f000a0b940538098813f0014041809705ca02641bb8389013e0a8c1038241041207bc98382150d0a17b41388822813f0014041809705ca02640d481ab013e07bc02482710056208e0d2841112bd027e0028083012e0b9404c81a9035623ac411809f0282245c48c8e749047208c01d8083012e0014172809911d6090c10a8927134e11ec624829510221fac7b7882a934f158c2ac85510abe3c1c21693c0924f06a42af81ab0282249c5788047013e0a5492f8ea527363c1a475c823000a020c04b82e5013206a40d5811d11d6269c14a89d113a639d24d3c38903520dfc0d58e8127ea12cc16081f10136294401548eb90460474415c083012e0014172809911d63a44744819d033e20aa475c38906fe4fd425982c104de1042415c0050106025c172855f042a497c2168eb109e210440028083012e0b9404c837f070a09bc19f8ed7155e3d3c795832719e1208e0028083012e0b9404c8e5d1ca2399c411842d1cc1208e7338e5d0486067c72c91411c99085604b800501060854172809b013110464118411085e11147ce48239ee63e0c21c8f7c88232d147d04215835206ac10a85d70bb200aa10ac0050106025c1728099071206a41bb81ab082200ac2f2882304e20852411c1ab0352104401585e5000a1a4c47581ab0352104401580050106025c17280990486158c1c483770ab20dfc14882a304d6269c4158f731e4e187c037882305ca3c9c25993b71d11269e79b8fa10c5a01bc4d384b3276e3a524d3c563071215641bf882290570e241bf89a705824fd44e389f5085e3cac7458fa9276220ac66a49a78966269c2178f2b1d1618849f249a7834a257a475c1ab0352104401585e5000a020c04b82e501320e241bb8e5d1cc21a4c151826b04e239547358e590c4201bc21785f511d639cc2598e671c961d249974411800a0e241bb81ef0bce0852172c60f0096115c9774099934e02640f781f1295606944a5409998fa0ddc1c4808308220124151809905ca011c0d28be31c9a0a545c24be38abe1544023850b00922f8c04f82951cce1114278809d19592f8e0d28b8485cb011c024807f034a15442af82e51d4a3c1c2858be298fb020c20880490132099412d8ef68823026404181a9035600ac4e08265033a0a6e7688f4f0a323d5a04cc08308220a6c04c4411934e39ac1c4837703de005c0f882a31e1652ac14a84108133269c7c180991cd6020c04b84b31d2a04742a8855f0282067c7e8850b1d72) (ReplayFast.packedGroup 6 0x8bc03b805b012e1884227802f1c9e23c472c444f8106016c04b817f010a1f6c4288877056a020c03b89d2845f020c02d80971cd63cdc7f5802f103103e606184b30106030c03c8097045e03e47d08e6b1e6e00bc9b640f9845e025c0bf938102fe030c117844f000a19ac041807700b6007c010809706ee15444fa861f259e4b9c241802f10ca183c73280f910f218d471b92a725a213324fac17f018608bc2278005010601dc03c8f2b1dae4c5c7d886351c6e3ed2227c083020a025c03f8465168108be4fa8fbd087a3e6207cce4f0a4239e2061c08300b6008404b817f000a2abc3088c4f1f423a2c73080ad005e113c87687dd0fb61fa442887ef27623cac03d8ed701f203ec15782b71f5219ac31b92e1018608bc33585630ab24d1425d8e510d1e135c26993c49ca319ac00f802106ee1544726ce4b1c6e4a9a725c55906fe0e142af86c50ef61e7a061c0050c22020c010866b25c218dc00f8011012e0e142af8219042e08ec14880c3268a11ec392868f29161b12227c44f1f3210a42248ac91ee5313e041805b012e05fc627843d0c3e4fec30f843d266a31f472c4ceb8bea1022627c08300b6025c0bf8e6b1d2a00bc67580850fb621446278edf00f63cdc316889a989f001474a8e6b010633ac8088feb0cd6025c02d817f005e02143ed87ef015a2abc308801f004201fc1bb85510302148403e8ff30c6e4b8462782af1c6e4a9c33585630ab21acc34784bb09a61c9426b93c501f138de33592f0989f33ac02d817f005e02143ed87ef27492abe041805b012e05fca5c8e33010a1f7493b8c4f1f422abc44b8efe989f313c04b817f297238cca53808300fe09dc119807b012e016c0bf94b9000a38cc04287dd24ee007c7858e6b1d2a3b7c6249391202214847c186011fd63fcc44cc8991fdd38ce6758fa108a23e72675c43d08763f42669ce81229a3c4a627c17f034a2e52590d25d0ef12b2624a927890a73cbc1598e8e82ff0014564885302fe090c04c8e2f0536096c7094ac990a62726133949c90a705fc121856306ee15642a8860513920a6c0418099159218c44298079164219ac99b93bb0eaa1d4c3c2868f184f134c25d4b218486272414d817f01322c841318f62964305fc12189c9053602644298c37184e2c8261bc2631e9d309e214929a964318940bf824313920a6c04c8ec7005e020c02d809727d92b26564817f0486272414d8099010601ec4294ac995922724121829b02fe0264319885295e30e241bf8079058a08ea564c2430c0a272414d808300220864010817f013207bc1c4837f070a157c1a1937710a601e411d82c50cd617b436f86c48537013c14d49c982fe33ac4e48e12925b0fcc78381f10ac606a42ac85510abe06ac02a802b278201ec28c8ec885371844150821682ff067414d892d15e22b2403a82430106095c0bf8ec895e301d412185630ab215442af808304ae05fc9e04ac980ea090c28c808304ae05fc783492d925a092c4ebcf330a323caa496c24b1d99230e09d808d010519fe00880450105171e22e80a88923127497b4183825e020a0bfc2a1125904a62b1855900e212ea002c1291f82060c0028f0f0b8e38cc22d8fe702fe097c7af417f830604a47e085c71c663e9422d8fe71faa12447c380051e1e180c214817f24a622e498887491ebd05fe0c181291f82171c7198fa508b63f9c7ea84911f0e00147878603008210a40d481a5081644fc2758ebd008e05fc17e8f5f0e924e9a2e3cfd50b8e3b8c28c8fa48b8f19fc7d2806309223e1c0028f0f0c0601040c1842903323af489f92d926ad00162e38011009e00122e3c4911f0e060c21481291f82171c7f3845b1c663e9401a80631186275ca1f824304da2b2404349d782523f040c185c71fce116c7198fa500c610a475e89d7048609b49ab8ac9a8023cea4ebc5c71fce3f547d288c313ae182c28b91512005275e3a989258a2e0302461c5c71fce060c0948fc11faa3e9422d8e33085212447c38fff26c6145c801885f0fca018c01a8f5f1d3a021c79d82430a3224922e3c5c71c663f547d288c3033638da461c5c71c663f544618fff0e8612447c38fa50c3e07bc0d48377070a06ac75e93a10486146477180730056175c18e82189187060c2e38e331f4a187c7ea84911f0e3d7c3a488c31d7a4e8412182530a2e146479d9003124b49b477148c3814e50fa2e3cfa504ce187c03184911f0e00d40c184292692018c2488af11f0d12460948fc1092239bc09f8c28892304a47e0818308ae38cc22a8fe704ce04a47e0818308ae38cc0178fa500c611547f3861f08524d320c1c1830922230c77180730b8d230e7258fa48b8f3e94719843b1fa9060e6698f87092200440948fc107120ddc0d38e4d1ca238cc461807900f63a647d28ee30306046409f82a91cde00bc87680ad0fba249411585c7186e309c16681df189d249663d907f13ad171e1f6805b030a1f0c2e392ce830712444618fa507da01ec77180791d3239447198e4d19a63e1c02d81291f82069c6148e6f005e046c87680ad1592249456e87dd045e1f0c0c18b20918739447198cd31f0e12440948fc111863a6409c8c291cde00bc72a48c39e7639447198e4d19a63e1c0948fc11f4a18b44618c291cde00bc08d92ce918704a47e0813f1cde230c44d4e4d892239747268e329cbb)) (q (ReplayFast.packedGroup 6 0x4af247dc097010601e49b692cf0c4a3cfa453c01f004218141c4837f0cd618bc2f6865d0cb2229c35981b7096623c611582be914f15641bf83850abe1c6c3cf94170d8906de2b18559036e1aca432c1310975218e204924d25851fce2b185591c6e06de08984ba82fb11549c540d188f62192001c0110106013c0268051005a05fc00180d102fa06dc03188630fe6229c04380bf0fb64b2466948a79f163a2409093e88fe70044041804d005a3b043f98d0c90c73d8c7428625287502fe05f931f102906de7b98eb11dfe3a2c7a78603024206da0bec005000603440088083009e0134028802d02fe158c0d28559026212e424e80e9052205f403180870fba1f6c93b92c925ce16ec31292c31e2505f67b98eb11dfe500c7ce40d18022020c028814280070044041805102860014000817d0c6615642b180110106226c15e86050976127404580d111e20a44027804d00a200b40bf89d30fba49dc0018ead1df607f47a54003800a00040be86330ab2158c008808311360af400c86050976127404580d111e20a4434d804f009a0144016817f0006048443187f2800705fc0018e091dfd000e0bf8005010a4b3c3ee85bb0c52494c93b92c31df6000c752417d82fa0044041804f00a200b4002800102fe0e240d2837f1e4e3bcc79580630862229c31788fb11363cbc15f8107025a021470487dd0522494ca0980e8914f004404180511e4e3cac218802d1e7e229c312943b1d0505f6008808300a200040bf8005043a01840a1817d11f6229c4e389d30fb6214499c82230c5a3ea24e9c02d010d23ee00880830cd618bc9a386b1113505f6008808300a2050c10e804f000a0004302807f02fe23ec22f862f02f924b631690ae91f708740168011114e23ec74587f71d3523ee0308121010a1f6c42892c926724ba47d448a787120dfc16080830356069c9158133022d226e00b80190c0a0ddc2a8866b0bda1acc72680c38d1e037c34840bf8c064f42000c005018600042149131017e00040618005085244c492c8f82913304fc248487783de013c01540018002030c43b8f83006a05fc00281a503563e84031889b1e160a8402780eb113211ec3bf489b80c621dc7c1803502fe00140d286031136013475c88a7023204b40908fbd1d2a127425980e91fd60a44312941f2585229e3018063006a05fc04287dd24a644fc7e8489b90ee3e0c301803502fe00140d281ab1132021470487dd0522494c8b180ea9133046409684911f7921de0bf8005035206940d583f300a2128489880eb25ee0a4415081191e1600cc43b8f3703e200ac7d0805b00f201ec0428e951dbe1f743ed927725924b0c8a685210c023fac7f98f43113121de019811900fe018404287dd0fb649dc42892c30b76226c74a813308c9218e74094031d211fce0908e7c800724d4001444f91f6217a001cf131e363c5c33586b90c1a4b82000c0c300fe05fc0028003089e00040168035006600c440c861f0fe613140968863094252bc75682a1291e3e347a58867a6824f52431c1a5035603ac15089d31df51fce0bf8005034a06ac07c87f301d60a8477d8ea50c1e10842838f07125a3c5c43392d3115d113e03f817f000a06940d58863114e21dc08c80e50922038c62782910542217c22781c890ef229c4318877155d313e23d8ceb01f12abe0bf8005034a06ac7cc849d092204cc0758e8b05220a8402e8eff010a203c44b48a790c605fc09688a70fba021402d806313eb017447881311d15229e096817f000a158c0d285590aa2157c0d5925324ee27d445392c108f603ac14882a1112e21dc9e049f5898a01fc00289d388ca44c2453c17f2951218e002866b02fe0044028804f13a6229c23d80d310c6494c6758f7301f23bec096943093a7013c008807f02fe158c2ac85510abe0a44068886324ee225c9e08877024204b474084b30391218e47887dd10c60214090812d271e3a2c2598f9891e306ac0d3806300c201747958e8b057a045a453c04f009a01440bf81a501d2046445387dd0111229e0bf800524ee229c7568efb0bee080c349830d0c1a3e32453d253000a21dc75889351f5a1834349444f8f9e225a001c0c3000604640bf8005034a04b422780630c3e229c7e2849d092203a4016804f05223c4ca0f8896914f187c0bf8005034a229c07c92f701d200b4028804f05223bec2fb94a2914f187c031817f268240a2227c17f000a06947d48f99093a124461480e9005a013c7b982911dfe40a493d88968007030c0bf844f03e2000c43b8fa90c36229c7819028914f05fc00281a903563dcc1f980510056206402d942490ef05fca534865852203aa3f9c0f9034a06ac43280e501d604cc150913681f312742508f76800707c40bf8005035206ac000802d000600d4019803110ee20643f9886500f200ac1f994af1d5a0a84a4780f91f1920662b181a50ab215442af81ab278220647b94877834a06ac7c588191e2521960d281ab1d123a0440cc4a10b7b0a84075444f889e1884061817f0b7a3ea440c802d259d20662de806102fe00140d281ab2456127424880eb02660a8474d8f130066229c04245bd8c4201840bf82b50b7a4ce2227c0c300fe05fc0028f2b28623bcc13d829a81f317cca1140c38106030c03c807701f23cac117cecd0a323cca07cc17f0106030c03c80f91c66) (q (ReplayFast.packedGroup 6 0x2262068c0010006085400080031c5602640bf81a701a24bfc15780eb1c4e03dc70b8e23086607da07bc0eb01a21dfc91540eb81a200040018e2b013205fc00281a5093a124461480e9005a01340278e231c3e0a447078e13085a500a068c001000604c404c4097812e3e747cc843f1ee5025e04b8f7d08663dda04bc42d08563ee2001c8c30cfe05fc00281a9034a06ac0018429012e020c06892f701c6157c23d84a1052203dc0f8802b080e060c13780eb122903de33f81ab034a025c04180e30522001497b84a108f6157c001842902fe069c07b92ff055e08bc0db823a81ef025c041867f000a157c001842925ee12840d581a501c60a4423d80d102fe0e240d4837f057e03ac07b89d51236247401540f7800610a4002867f012e020c97b84a1065d03ae07c81b701d5025e049800382fe03dc041809706fe01d41c48071057e04a4001800513ee09040488adc848310441728853086a112c7ce412981222b62001c0f701060014453800281ef19fc00280d10abe44c4094824100ea01c407b832f082218bc639432f83560694071829125ee11ec0bf81b7090504a6002867f226203441978129080f4bdc00281ab034a038c148847b0abe05fc20884071e163e0c0dbc603036d04a633f800501a204a2197c67f000a034419788a724550cbe002867f01a24bdc0d581a501c61a2c32c93c303520dfc1c281a7065e00ac2ac87550682065c32187ad0b79190e0d381a906fe0e141a081970ab206940f287ab0b7b069c4cc8a2b13a22a5a2acc377034a15641bf8551034e2cfa197c377034a15641bf8551034e2cfc00281ab034a038c97b868b0cb206a41bf8385034e1d541a08197144e0cbc76b8eed0a2e3b6a197c9d7064e0cbc7b541838ac615640c1877f0971157e0d281ab0542038a241cf731e4e42dc7444407834a06ac072847b01c60a442b181a90ab215442af81a7080e00ac24185f5036e4f0489b861f27ce22dc49d80eb25fe4f6499384b88907158c2ac81a71ee63bec30f85f70c8624ec45b80f927b24bfc79382bd0971101e0d381f122264bfc157822f0bee06dc11dcf7303ee3c9a117c5630ab215442af93c11de607de037892c836f010443141339c3e04cc000813f013104ce2fa8005093a05fc0d2849101d200b4026804f0522383c709805d21a2205493b84f710ba22e471d86450c1a1cd4722877b0082180ca08840b08f613ac99940f99eee049474440eba26e049474040d1827a124202ec0410c064b0a001c5630ab201c42614001800a000c02e8001028605f4459405d800a000400181b7045e05f407c817f1ee60174041809700b602143ed885101a201e4795933909663ea2068c55901f215442b1855f000a000400181b702fa3dcc02e8e61045e025c0bf808300b602143ee927726fe4f043f092850fb6214430285bd1f524ce4795863304da4d74578865b05fa0c9439a83611e9d01760bf8005034a06ac24e8491026603ac08c8e8b054201740688efe836f158c2ac84b901f2001400081b703ee072477f863303e2000c302817f0cd608ec7b983f3094217b447d868e84773e6409680d100b627d20fbc0f91f3204b40db8003000a05fc0d281ab1e56018411d81f70542206407580351e9e11ec203423b81f23cac0308f99025a06dc001800502fe3bfc0688f730942208c88940d1806602143ee9253034a06ac70480d1282106de0bf80f90106025c7cc848300b6007c010800500021814730802f010a1f6c428911300f23cac99c8fa90cd618bc34785ed047606da2dec0830fbe229a241c47b0106016c04b80f902fe398401793f281f3000424180f9005e399c031817f012e02243ed85171cf218c44288005000608bc04185191c9e39ec03b807b0fe62542241c0050002000c07c822f006600d42b1855909063bec250886525ed120e0028001000603e401a817f034a06ac15081c901d6038c2508f27216e04c4744422f806600d40d281ab02fa120c77d849d0b7903e60318003000205fc00281a5035608bc07c869902fa1274248813301d6046414882a1010a1f6c9648cd31c123a248a68f8a8d3303e491541c984da0a6a07cc22f000a0004302817f0ab219ac4e3868f0d2211ec24e84a105220a8406c81c90d321dfc4e6812d1e5e215c07c49cd80c63824674477f8356069c15e8079022d0726031807f03923bec096877e938f000c1178005138e158c2ac813f10c9271e0d281ab01ca1a34071492b80424baa47dc62f0cd617a42f593070476229c0db84db092108ee33583770aa2392c3ca92a6845f020c0028001000624ac11d87df00ee01e404b936d045d1f7e041801f0c0a18bc010866b0bda158c1c4855906fe1f7c15f86b30976134c728868e8fbf020c00f86050c5e008433585ed070a157c3ef933711f61b1436f86db26ba4b8c34848fb803e181431780210cd617b41bb85510e361d540db92a709a61a3a3efc5630ab209b49718c2721dd08ee031817f012e02143f092850fb64b244288003000a0004302838906fe23ec16289510c664b3c2dd86251ce64e44669826d26ba08ec17e87df1ec524ae0418001000a229c91580050002020c453806302fe025c04287db10a2000c302817d11f625443198063010a1f6c964929b19a61f7493b92530cb2341ca078d250ea624ac4e68c490a2e3df24a8c951138e) (ReplayFast.packedGroup 6 0x3a9414283ab0b0a06e406d80cb1f161b8c37a8e69040a0c6415281f505e21a0c54185ed0fe63ea40154f8b82da0eac7c54fa98c5e4a1a7d2c19906253e86177922907a21dbc3914f918de23e360ba831e9f171614a3c81b905421e227c3c7a524b53e0e377820d063d3dae3578ef709793d8e0b683a90b0a06e406d83d91de60a141d481a52476161435885992462120a7afc4770d4a19c2635c1cd18d53d6e4748e890c720b027a9c20b06313d3e105831e9e970f6435682c10c7239ca3bac7751bf13d1e3bd831e9e8705c418c47758eea39e272ec6570ec1241672e89048fe70dec1c187f29e7f1e3c79dd215037d3cde3c790a5037d3cce2a5855b0955346e16d8d1a9ceb06740db81e491f307d474c4775874e0e5c73a8bfd02da39a41028775039a0c6463482ef1b320ef447c4f2fa8d649bc5a24e759cea37ea795cec103c939d67528285074e1dc43b583d91de63cac0d2816d24763a447348e7515060814919947901b6183424186a70d1d3cae08c81e51d4a3a763588e9c9e4f05b47484f238ede0a241c74f1b874e0844377831a9d07164c74148f991da23e4431c8631cb93c5e0c893a89e2701c40544775874e08143ba4e9181c23a42787c19f063d3c2e10886ef063d04463638a4682170444085477586320c7c24886c70ce61dd2783c20504e93bfe73087de9df70f0c0e04ef782264d3a779c1a905e2489a773c20f02e20c7a771c17729053b7e07a83c31cb13b5e03d823c9da31bec18e4ecd82ca05dc0154ec98b324e62763c38305813b060c983129cf715ec73d4ebd863e27442874eb987524c0275ac18103413ac61d38383061e0a8a085c10b00553ab632b933c9d4b0b546a84ea187060dd41c484be9d3f0c6c18e8053042d29fe53f8a830bd93a761ec92629d3711dc3384e9985e200aa74ac3a7244e48ec17985ec9c6715ec2078e330a113a462c181b886431b1c1904e678e4e399a744c2c11d120b12747c28b05913a2e1ec876b0e4e1c9425fd23b097e0e3a198c2e707060cc410e82c89d1301e49ba4e8585e60e3a741c0f503813a062ea85d10e5d39fe1fa84b89cfb014421046bf8d7e17b273dc40f094539e616d8d189ceb0e9c16a8e691aa208147044e738b3a0f6c3d14e6f82f606e2735c6ad0bd939a616e8cc49ccf1c942f64e65851211ca730c72111d120961db88249cbb1f5c1f04e598b22070272ac4d32565394626993589c9f0eb407092389c9b0f4c1c74e4b831216440df4e3b874e081424883209c6f103c70b4e338ab6128a713c3a702f603840dc4e1782ea143a709c2ef03260d0a707c40f0a1d1c8e2f6871d046e0d0238ec71d0e4617b2706c20504f9382614282a49a4b09649c84d0d807a482a683c42b084d33a63b392a2829310bc0a440f9807a03e2068c45b01a10b8e12682e299a70e5ca494c7380c23a72627c43b253d31260349114984f180c9d34b3f8c3e4f9a578c26d27e106c622081b0911711044454add885e41aa47dc6f111f521963098864907715fc41d481988e22062321c5890c852b6630d93e081171804045470585aa1c12557c0632815089e08e8226948f0ea49f5421f84a6087a4fbc3a7272512b622884ac83fb00f40fe49f580824342033c06726310bb60f682ec850707ac14147c183d61f023e4c1eb0f9111be1f7846e8fa30fbc3e8478f8b261e3a43bc3c110ed15d62ca857489830eac26042418b3209024ebc06f257927562b7945693a7111c9b14935807e24d242bc625056e199c35043138b36215a0c1c611030503de18980f681d7184c07549d180ae41fa4e6c58528f519561388654938f116498a495180ae4c3a496c5b709c123ee177930091870e5c2b687771167164c476921724260704453c2b728d51e3e1e3878e91370eac0ba86f706392266114930890ef163c8c145978b2e0f543cf48658832160ca4248638b26485c90981bf06561e3a42bc3d7022a072a429c58b0b4d20ee0bd88238de2143240cd22309491fce17884828fbf1efc92d479b9cd2399c2b245758aea13542dc45278a4e06fa3bfc59d07b61e8c0c99451036d1a662d3867fa5421e3a321c529245916f61e890648abf15242a985598de220ea260c6eb0f0512461c18373040a0a92241c2c1058a02c49c44407874e47ac18d437f874e08148f59392865f0e5c8ec42418d561c7c3cd423b8d1a1e1a117c6a50bd908563ec81c083931c7c9be41b787b64f220c1c04f0542086a0bfc60d2881052601a85f5010e23f43ee92530a5a102a099c131265104a601985f711f903e6279830d02b903de0a4942a81d7015485640d18c66130204cc1a9035621da045c30d040500163748784800701dc0cb40018002034488940018002000c71180010006022c71780051c56026421c861f11320144099408b800a03441c4837f01160b1433582bf0002000c04c849d1c5605fc30281c9283643bc3478e131c3e388c1488041085a43442778a468117034400080030132001407b808b0c6631cc44d8898811703446398001000638bc07b80eb0132001424e80d11c1a38ac0bf86371c4608f403484390c3e4b9c43488bf115e38ec306808b054209f207bc001000603447068e2b02fe385c0338e2301ee38bc21c936e81ef00040018e2b01a2383470b80671c4602640bf941b1c3e10b49b740eb8006000404c80050022)))) (q (q (ReplayFast.packedGroup 6 0x50ce2c683bb042950c66098c2505b22b1aa15c2cf158d50a66068351186550961e194be92fb262c4be85411341508e611835318590b8e09382e2a337459415a919aa83f33dc678832f19e950662988ae2a82714c42948db4a82316341dd9480a81b156c2614ed1863a1ae488a8ed08a47220429152f78b12148a36ec6dd25ed4a3623880d909ae4a329a5c57d26954d8e120859926c61a04954536381fa4d8c1b8879ea55f15f49578784a817065411a8344a6fb127c1c748b597fa22d492d937d0746500aa04c16f0371500e1e783e6a7f7185437e40bf806a02fa9fac0b5066d203e043880f25854fce326875ea7e3254410d86110945007627084bc8007007400153ef8afe142a0a6c33902990076011801d022d1afe91886bf0ac94d9634486e70f0505360a69364a7b7082c04d8272a6cb1b0417d433385d20efc199535d8afa142299ac18f26693a4637894069cd30eb474848b5916a488c7344e83878a3a0a98ac3d12629346666281f91a314a5e88694650f053a961d283c926f537ee1d28004916b37ec45a93db0eea4d749ed88b50eea35dc6cc83932606212c9099364916b3a949ed8bfd07a208a41ee92971f824fba0f4c1e9116a08829aed35d1aed3a9675293daa7df073463453ed872e1de29f5c47f1b9d4fa6140839906dd4f9e2b886cea7c3118c27053dba44636ea9e9c6d5234d0d2607783489e7f0f4411483c70b26226479f834084770ebc11d53ad840e4eb29e8c3af0db61e129e6c69b27254f261d7838ea78b184434753bd8e1a14b43a653bb8d061a2473353b78e421e8a448c8910e314ece3d483a107cd4ec62cc85ed1cce1aac3d153ad81be0a8a9d4c3cf274f1eb41f353a586964c0a9cec3af0d1a4bc491a539b85ee0d029ccc22907a23f029c9c22907a24902482c3bd12094e4693d864085f31db417c838ea717008c00a80e49e5f485c9098f2ea713029c22f53818dd248d2494c19312514dfe0f781f104e94df67528dba800b15f4002537b8f5e0f9a9bbc04501c94dce1de936f86b20f829b6c84b24264ff29b2c8771bf54d8e0e487878b021e1a9aec34b1b314cce13a933304f50d260c087070d360d229aac193036d1e1e34386e70f0103f62c087870f0a1a0434380fca69f0f241f3534b8dd21e029a4c22906910aee11485bd05860e0c15d53478cae09ea9a2c3d104524d1440489030f1e51ac383869b28e14d161e38593168a06fc077933783023b1e99b85bc837b06f40c0947511321e5476353378706226299ac2f511314cce0249476a65f1eb492d46278c1a189a3bfc7210efd4ca611a82bea64f0bd41c7531f8c16086298cc6b128a94c5e0cf8466a62b485c9098f3707063cba987c6ed0dba2402983c6ed0ec14c0e1db83e09e5f0f1c7974e4b877e392a903c3d7240d42ae3188732900f015c8554333831216441998807037d4c0630386fca5ff0f2c1f352f78dda17b2978c2a9054a013c9d952ef804a005c07252eb87ee0fcc2844e6b809e013418c49018d4e39aa385c70b12011fce19687f2a5c719b426150f1875643c43c452dd87560064a4592db863a014c18d52d3835a44fa968c7a924b54b3e013801901c53d0e1058f42a58f164c1e381bea5830eac37b857d0f114afe0cf92b4968b0f1c5a252bd8af612ac2ad8510a56b486402483189d931ac47644e8f8bbe18d4747802aa567094c81a52a38b3a045494fc6b11fe54a5e73c8dbaa50f1a6c07782c2a4cb178c2ed872ea4bb103c92f52598c1a1a423bad2230ee948de31c872e920b24143c842bb8f2a0aea916c28b08f148ae0f981f10581488e0ed8bfc82f70ea4737817b227d486618c9115042d482e3088690a01b0bbc37786df0e451aa63b7936485770aec1a0432d8d521abc2f6427fa42640343b383bf0346485c9098b45065a03bc422827f0589481e08a8313230601ec15f432d8782164c3c7832d037d3a163b68e84a3ef0134027831ea3070b1415f863726e904d61d586eb0269458e37587a513993b8e2c183a91dc5221e44385229ea70ea40bb8f52a29b1bdc75c51498de23ae289fd115288a0c6279bc593078e485c9098f36a243127425c51158632185418e41c7838e1412726c2ef1c9943c618d86111d3d3d3e0b88f4ea1db1c841a150e98aba153c2854feb8c5e3faa870c70d09c6149e2c88526a0cb1a948324e699cd236ea868c07100ea0afa857c19528b542b61c183110549429615081b89f630e9c1078fb09fab0e9c1078fd4a0ff1ea41f3506b8b321e843cf86a51ccd4196355948a9e7f1c1c0c08f3ea023098c133824d22cd403634d946aa0173a6c2f64f3b8eae1ed23bac7751b753c9e1d38f269c5f0f1c2c98f3b28d5386e831825b205927264e48e2f04ca386a803c6b111d218e47444fc1878e3f02802c2ef067d400e0ce82729fff042c4944ffb9c3a09947184ff78a9215342614ff388e2130a7f7c56109853fae31887a29c4f15fc713423d8c7201e411e472b8c621caa117c599048208bc3d04fe78b220f1c43b81891e753f66177872106813f5602282a29f830a1415f924101de1a6c7e08b449fa30b1415f86371f9301d49ba4fc5833e0c623bac3dd0ee93f0690a946a9f7b13bc8c64fb181b60a8a737c57f1cdd1c5638887151f5322ac9e64fa185de3c6c914876d1f413e2e1cb87768eeb2ff43ba8e7902da) (q (ReplayFast.packedGroup 6 0x359c3aa87531a310ff63aa87530ca2182c30286090ca60ff42bb8dd90bde32bc6d283571bf24f4c6e94df98a1e05bc5f245ef8eaa1d4c30586090bde37e4287912b223e067c89a512b8a1e067c203511f8a1e111c0cf91688f0346743c0918ca06f1824305902ba9ea45726fcc6530c121d4c287816f1729346629591fe8bdf1d543a986510c161814304865307fa15dc6ec85ef1b6633041ab919d231a1d543c0c42d232117be36a85ee8aef517c260934b24561e1c3c085771a3236ec6d68d6519fe36946528db307f607e429a91329a332f945ca8d1906ae35dc6b9902b29ed346681b911f1bf2346429a8d72a23f44ac88f84ef05ae344281bd18b224a40ac0fc8d1107f6343a815cd7307f635b268ccd191aed37e60fc8d190a6a34426ecc3fd0ca6182430586511b8645bc6fc902b1be23e446bd8ccb06ae37648979036a05714ac6ec4df9a2de1d4c32886090ca60ff46e18dd9199640ac6f885351bf2078416e8b62a2df1d5432983fd1b86332c8ce835706a235ec6d082ef1e36370c66582d71a3d40e68b9842d22dd40de81b842d207146262c685a925421e3a819c431226517be8ff91c5085a477a1fec3fd03c6488c29485ee87fb0ff4304860b0ca21d548199188a26b44d48265189880e076c5f29169225f111c21d918904ba44ba8b4d04d085a4152819c1db20662fd281fd03f1682131c5a4503f899613246e750338c121d4c815c19f0a1d2f8ea6a8be284930924815903f048e40ca124c24904ba094488d4249a25209248b454f3861a067c86a524d833e41a233fc58b0cfd44d689a825d231943de89b91ed060e4652203d19d080e45722f7c3fd0eaa182c8ce857584ae4572203c25d20c10ff632986050c1619443a9875529e6101c2ba87550ea6194430586050c12194ca79840707ba17bc39a8caf198a14bc8df924d19820ff48ae91ff233a1b5487b524d995e331429791bf08f613ac8ae91ff233a0104a07924d0819101e0f18caf198a14bc65c91f922ba47fc8ce867b060e32042038c94a1ef43dca0754f78a6a46faa79c6530ea618143aa94f3199553d68a1842d226953ce1d28782a9e30e5c429902f113e22a490d87d71f161cec1f054ef85de501a3f9c2f30fe553b637594cca6c71e949b14dfb8f5e37eaa75c3d90f3953a6325845c88e71a0423954738d0e1bcc3c4536f878e4ff29b2c39326dd498e2c485310b4d48b61eb926284c315fca39414980c60522094c2610251313e0198c4e9117093c445522b875e4d9247dc3a911f5022e01e808a8713043491643778712000433983770551120e915848290f7163c43d48c3878a230a590c56d16410be60d482f891670ee4459542d8b1650b42d354939b56524c823844120b5539e18d941d063153965e894891811538e1ce8776983b162c2c68c1ca9c315045d054df8e661d72a6ec52f0a522922a6dcd05291233baa6cc5570975509607a94248d3316341e38698a9af34ac7f38d3e9df703d477d465fa936197aa06c5532819535600d801101c5534ea4285a8a9a314a46a74db78a5236daa67cfe719dd50c60e081250b51402e0fa900a9cfb128473e500b87060bcc805455b9b56411ca18905a8a9b156c2a6850ca99b0eac3c4467f8cfe16a2a16d42d1139532e2c5945892530f4c49454c98046005407354b983de52e2a63c5850f11246e48b82cb123553161de8ce8a987155c2b084b8a98315b42b58cbca97715b45f453d787060bbc7444e6f875239ba8f5c0e5041e47ac73552f589ce4f5a7fdc2f325e939360d38e4c935f0a84a3c497785ba25da4d5cffb04c6099c7ae4915935e26ac16a89149b5736ac8da8431239552e60f982a4a8a336ac8239431885e41426d5c43d089246aa55fc56b0ad236aa55ed431157a0b7455f4abda8a22af2a5ac6730001465e55282cd154d2e768cb8ba105aa2e728cbc2db059e2eca5a3c56b0ad22d1a3e2c297226d106693c84190f8a184c18f503ba076098c132905aa07740ec13391969663181c305831a95e72bcc59854b38ada15a46db48e591ca0cd2586cafd161a0b3459d549f8ad615a45f54c678a6214a463350ad874e42b281ec56b0ad2296a6fbc5310a5237da818c3ab29161e22817c58b0d3140468089031049e09948175031a02240c4125903c8bab1754a4f549b83de526a02cc20b00b152c620e80170bd9034e069802aa95f0bbc1ea833ea7af0bc49eb46478c22191aa56d26d05852fc62b6856b17e12afe55f82d728614bd637292f4969b15b42b58b4ca957274428583170a1152a60098011022d529e43e84f8a94715b42b48bf8a93b392c5e7549b83e209caa4cc2cd16dd524e8e391e1087a415a73ec60f1cf91c961ea87252735523e1ca83971759521640181bea8ff1634a3f81bea9030c9c25b547b9cce1e8aa3bc0491e254f8e3b582ef27c551962c485a6a8b707140d0410b82e20584085542ba86e50aaa2bc16102e23bdaa2ac611063d01de03b80792009514616d8c0a95e72c0c1668af298c715b42b58c62a88b15b47c554439c962c7a6d7c56d0ad636ba74cc3a9034a2d0e91d8e99071d2cf65a18b530a722cf2647c2dd191d50ae612942b186950ee2ee85d10df5303603b807103412b06560943b05aa0b746064ac195822b1c1688abca87730d41698c12a86f50dc60f82d5157d50de16682db1581) (ReplayFast.packedGroup 6 0x20344288513033a442a062c1ff0a020a5c851913123f1022e0058755209a0ff486a8271048615dc3a98735086610a48a191df060e1804045880d10a24134025841f09d6204c46d86d90b864ee40ce9102811707fc2808297213644c48ed402f864e0d8441e802f10a21702017c83f107a23644288dd8805b0c9c506400ba8364354121857707fa1d4c3aa8735001600b413882e5005e42a484d9087214e42341838601052e07fc40688510a26067483d402f87fa10a4016804b083e13ac4e3847b05ca435413887350eaa1d4c2bb800b048600bc8c3911d230a0c1c300808a810300e414a8f6f02fa1fb42dd88150a0100be01690d504e21d540408039005d02061fe8429005a012c20f89c708f6435439a87550ea615dc0058243010203148ff91df0a32067488740c589d61cd4183940f10264a1446d88110fd6203442880c5033a3c3a062c36500de275c16a80c4810343541388755005f450c8ae8519033a43e2016c7350eaa1d4c1fe857721aa002ca0d824304020cd403082eb005e00b44108347266100b6100875528360bac39a875307fa15dc86a8243001600b4017833500c241a4214841f27f2015481b83df060e1804a0784b71026205419388db068e020408c811b038a0abc11189d70b8642cc8ea41c585c610ec78781c5217d0b8e88590c7038b0714a54402d84021d54a0d82eb005e1cd43a983fd0aee4354121800b066a00b423d806120d213ac20a812701021f743f087e924ee2364942940f206e4ce406282fd04360a447b782e30876124e863848f896647f2171c2e3096642fa062c0c5044616ec2e186d887bf437c21d90da818b0d9416680c485d7428c21d909a805b41a41f984290c624a7420e927909d600b402a9037096e503c7de854d0c020c944068813102a214446d83470db2170c35a82eb29610cd68bf843b22e50bae016806104460204157811909c2165439986a501da52a426142018eaa1d4c834873507fa15dc86a800b0c62415481a8e451c92418412184290e6a09cca4d8ac927f249e4249848f0a3240940cc9021270e0c242a984e50d7e03e419292a90e6505f60338f6f0fd62072001c139038a000a07cd2b726c1002ea0d8243085209bc94d903720d2002c02a841f083a05f4275847b01f200cca078811102a1fac1a382010876018c99890a2840300cc84d8127052a52f207cc3070c02406c833808b84020a544088813118e236c36c85c90cf9002e7de80f905d6408480d8037011612dc409800b279d0bae0198d0d281d03e683091d521be428c031905880170edc40988db0ff22034300821d0e0e34347218e472042406c1ef84f301f20a5436c800b028a0bac2e49025066a4bf441c82af0f820dba686c815068e204c3fc8c4f21b6426c07c8127000e3432834d1ff20d210ec8ef50d588520ff4318865ca0b3049c68642e3a2e6426c17191dca09b413482c91d5086e47a282cc43b089a4722826d06120b210cc82a5037a05a457421d91428ba7174c8e491af087e47527dec305060e4392787d1df22e652048814d25a35e111c8ea49f5806612da3e7c7cf20c210c48df47cf885a10ec82645d38ba646fc21591e88ba710cc787457787fa18c42e984290cba174c2bb8755233a1f3c820843b23211f3e121827104de4644896916b086601bc316919505ca506c8d19093040220344288067267242ec25991a48ba71d542e990410f9e067487d4855864a21449b047cf8eaa464428c919c8ba71d548ce90370eaa46443aa80630f9e174c8b547cf8aee1d4c3aa91a707fa49b432b826d225a18040198d252126506c0289131232a10748d1812d052e2d0406c8d0a8ba71d54a00824d00c61f3a2bbc7530eaa469c8ce918d0aee174c82089d310aa217c96487e52322018c28c90fb13ea49b412187cf83324d5c86a478180c2093404245d38aee1d4c3aa91a7231a17fc8ce87810ba646543e790930902101442c887902564fda4fad2e922d51f3e3aa85770ea6469c8c6919d008a27d48d18fbd225a010499288550f9e09bc8b593d923211f3e8d38fbd225a0104992885f0f9e216c3fc85ff223e080c122916b24da067c87d935121a9447e8d38fbd29e644b27dec271053527d63aa85d3232a15dc3a991a7231a17fc8ce87810e6a11fc202885910b6231c46d8fbd0cfa172436c82fd13ea44b4138931e93eb1d543a9919d0f0246342bb8fbd13ea090c122916b24da40de87d851923213ef614882970caa44b22e9c3fd0c62116c2e9865c9193121401d88c9228d174e2bb87550ea646743c0918d048609c489689f505220a5c14a91a32126127409e85d3139a03a2787d1b3085a47226fcc307052e07fa6ecc6d90b864ee268cd155233247d4020940e992b0a5c02e465387f613ea2f7c307237515d68ff84f721bd0ff630586510ea60ff42ba947917c915d63aa87530c1618241fe85751e1e46fc826843b235d15d62ba87530c160ff418f87550bde194c830843123a9194e3a9860b1e1e0ff22f7c44709de49322bac3fd0ca6182c2ba8f91198115d63aa857504ae40da2bac5ef0eaa1d4c3048651233a15d46e987819f7a469a2f7c7550c121e022bac60b1f220ff63a9860907fa15d4287816f178515de3aa87808aeb194c1fe8c950eaa194430586091ae615dc2ba8fbd233915d66b98d670a5615d22bbc65107fa))) (q (ReplayFast.packedGroup 6 0x283431c8085084e203a042c1f7005e283431c843d0c3e018c1218f6d11b24cfa017c43d00c6090c33a802f1e9a3da42fa814911be082c10280850a022cfc39a90591ee1021601a88b9117e494c1a38ceb010a11ec08c81270242396c3988e86805f060c21e8063005d237e30a876d0ed24fec381873509d614049228448830719d47c7843d0c3e018c12192e710d621a43f288bf010e50bc46f80311cbe3e2475783170305219e3b6876b0c720cf43994675887a187c03182430cea219c7a64675848610f430f806302924d0433a4d8d8eda1dac90746758c3e4f547ac44058cea101249ac42f126934ce7c787431f0111262fa844926bd34be1a388bf0c921cd4396427b88763f4a0fbc06d03ee09ea327c06126763aea0fbcd2f20560e041c381f70c9a18c4327862f068234cc1bc83810ed641a41f3908d1b52363438490189b531dac1a9907b1b5142363b58d8b1bba41ee38b9018a0d31da43dbc76b0f6a078c3db4d33870e0e041a090691a663eca834c43b086e3f9482cc7690ed61ed4812c5b71f7507de0f7860b1a5e40ac036876f0eda28342f681f71eea00d433282430eda1dac81287290eaa3eda812cf2d1f664dac410834718e507de1c0876b070e40942189059068207dc834865714b21c5c50e5069870e0e041a0876b20d21dac83d871715361d0479a507b870e0e041a0876b145941a61948a2c83ef090c7a281f70fee403a82cd0250862153c2ae904d0eaa1d4c32b850914923f942779016a09b1db43b58728a04b1db43b590251f261ca43aa8f96a04b145c7c04d2fa04a40ac0368e311a5e28348268e209a5f38641c583810ed60e1c32686310c5e0d0472082c11a5e38e2826d04d1c821db43b5872920ab1d54724504d9c4a3864121832905720fe43324427887a018c21350398e921d147ee502b9ea240ac7a68a0d204a3d743188f6d0a2e3d6281bc43d00c2109a815c06d04f601b470e8f5108623c94121902b0c5e40da815cf25048640ac81bc7f71ec940ae12181f78ede1dac35982af03ed409603694a0a04311249954fbd887a11247ba4ee99fa610f47164d3387160e04160876b1e5a3eac697c329056a34bc3848d329c8714847a84a319f2e10c47244a2d94621c2451648c18a2e3d1235fc7171eda3d141938eee8ccb19947168f9f08623e02332c6651c4210ec7ba4665885a111c712406d848609ac03686bf033a390c1c38381067e0e2c3b6876b13ae349439687330e6a18d41608f0f11823cb476c8fab064e1992460c439086a3cd43e088c11dd13c3e7ac84391ea13ba6037851326723ba2721c19d0d7e01b4135824313ae34947218f9f1db2146c7d94e479ee21cfc80c473d8e7a1d247b64e459a3a354c1668dc09c8710e421a8f351eb23f843e0806f0e7e08fc460c5f111813496692842f08723e02692cf9f088a3dd235fc19d04e23b847d185191fa501b6138826b00da090c35f88511eba3ce46928dd9833a3b82692c5131f4501b635f885104d6090c1c08387033a0cfc03686211a4a4ee47ac85191ea134963b6876b1a4a3bbc76c806f0e664ce431a8ee89a4b3b7428b8ed880db09ac0ce86bf25923b3c4eb8f2d00da4b9a686cf3100de3e6a46cc73f0e7a3d6235fc8b704d609c412186bf1eba3ce47d192ed04e209ac12188b70d7e3ce47d181f704e23fd41358f390ede1dac15782b511b23fb2506c76f0eda07bc1f986170bd907a615a866703d1203e32487490e7e3f823f0c5f52052191439f900e8d7f0e2c1c086bf0fc2275c40782af057e28347968f290bea2cfc2598f30941b07dc9d78f74901f203c7a88f251e9a17d459f8f55096642dc74349d78c3e1884796480f8ede1dac40788d98c6a1aca407c80f11b23e4c10f8fe091b31cfc19483df0bea0ae47ba480f9e5a3ca47a2873f0a011f863b7876d03de0fcc30b85ed0c6a1f847928f450e7e19223f0c7e12232203a41ccfa705ca3e6a407cf6d0e7a19223f0cf9f0f9f01bc7ac91451fc11afe35f8f511f564a643a48f9e8d7f1afc7b291191fb51afe94c87f70d7d1f067eb82e51f751afe79287491e691ad67d18f85086238c2351c5f50be63e3a2ffd3f909ba50d22e4c62d048a019c910805c8b87170c2178439212d170e84a84452131170603a804904d602a22bbcb630cf62d22280c5f5085e4c42249c62f0c6e09da1efc6210c890cd657b8ae105ae2cd2175c3bd0ada53c2171c58d164108861e8947a84030d4c98141c588e249fa062c29704b2203a017c03504d2187c99093ae80171d5486a800b005e0314137903922fd03163aa800b01171f3c6929054805f1cd43aa87530aee4354005802f238a090c8d787cf04e240ac183819d01f20c9c87f402f8e6a1d543a9857721aa002c017808b048618c4223842d0ba641548ef82710bfe13bc8158041060e503c406881310a2232c46d86d90b92170c35a8067217e12cc8ee82b50d4608843c59368811746fc8ff91e901161f3c8ea408b848609c48ae8041281e203442891d50c5a01bc0339339092500be26285d2801743543aa800b005e0314045917e818b0314219904d04de45ca062d177011709bc826402f8016435412184290aee0ff43a98755209a012c138841f011643dc8f684eb0e6a00bc0ce910681171d54005904d0852435413882430aee1d4c04591ff23aa45741838601018a) (q (ReplayFast.packedGroup 6 0x18fc14d868f0f3611ec01d8265284e1f8231fc09f081223647eb8ad9116e3d647c085f5098a000c13285b70c520fb43b187690ed633346658cc5137a1e342b685a30a3a1c3c44e88ab0cce19a470388348813021c7e941398c521c1c04383ed013e3f4c7c085f50272184430a8fd71fba199c35b87370c7e22e49bc875d151104e62fa809f00061dbc2b0876d0aae153c3b4876b0aba07bc2f681391fae0a6c347879b08f600ec2048a9724a61c2492b41398cce242454b87090e1e3ea2043c139101e182c001876f0eda0e043b5838703de021c383885f104621e47ee8f590e76098c66889c30e2e17b46508633068121e628b808690bf182c001876f0eda07bc32585ed0a2e27041318f58810f04e4407860b013e000c3b7876d03de217c32585ed1256006498f808711623d32043c035010e21e493689c111620934792487990f222c613189c090f33d64420c5191da5021e17e873500c621e49ba83251eda098c1b08841010d21e67a2824d1381217e42f8f930c62413242fc60b000645442ae854f0c16208c284880f00063f8480a84ef0cb618cc660824d1e89216e128936a9047000c3b68769287e43a437d41398272000c30593cb013e0e2c1c0929b058232bc6a182d385a62d0209cc139104520ae15a8c8a901f203c0a08003101e116ca3b8822901f182c407844909a6182c04f800307160e049e5929b1c72386416082b51916092c70e480f901e182c00185610aae116c32a93cb04f651dc26148238aae000c30593cb1fdd09ee1c5837904f5203e3058003101e196c31884271c59203e40790551c81203e28b8e2c8e2b192c2f644498ede1da4347409f813e10a422493f90cc9133600185610a9e129414d84a288931334224800300a605d498f46978d2e38947cd844d1f3d133622484290006133433046978d2e38a42198e2c8d2f10dc21d8fba899b027c00184cd100e1992266c54f0aba208a224c449013e113e7188fa308763ba2224c09f087b0214003c43d000d02160428e2482b73ef4712842f1c41027e0018049013e4c7c403815b1a4a3e8a13dc13d0551056e001809f100e012498f815b1a4a3e120adc42f0465027e0ad80710aae00843b785610eda07bc04f827b1f46182c22485ec84f7056c0398ed900ea3cb40018381070e3c3c1298327067e327a04fc15b011a0bf41c0807100e601d4001838b070e027c21c8f0f067e3cd41298edd0a260c9c40f8adb250a0afc1af82d51911027e0ad80710aae01cc03a80030ac209ec04f84498c5e130a04fc38107160afc74b8f3905663b8479c8381070e027c7ae427b82b600843b7876d03de28342f6860b1f0a08ce2168fd282b7000c0248429015205042148003009202a42b0854f0aba01b44e8880724f24fe406c855909521984339815b03ee3e6c21c8fbe83ef112c2198fa282b73e7c7e984350f8101b6036815b1f3e10ac7dd415b887e10b47cd406d9eea3de42198f8080bf0ca4650402f91620aa2001c003005e07dc136806d1c4a3e8c003c4511f3d000e01781f704da090c13d8f511f46001c0018615101e3eba001c007000607dc136802f1f46113c7cd8f5104f6090c02f8fab0e2a40a202fc76f0eda4b8449d84db14a1001e01781f704f609b47d18f51000601b4121876d0ed208cc0038e0d02b6192445c88bf24a60d1c224805f09d63b6438181991f5e13dc759415b8eda1da439a874527f63eba003c02f04f607dc0938e63009e04847468119000609b47d185f5006a090c10d930d0e620bf40d6847b1d66102442d885f0ff21f940ad8007204108ce017827b03ee049c731804f02423a3408c800304da3e8c2fa8f51006a090c30a82091f5e1cc43a2847b284e192202fc05f2041000e001802f1ee9000e227827b005e07dc1368243070e1574506822d046208cc31c8f511f463e6c7d9873f0c9222fc1a38089285e04847318e8d092e04cc058800302a64a0a227c27b005e07dc13682431ea23e8c096844f1eea283431c8fb30e7e3c0c324444f83ee133430a802f10563e9c1368fa304f604b4121876f0ed2113c23d84810d2e0a84731444f8bea00d42278408905707dc136802f098a01b42b0854f0ce620ac251846127d63dd2415c27b03ee00bc096826d1f463d441218a0d0c3220aa266c4cd04f600bc12188791ea23ebc0968f0327a921e601781f704da3e8a266c02f03ee09b47d1824303ee09b413d8619141a01b40f784cd098a1dbc3b6812d10f218442f6846114a121e67b0880f2001133612184cd1e9a3e147c7812d101f1d143248715917e0d1c63e44cd8b7600d423f840910b221e409684cc84f700bc0368e24805f07dc036802f1c5a09ec7108a0d0ceb18e4213c5171c8109ee0fb806d005e38b413d826d0a9e15741fc8463084e185471e850909de374a213c06d005e07dc1368e31048638b470e874907f2118c2fa827b0c9222e492983ed0ede1db43b581ef084e38d45288ddb149a4b842f68e39046218e43338d890e2a3902213c76f0ed2482c34782a108f6382c01d8cea84f707dc136806d005e38c4042c4391c5900be0fb826d005e09ec0fb826d005e021450681838c723fd428b8fd2810b018c01781f704da3e1401a81830fba494c0428fd313a6145c7f88ff50ea23fe20c1c243010d021603187db259236349ad8ff4805f07dc121843d005e) (ReplayFast.packedGroup 6 0x94402f45c7810e3d4430580030ede1db40f788b10bd913767a8860b013e000c3b7876d03de12042f68263136512067a88381070e18c43198fb30ec63cb2204c0871eea021c04f80030a9e15747a88f9f0e92099432488b924a6224c759943f1f5e14243a243df8e861d247b4421f80921a6c00185610aae3c4c26140d1833e3aca030c08700063dd47d3829b1cc600ec0308fa301a209947a840d180060a6c731803b00c23e8c0688fab013e40a445c925319d611ec28040d180060344712864705220a6c731803b00c23e8c2fa809f0ed21dac280847b19d6216492987eb11723dbc74684d1026e3cb4a3b824f07be137439a87b51f6d0346001829b1cc600ec0308fa30c22027c3b68267024e03448148fab0a02087c23d8f2d19d64b643c0421fa882134c4d940d180060a6c731809f296d0186001829b1cc6184404f876f0ed2112423d920b0522034471280611e5a134c94d4061824e093403087810fba1f6c3f488511ede4ce474684b31f55034604f800308b603447968caf04963d4209ccf9b010f021ca61821f010e04e400185610aae12ec2688f3104963d5210fc21f0272021c26680030ede15843b685570ed607bc20484810c1618bc2f68019267a112435984bb09a204542e38f3d04963d822e3c3810ed611fc5378fc11315120610f80030e2a11fc24085c71fd20a6c73645c78812087c38a84810b8d1c5604384cd013e11746e745c7810e15842ab84bb0272021c00184d10e2a013c40782670b8e3862407c24f0271171e038812f0b8d1c561278e568c2b15842ab8ba2843f087c204c0872985087e10f800309a23ca409c824b1e99087e043856129b104e62048139010e027c001876f0eda07bc3058615043e3e4c31889c10bd918563b7876d136617b4288c62f2985087e30580030ede1db40f7821f00061dac3848ccc843f270438a8cc88273021c2668003043e1854204860b0272055404380030a2243a43b687690df61d4c7dd86a38a2e3f3a288c1550a9e15742888fcb09ee330230ac47f19711026043809f00061174657421f810e13343b78769043e4f147e1421f8272055404384cd013e000c3b7876d03de43a4204861510461a8c2788cad1372087a351c76f0ed21a3c7eb4409827205548748087013e000c204863b08ba32b427884f71fb9102609c815521d2021c266809f0006102440784f7195a117428086a28813000c2408cb709ee10247f84405a5c2530a09cc0030a9e157409c943f0a121012407c00320020a6c73b4405880a04e40438003287e3f2c7dd874589de3302280c76f0ed24f12202c003027250fc04384cd0ede1da4202847f0a02182c34786a38c16027c001876f0eda07bc80086a30bda18cc3178f3d0fee3ff2351c9b909de3f5a280c48108fe000ca1f809f0d4632b41ff8401033e203c72d8e771cda382c3a280631a0e1402407c003287e0a6c7b08fe9200238d43a288fc8d47021c22e4405810e13340018405196d10267b48003136a1dbc3b68381070e07bc30585ed0c6618c41a08f41202a0ca464d44058006021c2668769197a15bc3b58cbf136a027c655876f0eda0e041c381ef08ba182c2f686330c9618c41a08cbb19361b341e0887a82733adc755809f000604e415cc5171d89087ea7485ec8273146409c8ea30c5a49b475441398eda1dac28c8ea324da3aa403792e7057221a419288bf0e66087c3188eba810f027c00181390812235c30f8405287e208c39a808725724e8445b92c90a323a8c28b8ec524da4ba475440878272021c28c8ed4810f101430a8139000650fc0f7809f010e1024757819d08c6388403193570fb6203c28b8f92880b235c30f84090272021c04f80030eda153c3b4876b0aba07bc28486a3080a34cc7c78645116e22f494285191daa22ac2798eaf0336118c3c6851705fa3e4c7a6880f06c217449b448ab9f1e15742a78509013e000c1bc8387195a118c0cd8eaf12123d32202c8d7081204e40a4840509de13c471e8ec303361464775440591ae1a8c09c855d0a9e142430f8409010e027c00183790ed20e1c65689b71986118c02488df03360c7410c8c930c2210147b492d51d85101630f83ed115e1d0c36588b9116e4e844559253080a3afa46fc61f0a323b4c3a4927515b9235e2048139010e027c001854f0aba3e1446b85091fe213bc65684631256066c46f492b9eba3fc41bc83871d76242618e83091925235e0438f85081204e404f8003287e43a475d84f1195a235c23148238c2a208a204c087081226aa46fc5191dc1102609c80870812235e28c8dd890bf067c75d44098812146409c4409881206743f0cecf04a63b4a204c1390812099439bc5171ed9102609c8519000649b41328ed28273027c00181390fc210247c08f5904ca3d643a28fe10c3e4f5445c88b724a62144964893510be3adc71687371e6a49b49da8edc8e6f452c39b48798ed21dac3da485f8c3e2aba407d2c90ede1db44d985ed0c724ba479447e182723f847ee861510461d447f2478d996632b436a8c908c7f148477041399f02102409c863f1fb51d8e1a08251258918fe2fa809f00063d6446c82650a0222dc96487631e6a134431f476380de235a39bc19b1db918fe04f938f00d23a4a09ccfe508123e042fa81390ba21a6c3148707013e000c3b785610aae153c3b4855d1eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1352240c3f30cca120422184d587ea0fdc26a444387e6110c82390510856415a221c3f308860fcc8d88431238d12061f981431c5511fe1f983f70a5e14ac4b2857312c511562d3924f1f1509ee2c683bf29a506c63aa8454812f165473f406d83620fcc036827b012e13142db8481085a3ed2036c1b107e601b426285b708fe10b47db427b87ea0fcc1fb827b0ba613562d985af0ac906c61fa83f307ee06c426285d30b6a16c403680970ac9115e1f98456899b4884a07443380de0ad44ab411b82360fcc21940f987e61cd43ab800b237646f4183832901f112b632e91ca886710fc8218433208910fe21f842d209d110e22184372355046e223811a83db0e849d441eb83d607b41b74495928a0b5452244819f7216dc7f1447fa04a3f9210fc3f3043d116e2bd92ea88b30fcc32b80a708c5115e7c08f7d246106c622b85b70b6606c222bc3f323663de47bb827a843f136c10f44558bbe17a43cb8728889b0ef41f0440b8bca177c2eb85e914fd0ae64998775142909ee2d885b52461094e2948a78844f029c32d421f8146117a0d8c3f31f2a3e5c2d7923082370fcc226843b235103162fe80c4813f1ae497e833d0e5e1ccc3a8925a810f19ac33782c480e717442ed869280e310a430286310016196202fc0ad02363122024c6f729dd00c6020840a805f0a5c12b92c28007027c0248a0d00be000c7dd802f00623efc03886390d463e6a038cf311f36343428b88dd1f9e18d47e34031800606c4024402f80be000c7dd8049141a3d543a087491f9e18c47df40038006012430b89d107160de422c804900e200bc1138003287e283404f845708aa021c0248455005e1cd401882270ed21dac3da82b8805f116c039802f043e00c411380030092201c038805f141a185c02b92810d8e1da43b586f1081e094c6638cd1199e53042c585a9113e486c7c58b9703b6329a129c26904a6389433a8e1880e700bc10f80030092201c4e88057013e155c1c0854f070e157422b82e504f651dc2e080a927f215640398cb1067e1f840e58d8b03123052017c0030092185c4e8838b06f211fc22b82e5005d11fe0018049141a027c23f8e251f461154240447f843e089c001804900e250fc506809f08b6115471885171fea18e479c82510c9d116e0248617000627441c5837908b32b24017421f844e000c0248a0d013e116470e821f1eba18c422a87370901116611380030092274402b845705ca09ec0548f5100e6210210fcf511c3a089c39b80630092283404f86350c723d9446e8f248063089c0018049100e01c4a1f8a0d013e17fc37884d524f2115c22a850108b200c47b08f5d1c3a3d4428b821f1ed900c6275859f0062116c7128e350a2e14ec720888d0c6a22fc56c8e3888b709a466440319d7638c47d180310a2e14ec7fa888f0c721f946398f3888b3000c04f804900e250fc11384d524f2115422b8a0d010e16dc15c40878ed63aac7ae8e1d1ea21cf431c8f25095a095404344059ee20ae63a48ff8844f000c02489d1044e000c038943f1d6e01247ac8a0d0c32027c93c845708aa38b47e98f9f006209a4031934c844f0e2c1bc8497092a0aa2038c04900e2015c30b9280843f18d431c8f651e4a40dc56c4071800601244038379070e501a02fc049141a017c26286352985018646c873d1fc1017e0308049141a01c410f805f0571087e31b840880e3018410f873d044e000c02488070c764a2c038809f1962103c2808404843f089c0018049100e018431d928b1fc2236410f8cc880bf1a6c02f4405924a3e9a113c4c50092185c1f9876f0eda101411342b99f56403c28b8fda844f1314a61804900c2283404f8635044e3e7c3e78f34844f0124506863500c218ec001822708b20ae4a1f83df0eba102466442278092283431a80610006089a22cc06100e2000c1c0838709da13cc1a087690ed6102464f8ccd199621dc91f87728813093c1328f2485730ae475942279982093c4608f2c80c30184024840908b23f4c7d184c5141a185c1f9809f0ede1db47ae8227080a3ce2204c049141a000c403809f07020e1c9fc84091f463d4431886331f660d0479683291b1110260ba8379070e0c7437886611eba3f4c1138f390c72145c7fa42278496145c3fb8ff50c6a3fb2043c7db10aa34ba038c4c50092283430c809f0ac2155c043822700e238c42f88e25097218dc70c824f227901c6001804913a219cc1c583790552131402f8049141a000c403805707e615842ab83870aba07bc25d86af00e204bc05881172506042c78b8152844f012426281b18a22283209cc4c91bc9021e03f8061898a012450680610c5e017a030c465013e000c4d58cae80bf1314a61404980be018426284cd010e07bc024860b1eea10247d3847f29861dbc3b6862f14ca17b2024c0871c4a01840438f751f4610247d3847f00921314266809f00060e1c2ae81ef0362398c1138f2d049e222c4da8e8d00e204e2113c061098a530c0018061098a18520d8c5f51192089c0d88fab09a23a320d8cf2d13ae06c2204c061098a133428041b1849e06c210fc2651eb104e609780b125f200ac0af819d02a50186043813900c219cc204805f1f46000c3058e2508b619549e5827b043e3eaa02fc409010e3e8c043800307020e1c7a88f9f09ba171c31886330c963ecc79683410e82) (ReplayFast.packedGroup 6 0x2068f78667048600fc3509179119a09ac46281431e0900fe3128432805300d42148673000200a409e849d007d00a61b182bb093211ec05486730002090c01a842900320fd41f983f706be15940148141095e47c484f82712786455c04084b1218505060a08034810300e414a8f6f0fda2054961805d0b7605f48b64029806a05041fa82bb09320fdc3398001006a0d8c1af856508f600bc1f480810b321654258859b00524274860803b00d202b40d89109033e43740a2811d056e241c2aa41b1833a00d2014c429006a00bc05485df0bae09c432c80290d1a177c2f4819d081a06c49cf8733139a3a940f2440d8376103414a89e4881b42842909076805302a401a801908524f0c138802108f600bc12185e50bae00a42f483f307ee1a44148844500e20a8c1c193ab032e067c92f83190e0606ec21280410c060174406881510a2217499c840d21a613dc8be4445875a0e840f2435f8bca175c3b483790716000c1518690810302a41218035085200641f991b5212e115c13893c3226645b48c5808106bd0d8e15d83f306c6170a218c19f21ad0d8e24c802f085e115c26b83f3127604741afc4b121790aee01a81410ce60004214803e823f0fcc6928fd2807f175c22482ba805f02a401a83f3235600fc8b8826f239611048e38141006a02a4121803f22e2463c135913904de472c1f991ab0882471c0178811118e180c7cf8f9d0852047c8e6829713ca0a9c15d8f9f1f3a0fd41fb847b09363c142b284af239d047e2148035015200fc8b8826f23960fcc8d58441238e090c8c7826b227200bc7cf8f9d07ea0fdc1af89e50576127424c868d2132159408f859907ba01b43dd91d486bf17942eb8291052a1a4c24e9098805f0fcc8d58603008200640138f1f112e00bc84c829106c5047e14a8813250a204441785df00420b84157926b033e0c9486c830506bd00fe01f80a90852463c89c821d0486047c13a4363827a039c24e91cc823f047c8ea42bb89aa138208fc5d70bbe196439a83f323560104a0b875523a2474c19484b6807f0fcc8d580a9006a09c48e58441238e050401f406b87aa0aea01fc429006a0fcc8d580a904e2472c22091c70c4217d48c78f9f1f3a090c0ce819f09aa440486c84e100d6452c193803f08f6206c40f885124a61ffc45b840d023e13d427185910bca177c2eb85e914fe19042d2873f0a462272054c4290bae177c1b184ad06c60fcc8d58019004200d421480a9088205048e343638852177c2eb865d06c5102e1f99323226d0d8e00c8021006a10a405483f30282046a0a1d153052e47ba08dc11b236210bc8f0411b886a10ac8da408b828202a201ac4290bbe175c1f9844509ba197420583f3088a137421485df0bae196439a853b0116505c3aa80350f16050c136811b06c60c1c8e8843123750d8e205844507e640cc89c411b8a220fcc22284dd0bae177c21486590e6a14ec04594170eaa00d43c581430236131420587ad0f4a09b41b18a1702da25b21b1c3f30a1e068418f81810a7a227444f92172436116c1b18a0f0b5625640e6898288b728d42d58963039a263a1b1c9d5148625c42d581cd1341050e205844507e60d8c8e991d122e21adc42d83290c56050a1b1c431237a46ec8b686290d6e216c19481439122207a01ac3f3088a13742eb85df0852196404594170236120401a844308b614043dd403587e6111426e85d70bbe10a432c808b0eaa505c29d85110e6a090c205814309021994010801906c61eec3b880350a3a10c48e991d10d6e156489c90cd22e20ca4515451d88160fcc22284dd0286046c2628665004200648d591bd23761adc2ac9133219a15cc8b68309065228842c4851d0ad24ab49ca84fa8ab300cca078601060e204c46d86d6806b0fcc22284dd0bae177c214865901161d54a0b853b0e6a090c20581430cca0c9401a91bb0ab227d4899455987e646ec2eb85df0cb21cd40108019219a0d142b983090332435a01ac32507e6111426e85d70bbe10a432c808b0eaa505c29d87350486102c0a186650042006401a843123a6474425b9139219a0d148b888a5033243621b1c3f3088a13742eb85df085219640458755282e14ec39a824308160f742ac832506c620fc41e927710a216bc01a843123a6474442d940f22e209b489c45af84860fcc8d591bb26c245b413691330066503a2acc5d707e6111426e85df0852196404587550a76102c014802103a6076c0cb85590b5e46ac29091bc8b5f1114205843123a60cac4ae4573a37a23448b64559881611141f99101086243f229dc40b088a0fcc8c78431231514462f484810bae177c2f28a7e88171204297840a89bb36ac21d8451088e46b2045c3f3011510b621684392091110e37485588237046c22144458852177c1f9853b088a5144288905a888b0fcc29d85df0852137421684450a22414a29dc4810bca177c2eb85e90a7614bc53f453b8a7629e41f983f70a1215fc4b6455987e60fdc9ae453b87e6022c82e84dd09ee407c21485d70bbe0fcca28905b0cb21d54828905f0a420664811452b8a5e14ac5394511a82e022a280c1df09c113761f990470852175c2ef90430872412432c800b0a2e412a240c3f30cca120408d84dd085a10ec70f84d489db111482944dd8902046c1f9866509ba388c26a44dd8902046c1f986650286)) (q (ReplayFast.packedGroup 6 0x841fa802711de12e2215c5a5084b21d44514423891a0f82206d2171c95102e801833e87d315b42b58a6a86ff15ac4b043638dd61ebc4e6434587a6384a194c16f04e10b86368922e857b035c25242bb82de39a215cc59902850ace17781e8851f48944ec41b1877a06c2138c3f307ee4fba135c585027e08fe1d881b884470e7ca2441e98dd60eac18e41c385de0f5487641b187264db49b9417d8f7a22d20a1c769034a16149184141835e438a09ec92f13f20b5451a413787920cfa08fc205063d046e1de902e812f025c07dca3f0183076c4b640ad873e500a04bc097142e02b407d80ad08b20e5c060894d06ae4c0c1f089d912ba0ef44a4877f12e902b6033802907e60fdc525895f04c215b40568a49022f227c90d89d481f70e5c04b80c101f615b41f983f708b2098408b89b90b12275492780a8822f0e5c1ab89d9039a266207dc0670052292c50a845913760d5c98183e113b2288c1de89930efe2a1a060c09700ce0fcc1fb884d243625b40608a1504c2275453940c192da213c424884d24360fdc2b68f8b0d8e4c4c2c480a984a6169a04bc06707e6025c4b2856d0b1202a4426884f243621247c585a70d8e14a470b89628153025c014895f08b225341cb80a906a24c0a04bc029039a076404b8987122211644bb4097812e0fdc41d81d901825374a23852908b20b744dc40c1877615b4a3f81890151025e17e8067012d02b6a6e9464815302a417780ad018211644b682ef05fa0f740338019034a0ea40b68a47063248640e686c70006076491482b91582245446182dd12390306033802907ee292c4af856d0b1620ec52394dd0d8e1152056c2ef005217942ef85d70042006401380c112be29640d283a902da1dac05693e3063242c41028229051d030622c80c101f307644b640c187ba03044a682dd1219030617785df0bae008400c81a5075205b490c8319000642c491480ad092a282a056c3d51fb102a60148a1d12ba11644d682dd03b2248a04bc1d90571020626485a880e31bc470b40698f5e0e941f3406780ce13642ca80690b7215e44b6406980ce136404b859507ea12ec2ef85e500e21acc15e81150d3603bc1f9845f00d2175c0ee82270eaa06741a289751292070c4ae407180d2177c2eb83f30f5619649c4865a80db29bc2a089f080d30fcc03384d908b9019e0148a50807f299433d89e480770f2c966403587964902017c8d50fea03ea014c029006a0fcc1fb806d0a56067c285857f08fd00a601783f30052046c21485df0bae19641f98035015200bc014811b04de00fc8b6803b04e2102c12180f9237d00fe1f9802f005202a401a811b007609c4205826f048610a42ef842b008245d4037803f23c6174c038941723ce02048f2403f805e00a401a80a907e6046c137842b22ea00ec138840b0486325440688510a260674882403ba31610ac8c94029807e02a401a803b04e24574017806700de00fc054802904860fcc8df91f9192a01a440690c710a24ce42474067807e00d4054803b04de45fa01fc03b0bae177c21486590eaa505c054803504de09c4014802f04860fcc01f862d00ce01bc05680c1103649dc08b9133231646ec2fe8df8822f02a41218035007609bc2eb85df085219643aa802f005209c4a0b803f0c5a019c03780c1103649dc1f980ad07d217ec64a90b5224a45648ad86b7065212cc0f4915681834ce411180c1047e466c25990b8818347ec25990c4815b46dc8aa80c1233247d40208081899a08fa033c02f015200a401a803b04e209bc2ef8429282e00fc316824307e6019c40d9277010234648db4081805e02a40148035007609c413785df0852505c01f862d0486019c40d927707e602042fe829703fe01a42f7918a810300bc0548035007609c42ef84290bae19643aa819d037501a614b85c8807f459488b917b22fa0a5c18389e506fe285a01dc03f005e02a4121803508520fcc0a0803b0c3e10bc85e80690522020489985c122da4f942e1893b259e0b6c0ed8a3e810301a401483f3005e00ec2178297236d01a601783f3007e00ec21790bd005246dc01a81410152090c0409133015a225c017802907e610bc8db80a9006a01a48de8521033a43f2056c3f3007a10c2040c5f1005e10bc30f8429006a02a412183f30b82462c8b682b300ce279440e88511e0e20bc45b813d142d01a62f8861f048617a41f9880d24ee232c45c88570c8246e439a92d7237d00ee01491ef007e43040a08069213a0a6401d406987e646d401491ef0bf600fc8608429006a050408f8411005e02a41fa83f709aa138423d849b0846159425791f1056e020201dc02f00d247bc1f991b5006a10a484e803b090a02b408e8f6f12321f9c15387ef0b8203ec1599178807f05f401f84b323e100fe014817d23de199c0178625006a04dc05482430042009c0d882bb022e0abc35088d5007e20cc8bc82e104d6050a15dc1b103a628fa0d8c035026e24ec214811f07e610440d882ba86bf1d4407642bb87ba12c491884d5252207920d8c11505aa27fa0bec021006a04dc013817d022e24ec4ff81d305aa28fa0bec02f085e0fcc0be84b3237105f6157802907e600bc21791b70c3e00d405482430cce05f48b6806f12ad05f61f991b704d608a48c5913314560a5c4f28e0907420e9c51f834b142d04f617083590c81) (q (ReplayFast.packedGroup 6 0x95c1bc83870252539c031412980063c3418383051fe2507475d40d384663e8a062c30510bd02fe0018379070e3f12019c0031e1a3d7412b8379070e09f4019831b1fe20c1c648813d00c7000c786825d18ea0a5c14a83408067000c7868e3104fa3d7412b8fa3089e018c4d880d303063e1405f8ebb00663fd40cc863e806700640018f0d00661dbc3b686390bda18340628fe881a7000c7868f5d04ae0e2c1c08f3901a63fd43a8904d0c6a04a47f64183803207c43b7876d0c26060c2f643419cda44c47f4433d80063c2414b87c11a4907de138829703ee3f5a194c54f0aba106a15ac0031c2a0a5c71a427184e23f0a113c003056a089c78842b5852e0a54738425d80060e2c1bc82a32262056a129c5fb00820a5ca5242278532394a10cc0031c32385471c82191c6906ce10f8227052e06cc4158f3c844f15742a7850900063bd41bf82b51a81087e2ae854f0a1231ec68481b306fd086614b82b519b106ce12282591c3106be2a7855d0c12133c20e414380063c5414b8ffc82530b0441540f983663fe40a181af01f239240018f2102523eda0d9c1b320323f9428b8fb6836700640a18f7100063c843b7876d06f20e1c31880fb07fa1d4c00585ed202e0c6c1838a10835f3dc439a81af01f640643a08fe4835f10147f241439f6e00640a181f101f23dc40018f210ede0e2c3b68379070e06bc7fc86330bda181c30486051662405c5189009054a0c1c14b8cde835f050c0018f2101f239243b683810ed60e1c0d7834302521cd490741af80063c8407c8e4902860cf4723812882870c947b880031e4203e4724825d1e923edc9b08821068e313c7f240fb8eda1dac39540f99fca067477885191f6d034e1c083870e0e0d0496240c180320aa415280b124d102a601482a480ef00641e8828505de48a477981ab06ee39ac01580772651025e1c183750631019e00c80c901a500fe00c8611288100a600c80990105009e00c8725120100662568019133100860b6944e8033009c0338a83003212b407d83bb0b1a03e4010853d113a485c0e080ef07ea0062013c067043e2a0a00cc027095a0064014898680332a5c04b8ad701de00fc013801900ce2a0c297853114a900fe54b8067150603ec256843328b2240c424803f0a7a131425e4097803206bc2ef85e90e52009c0338a83152e1c2452a852f012e24fc0ec896e812f009c00c8a5501f62a5c0338a83007e132c29e889d242e16ac5a28e83030203bc501934905ba270a013c027012e00642698226812f019c54183f307ee050a013c0fb00ce2a0c54b84ad0866025c26285a9113a484ca659217004e16ac28d80fb152e12b40338a830866025c26285a9113a485c90994cb004e16ac06080190f7a0862013c019152e12b401340978032089a013c709133900660548067150600642b48097036640f4013892f09622774269842e812f025c1f983f704c2110a00cc019113a019c54184ad0866169c10fc96d0652094a054c019113a00a40338a83095a10cc4af8329149215a405440198052294407d806715062a5c90994cb242e12cc2d584ad0182116400c821f03c9116603380c10f76146c10cc52123a9006607d806715062a5c90994cb242e12cc2d5851b0a42116400c91d52272463c10b82190eae472c12f89c0843347441838a16842f1baca3c4019876216142eb80190432085c0b686eb214a5332259c4ad133112c616d80fa895f233c3e340378c46151433484fb09f21a840a286b7119a4de43e185f9006e1222221c44312e10bb61768844895b07344b644a58e12516224dc7070c8512663de8894891b504415b942c836740f401384df03650fd601f83f5091912563d7823a891f0ba4472448d8b32130a242c3c92809120629b948888ff0354151445b87424bfa22bc58b010111563d4888488931ebc26044458ada538a218c26904be40b21f4d07304ae096c122916686ff000c7848efd09de3c6215ec7d30ef109c600187c482b70e2c0ad41af835e28b438b8a9a839f44441269026828715ac2b4814306fd06d614b908683670fd41f982bc835f1c34516415b80060a920a1c26114b505061d5945c827b056c35a403f807e25b2036c3cf086100fe0ed81a504e204f4257806d246215fc0338a8302861a6c01485e5035e0fa42eb868f098a0fcc3dd81cf147e0e5c0d9803f23f205048e184f114fa162c59041b384e204f42578143005217942ef86b3035e06940369231036a06cc2eb868f247101b60338a8304e204f425781430d3600a42f281af07d2175c34784c506f20e2c001806d0f7640240e782a5007d073e52194c5153d01b61f481cf057201b42d484338b1616344d1406d913a227c909921b12fa51ac0368a9e8573000c1c58379054906be2698a50827b076c0338a8305721dac0d282710bae17a41f98433095e1ac491881430afe06bc37d81d9088a46fc2ba813c888b2a3429b8a7888670ae43cc81430f7d10c61d2907e84e309c4014822714a110be1fa83f30b060384252422787e6089a138c69b0bca177c15c86b30862030454b8999005251ac481884914a2019c541858907e6117c051819f03ca09c421780a888630fd42cd8115097510be2b48a78857b160c15e422788be177c2eb83f3044e117215cc2b912d9008626280208573025c15c8a90804f15a44b140218b32) (ReplayFast.packedGroup 6 0x17dc0208613283a17b418c86190c72191445c927700c632446b58203046200f46af87171d89018e00c80330eda1dbc0f880310082184c2f6941d0c7200e403185171ea20c14759406381563db2020c019001e00cc03080390062001c0f8821d0c76000c3b7876d06f21dac1c3831b0082183c2f686390eba32c46ee8d690b1e08c403185191b16145c1e0848e8083000c1c383790636003c01980610072001c31d80411ec23e9c80083071ad21d7428c88671dc9010600785f70066018401c80070082018c0a29311117e0d1c28c808503323b4a042c307189e3bac0cd8e3c8083000c1c383790636001c14b815b19bd00e601880070066003c00185610aae153c2ae8f091eb217dc12f8f9f00c24c4445c927725763adca0e8fdd012a503c0ff80390f3644c40424031800e00cc00780411f02000c7848f5904be17dc3b687691f3e0184613931105fa025445c925324ee00c402e84eb0e061834042c2971fad01060038033001e03e405f85f700c201047a68f7504be4c4445c88bf24ee0d1c95d8519189e3abc76a819b1c41010603080411ea2096c30f814927423874755819b108101863b6876b0e6a483c03040418bee1db43b5874904be051c04280c502923ebc06880410bee1db43b4925324ee00c402e820309d60bf4381860d052e3e9a062c5f70ed2389471e8c2726220bf445c9253006213ac34a8751084d021612f80850189034645c93531f661d4490740c5a2820342042c25f2282051c3a485f70eda153c3b4855d184e4c4417e88b924a600c4275819f1d860314381860d010902fe00185610aae153c2ae8efd2782187c0018ef90e9209940a493a11c2a067c75340859d7e3b1430e8252800f003c692800f00663c3c00386c701f6000c2f980851e12097c04a8f9f0c3e4e447cf84350c763ba40018f09067a07fa042c0070d8e000c1c383790636114421c844b1e0202fc7128f9b05ca3e9c0018f0104ba0a5c67340079e1e001c04281290872112c0a1813d107234920a1c43900321dbc3b68d251f5e3eac30992e0827b04a43a484390006186c6928faf1e02507412f8eb3263649ec95d41299fba349400c80031e12097c2fb81f10ede1db4309941d0bda3adc30c8639257601849c84033801e00cc21e800f0c76000c0198279081232ba07dd03907be3d62019c00f0c7603e4001840904ea03ec6578381070e067419f80030c7609d42048129027a0e1c0258381067e1db42a7876b0aba1ccc2e88032825318ec03081290eba3322094c04b04ba18ec001876f06f21da41c3941d24b20c641948f0f0252089c24b827103ee4b7a094c76b18ee321c63a8717015503ee1c0838701f2003c0ce833f000618ec13a840901f604f46928128827b1dac3a8872c82531dac65a8381070e0cfc35f8c9881f70e041c3800f033a0cfc001863b04ea10241bc854f0ed2157418d850901f632643c68f691e820c9c77540fb9a4a003a062c7510d2a4c2c28540bf812a10e403140959eb20c1c7ee40639f5e0c1c7a84033a77e107a007c00f0066018a037cf4d060e3e3a031c7690eda03e4031806f00061dbc1c5837901f602fc09486090c0a0a942ae854f0a12000c3b4813d012a03140a18f091e323bf4223878c818b15742a785090ed23da4062878c8287050c14b8fd71f1240042238b5a828731ec63a83071f1e111c7ee4095827a000c70e8e15056a025471e413d8006054c70e82571c2904a63b6876f017e04a42f0865c825300643b6876f017e4f2c3b4806300de17b4319812904ba06bc09e825d07160e0431982c10eda1dbc05f821902861a5ca0d82271902054e001825904c63be20a1c63307160e04160876d0ede02fc2b085571a8632bc25c84d705a504a61c593cb0ed21db4031806f00061dbc2b083790aae1994094868f0d224484151412987160e04160800306f20a9410f81b3028502fe00c949b017d03ee3b487b701f103167ac8f4d088e3872031c01900061dbc3b68379070e0c6c598875700c617b431982730cc1018e2f0865e8067003c07c80030eda0de41c08769070e06740cf831901f6011409d93c3067e018c019814500df1d5c980403380de00cc7cf8edd0a423f82037ced31c863db2019c00302523b2c76c8ecf1dde031403780328253146c28c8fb281f7000c1c38379063203e43b7838b0ac2153c3b4876b0aba0a8c09e822701f604a44e3850b02a6181c0a28cdf19c60fec7c08f8f09e63aba0a2c003028a3be478c83091d4d054e3b4876d00060e1c1bc83190aba153c28587031a220dfc6738145a5960c1c1868eaa827b181434841298a9e15742ab856124e60e2c1bc8003054603e43b4876b044e2e9407dc4ab09521824025841f0b6e3cec28640d38c6609bc7e440c584ae091479240bf8c9a433a055c0031e3a0c1476240638eaa03ea019c74126cd003e07c800306f20e1c7ae803300c64dfc13a8075017e031418c801900063c3475d803d04ae0e2c1bc83870aba0674050809b1dc2054c7e981450056003c73682a3052a07f466f8aeb102604ac3fc8fbf02ba16dc29a8ce4801f02ac7e98ebb00063c340f380b11d2e01940078f8504ba44c41948fe9092e0a5c7df812515d503160cf8032817f00cc0018f0d018a3d72031c03300063c347ae825700c63e1406980bf018a324205fc0bf0065018e0018f0d1eba)))) (q (q (ReplayFast.packedGroup 6 0x4b60968f9883af3d5c7dc8e2b1db63f7c096826306562b6a0d6cf67035a3e7476d85211fbd06b60d690130a2e3eb20d6c1ad1ee630dc86441ad8a32145c776415b87960a140079211073e001c187838f013204cc06c90d1040a06b40ad8c2908c610444e48b8e82b70a140079211073e0f2c003830f071e02642a881330ac6128c8688211009a11940ba841e82670f2c142800f24220e7c003830f071e06ac0d691eb026604fc889400f800e19cc0009229079606b4142800f0ba21a2c09982bf02b64dd40ef801a82ef1374a49843f02cb10b4821415b801e18140cf8e0c801f0f2c00386730002489c1cf923b009a0062003c3cb073e0f9c1c387690eda0e2c3b78003000e0c6c18c800f02b60a8c30681650df639f43ab868f093a4c5a0b2c39f070e000c18c83cb0716003c15181ad1cd60c6c0ad860d07ce001c3b7876d0ed21dac378850702d2031401e87b503ae16dc0b289471f8225ca0b2c0330c5e1172007c1e3073e0e1c001831906361dbc1c5876d0ed21dac1e583e702ca003c16282bf007a1bbc3da4165870e0e7c001831b06321dbc3b4876b07960f9c3da8f3b24b21bbc1138275083605dc0b2841d03e2102220ec38b083a052415f441d8ede1db41c5803d02920b1213ac0030ede1db413a937f045a00ca20dcb85033e26aa204c3e91349101617780770eda000c0ad80950635006e00d801101c90e0629690e0867b269c0df415f80e249e47c840bb851a11ca03ec4d726b100de20480bb03b6360451382d505b60b746968cf3193e0a141c48037075a0a8c6d18207067a312c0af8149005608ac161869b1c5e0604048807c82bf312c2028d9102be39a219ec2850546081c1c4811507ae0b1401f82f90679035e29784cb0a7902ee05d81dd1b32076c6c0856d0ad636846c880d707022c9a05dc1db1b0202ec67982db0813076459340bb83b636040e68c4b077606b40ee8d9901aa39a45938d9105aa13246969433006e03bc6d180bb0d3633a2202c1dd1b3215ac2648d2d0b1a076c6c083bb0b5250cc44e80ef2632484c6d187910d3602ea1fbc6b125f50fd601c879e87e7162416943df8b1a3bea0bcc3b10b0a05e4a4143c188e20ec42c2868d246a0384728886524950e0616a82db1a5a33cc196c68d1c9d09be2c585690fa6275201fc285007d087e1429261007f0afc91c803f0545049614280cb021a11e201bc2850d620f643b582c502260434092876b07b20a1435882c50226043410f80ef075a0694a298b27245a312c92d8d61065a09bc734921b1b2200dc6cc87a70f5636849f38d9e84df0eec402884d038227642c683591b321eac6cf421f872635845e681259f62087a017c02f0d4102ee69692fb1b020a1416283d718960b0c09282dd0242327c2c9856b0b522274909878f0e0e485c2d58037094a146c6cf875f04de418201bc3dd099215aca1980ef01ea0b6c6968cf32632368c26485910ad616a444e92171b020eec0df8185286603d407980f1113e21f443992130b3e068c5148a250ece1e2ca35878f0f761ef4311870f0a36147c949846b006e1a846ca88cd26f21f0c05d8403179a12241d8867325550dfe32b928a8683103c6c4433d80560524478432d8ed64df4474403788da11ac38980370d42100425743298d561a94019430d8c621b0401943098b324ac204ec09d012600aa045c5db05de17742e8808a860f0ebc9e8922b24aa1a0c01940398c6a4954335803885cb1c842cb42d38ad2169a15ec3870ed20de400183190e050ad60c7819500cd09c62c694850b49099635c87510e5d097639793e30e51096e0288e7d0842184c3c44253886e4f1a00cc0190fe5088600c8220848b0064818423d8032402a119c01911f1042e00c810a84630064a2b422f80322d0a10fc0191d31087600c92ae84330064766420380324d8a0ffc0190db907f600c93ba83ef006478b41e780324ec207ec01901f9072600c900c8367006419641af803224020cdc019261d060e00c906482ff0064117415d80323ffa0a9c01920d5052600c8ef6828f00647b5414380323a5209ec019097d04a600c8ea081f700647d040f98032399a068c0191d15031600c8482817f00640e4409980320262055c0192881025600c817e81170064391408580321c72031c01924cd018600c948a80970064a26404180324bca01ec01925c100e600c92a6806700642f6402b803200aa018c56d0b160af2007c04d2829001e007803300c200f401c80310066003c31d800700821d7412185610aae018c26884bb135601d40254063848615842ab84c3097201e411e8107210626aa020c019048618ec3b785610eda155c30992e1008201ec25c89ab0097012c0454041800615842ab854f0aba010412f93c10a323b2a020c8411ea1001e01880030eda0de43b48387000e184ca0e83190df9001e00c8031000e000c1c38379063635a40a28055006607c4020806300f6487a031c00700060e1c1bc831b1ad21dac6ee803d0702018c1a18d8b0e2e0d347b640638ed600cc3b6920e80830064018800700060e1c1bc831b1ad2051402a803303e20e0401181991ffe31746c68381000e1dac6ee838706863f9c6c5403d807200cc00185610aae153c2ae803d2782000c28b85191e3a219c765403d8032003c01980610062001c0f880030ede1db41bc876b070e) (q (ReplayFast.packedGroup 6 0x1be0378330871f162c252409f8c72027a1c2c43b08590c360018af083eb07d4186438187924a22024c3ab00910d962c0947282530df4094434d806e2f32172c7ab05c90cce3428e648663000c77e43278006385218bc0031e190c3e0018ef8860b18e474742e986f60cc2171c3a925a507261e881c885970f6480341e787aa079a00bc01725b9051e2f0814682a70f540a94129871604a2155cb9504ea076457042a3874a0f3c150c7a907ea115213ac56b04ea32e214cc7a5000909d62b4827519810a5e90192a126dd0a5698a884a851f0b6c641427584ea076c5ca427584ea0aec5ca4275994a0b6c64041f38dd20ec40b792ab1c1e143c89880e283e315b40f88ae50ad2330ca608b9903b605bc6548e6905b632120f8c56d03b22e620f7cf9113a201c20ddc4230b4d06b60ed896882671da49e440e593c6007e072801e825b0f641c7401f92d207cc0f783ad05460384a5c85e70bb21a3c00f8936825715c49f640e583e607bc4b4802d875a11fa012c8a71689007e01281190ed204ac1d7801f247606ec493401f823200b41f1801f03b604ca016c02d07ae0392016c0250bce17842ec85eb01ca0f4453f8025023207944ca812b005a09d409681ad025600b4096856b051d06b62c681f10b52227490b9213039e2a4a096c12b025a0f3c9d9412d82560ebc01281190ed207cc0fa8927071e0f64072ca3b05aa27ea016c3af03e607bc34680e1055500960ee8119004a04cc096402582321ec400b8025025a00b40d680e4851f287c5368fe7131104b60f981ef003e04b4016401f83e607bc1d282a3003d09d62648a6084a714a4a3f4249872e20943bb423f8ada0e5c1ac828f0d9d08be2b69445044f493c93141d783120e020e7cb45250e51aa0dac53705a505de90d946c82b715b42d341378b161e42095c119003e00b2071c585047d02661f088e70e9d020e00f815b005b28ec0bb8936803f07d40f7801f06e200b418c8083003e0f2c0ef80e30132246a071c9a9134a0b3c4894083833e526a016c01f079a00b40ed8946805b007c1e583cf005a27b450482cb138a056c1678942805b077c041801f0792076c071802d139e0b3c49040e393960b3c48f402d83be1d9c0d1801f076a0ba407188051d0600b448b40e3803e0ed49f4894e8107007c1e581db12a900b617481a30ece4fa44028e8303be242a00fc01f13c6077c0ed85d90ed2179c00b802501c61a44113401f83e607d400f83a50255007e4f18137005a07cc00f81f5071e06940e78082805b0f941d18137005a073c0f782990369073e00b80250276038a09bc02d026e526c0e789a503be026448b41cfa9360e8c00b8025137e0a640e781df01c5073e0f881ef052e073c125907c826f07cc0fa812b871e077c0eb402d800248ec016839f02560f94117824903be07bc48b819d03f204dc490834d2259092609581ef03e2179c2ec8691049108be0ef891e825708bc4ed812a845f07c40f782730257077c489402d800248ec016949b013226fa016c3a3005a02644a5402d845e0e8c1cf839103de00b40959137052a078c0e98252805b005c012811901c607c40fa81ef014e102c0f1819d033e00b45fe84cb149d00b60f881ef226e42248479075005a41ba117c3a3002e009408c80e3073e0e440f881f503de1314117819d033e102c0f181d304ea4214845909120f200b4838427583e207bc1298295223644a487a832712b5094e4f489df05c625e2117c5e70bb21a42016c3050059075e00b801f004a06940718082837707cc0fa83a1297252d41c741ad8d1a0ebca5c417785b6278a0adc0a1293504de0f881f5026d050e32b875c8267005c01280e304764bba096c3af0545030e0dd8817227102ae3de925481330b644f1407986960cca01fc3d1050a0b140d283ad071e0bd417b803f0196036c015404d84524a22007c57715ed001e0268377000e0f2c7798285073e0e1473580c507ce003c18e8319040a12d404c90d103de01dc4e486b1034a069c5cd8b6d1fce2e2a026c00707960a141cf923b244e013409683cb073e0f9c007804d05420c7c3bd82851d0a1834003922700f2167c04480ab1de6031406f8fd5018648a434787b524ca23a2061c60d07960e7c1f3877b0eae1a3c70685db27ad02ae05882a1063e18343bd82850cd6030c606822e81130b1405582be80f3013400783cb073e0f9c03c808905423d1a044c3cb073e01e402680072452489c1429211092242b43c4804f246a16140ef808880f301341e58007244e0e7c91d828500f204b69088211009e0062044d2f90036460a03cc04d07960a141cf8e85000e003c77982a1063e183403c80e1019e037c250849d0d0a08bc062814321a202ac317849308c20fa40bb8b8e80f3003c02682a1063e18341e58007050a3bcc347866b010e031409880db00f2078c3ba407983c62aca026c00724520f2c9138285073e48cc151820f009a08cc086918280b714c45ff404d873e0a1415183cb000e4d0c3088e85247606cc97d80790069003e1428007073e0f2c0078eb106ee0e3a007c00707963bcc142839f07ce0bf41ee804d018a003c90894b904220814187831700ee0e3c04c805b21a204cc06c815b279610a447187350eaa06640d6849703ae1ecc0448e231c22148471f408984c60d944218347011204b428b82531f99) (ReplayFast.packedGroup 6 0x298c05c836683170f8c2c5878b0ece0ed41f5852f14ae076c0c5856b0b4229a420784d30f7646ca195c327001205bc19581d9039a038c05c8531133624f42c6852f14a60da41b38a6686d34974734855313ce0b3c1948a0086cf0fac1f7856b0992121c21285a8865714c454c432783b2076c2178a3d0b1a1d942b681a3064e20141f783f1106a227449c82a38b1a15b41dd943083170fc41f781a310520f1c1f4400d876e06ea004c96b08460dac531836b03b224e42c48009099215ac006816f00aa0fac1f883ef0b4a3dfc7bd90f2801b15ac1f583ef084e038a004c3690746076c211858900120d9c20840098b120e8c3b28009146613241f883ef039a16944c2889d034620d2004c5890b9a003400483f10b8a16fc2e583ed072e0d9c16d815b0546227444f888124364bdc29294450ef20b5439d832b03161fec3fe8801118a233c470867d0e32132435094c486d30ed41f583f1128229a454284c90b1215ac1b4815502de218453d4369876a2a142b5858909920fac1f883ed07de10142d2889d113e220443992f7090e1c1c05e89eb075a06e42bf81cd14f60da44cf4405876a2a142b5858909920fac1f7842687470ed42b6857114b90d9e3b2836686d7076420283a30b121024216836b12820aec4f581db05b62902204c36b0576076c20881cd081226121b5c36b081610460e6890e88170dac21583a306d60f8c2b681db039a261420889811e4e102616d897a87c707344cf436b874616241f583f107da102453d89410ad20f8c517836908161c1c50c92f7075205b4a24836b1105102e2b481a30b120fac1f883ed06d21c1c97b840b11061d9c43e8a9d09f21c843688a9886d315a40d1858906d21d9c54e85a7113a485c1ef88e9140d0da62b483688813068c2c48408885b068c204c3ef07e21d942b68827113e056a1d1c3b512622a1420481cd1322068c2198a71074610b2219c3b503b60aec51b82db13c110261da859108110e8e3b283eb07e20fbc2b786d5074510160ed840508470ed45404409839a2642202ca3d080a10cc2c483eb07e229dc54a856908460b4c545889f0f4a21f420489cc886716243b38a770ad20d9c217c1cd132d101615d81f3085e101449e82db13cd10be49c82bb085e0b6c4f7442f8b320b5419489fc885707344c644238b120fac1f88569036a108c151889f0e76529a1b5c6c7294d0da62c4842a86cf0fc41f781a325250a8e1f883ef0b4e0a8c44e836906ce20d2113c56d044e1b3a151c3f107de06ec1b5836d25250a862be82a284b7166415040eb8f7622d202ac3b10b0a096c071805501d61084307805c885b1dd4509442b87e20fbc9494427817210ac243442387e20fb497b925107e5107e3d3925a88170fc41f6840a80c7018c01584150a15107637b923487d30fa420dc51b0f1d10461f583f113aa1b54479440b864e50f2202c3bd0809102636384f8880b0fc41f6858f0e12221c9fe43f58d8e1de43398e3287d3068c1f883ef0a8e202c0df43e5872e27621f1c3f107da062429288891016392a1e6c70d077e062429343b583ba25aa1d1c87f108d0e461cf92e486f30bbc88a808528090d1e36394e2853b0a740734251a33e418c128918086770f4411482c107063cfa01ec03d16e5009690b921300490ca623883b106ca05e40d2857d0ed2159409581ad09ce03ec7f9432787de0fc44134317877a0e5c175856d07c21d043a391c129950c3e2b5845685430f3c1d2858105410c1e1bd923c860b19ac971413f8c1a19b4019401f803e04fa17bc01f07450a8600f82a08547007c151409d803e027215ac01f05690b7e00f83288073007c01c4245803e0c1a01fc01f007d022e00f808a80ef007c03b40c1803e0302033c01f00cd009e00f80268033007c00c4221803e0882118c01f0489042e00f810a843b007c1184219803e0872101c01f043107fe00f820283fb007c0ff41f7803e07f20f3c01f03ed072600f81e681fb007c07e41b3803e0c120d7c01f039106b600f81b28337007c0d74183803e066a0bfc01f0305057600f817e82a7007c0ae4149803e054a07dc01f029103e600f80fa81cb007c07c40bf803e02fa042c01f0109018e00f806280c3007c030404b803e012a019c01f006500ae00f802a81070cec3c2401f835a28ec00f82d701c9007e4df801f01050ae62b6920913a9087e90b9213258e50e43c7420987ae04ca0cfc19f01c5072e1048e08828b2744029850e827f1ebc1d280fc825713940e2409587fa4c1a037c75b00161d8202ec3b1298d00f65c089d516f500b61e89491050a0afc11a802d007e16f45ca402d85721dbc1e89261050a0afc3b6803d0c0a0de410f802d027626aa016c3d129221db49308285057e0ae404a8003005a0e442de805d0aae2e240a2819903962db202ec37907a21db410f82b90ede498414282bf007a1a2c3078605012a19cc001802d0ed652441c8823505ee1a6c1d185bd00ba2e240a2819906861c1c5cd83bb0b261e4c47f921b172204ac5cc405d850a000c0168291055e2e24001811900de04ec09f82df105a20c493b834700ba0c3c18b8327226e110463e42f787a20dcc17a82f70096087a1d1c3d1050a0afc11a8769075e0e8c02581a9264d0e8e1d7876907a20a141bb928f043d0e461d3840486630d640dd42bd8eda0af20ebc3bf03ad))) (q (ReplayFast.packedGroup 6 0x892122c7a5048909063d2824084230bbc1d7872701ca018410841c98afa1e240e4828985123d7a26dc3d5276d0e8e1ea9289280a14343d1436989b6117a156c16102e200aa112d45f044a2732011c7a500450a1e3d284c10dd61a0c156875a848b0f64122854928de1e7c35382ac84d308141344103850e040a120d22b075e09041d1836906f6152c95485090f05152e2a58683085a1df415686c48abb07645fe445389c6114a2acc71f1d11008e1d880050045115e14283d108ad05962ad84dd02c9155e0d283ad02590ce619c80d089d313a458145558ada4fb20e4c6e10de607221a3d21b068d153e145802a8a8f0b3461540c584361f8a027c04f01891516177914c80d70f3c03592fe8a871a243bd868303ee22ec0e4453b8f5a4d3a296c28b0a3914ae3639444871b0e0c1ba831c811f08d40478272862f1c5c3848d8285d721dc5ba407781f20e3403b40dd872e0ef42c582eb062e0d9c426921324360374a6545278ad206ea0a0c7af028114961ca839315d5148e264837884f308a413c451d87a24b9228dc1050055029611480a5268d0bde08382f68a331c2c8b0451389922c1a27ec56b09f914465b1854115ed143631b8ed68a131b6c01944f58aa63fca09cc13916c1086e27a811904350ab63d282ac887b0f4421e43a38b320e8a1f9c52907e50e461e4839082571db40954507850a16f2026c3d10099022e1e8808a867b0eec19e4077874e01da281c3b9077a0eec61f450187720eec61d43ff8ada0ffa200c02511390ffe1cb81ba87a710041ff83d289ff34c40e18d2889fb0de42a0867b0a8623d227bd4e117bd13d669c82cf19fd086e38282db19b1080e10180e280a7086c029804f01c5011e022804686ef3fac27b4001800213d41bb44ef83b62ad2126c4ef22d6093482044ef84c613ba27bc1310cb10fae133825922bd020e3b4945f0b0a020c21642f981e603c41f5403f850a198c9d6822d05f203ea01dc03b046a00fa27ac67319a911062b585691bc109a604b923284ab0814220425184a209a4820825522d513ce3bc84f187362f0a17cc2f90065049e278901d024e41b2278c121023a406a277c24b206913a62648d4689cf1b345ee44df9a720f7c62944d79b7214dc6e444d585ba3232258c4b10eb913462648bec899f0b545db44cd8a6e06ea261c56d17bd12fe2b48bd884130a1410444bb85aa352a25bc4c9082112d62558dc0896722ec21644ad8b3e12b20a5c3af0dce052a258c3af0c961d5c2168788825b1dac142812c895f0eb401580db02d606e2256c4e1207e47a210ac58d042912ae16a8d528953167c3df919c894b13246d644a3965214dc5924497a62a2c2a249c3bd113a218c454448f96d214dc5ab4489878e046c56344878ada15a45aa426984d20942229c6cd09f90b1e32586510065011e02380e281230a1491980911f62114a048c20501220b1a241c9d508ff23b447b921710920a8a23cc1cd18e111ce1c993a488cb15ac230c5691bbd116616a8d5481b7032c06d444b8ad2112a22bc2f50265114e065802a88a315b42b58dec889f15a42b58c5e889715ac6f1444785aa30ea010c3ad0041110e9ee940b0181110604b93df063d05761e7815c887f49742a9832881ef161407b443d84524e6a21dc681010910e611b813c855b48ac05f41c5817e53aa0a9c59907b6069c3b482ad038a037c06784e703ce054a06dc0db005510de07d82c4886716140b686eb29da26bc07140f7848a0f641d881a50ed2458c3d28433139a517c36d86e700e6066c09e850301ee0beca6480e288670ec43d289cd0f0e03f436d8432886b08a4a5742458f4a48ac12293d10867066c38f94ea86d31e941b4442f85be12e20b3c4e702cd10b6344868300650cde19b86c1246d02061ef9217113a16342b580808857064c3bf872128e910162028f04884f1dac238842591d21664a33856487e31f441f843d387d60fc21bcc56d0b52493c2a0410b874e069c177819307a624a4791810b06f109a613492b288470e741b544118b1a1f641ef43f987f2114a205c6a1119e0fd21f6c6d911b60fb2204c76d251d101646383f4801300243e643f5801221ba1f8c0090b9d0fbe004937887db002443843eb80121f2a1f4c0090f850f8e3d5925a84bb3a1412e43c187ea1dda0dec009073a0f1c2b685a919d2227444f921324361e3ca7187790d6e188c2fc8677115901ae114806b01de06f21dad315113905762cc815c87471e94915815c855b160491a84710d1a159435d8f3326b213fc3099281002a13a20aec79f0e36057211dc23b055a48d21b5d1d9249e06d21b4c24104890846108831a86cf212c44e88ed07c2056c3a3944481c31614346923508e20f040708e690a0e12aa109c213221a0512195c2ef1e7d059e0b3925c8543166415043278d8e53ba184c6f1044502561e785990612057404a879e84d7135c840419f8d8e51220c5c4711ca9052e344878881bb1ce43bb40098012108a066c4d31cf50026004896a81731bc471b4009801202e42948a768127024c0cf80cd01ba00aa01cc795007104c6303860500b9008e2cc85850ed206943d281ff139a517c12082450db61b9c09f82df0aca13a401180150296038c073826b026212f205cc327065602e454783b105322a5205cc32b064e00242c5818b02de07640f980e31272) (q (ReplayFast.packedGroup 6 0x6b416184bd0c663fcc9f04349a85a40bca5f834928fd02be0d185a7113a485c44f83c7285a40bc5a292c703d6199c311870f0a3e0fd494980af08dd0e160c0849a84cf1b345e7424f97f63f9c5e540c9849e099c8bf8fc920c102de145810108ea032405b42039c962f42066c471019904360868113040505962ad816509ba0e1427640ed8dde03b2260c7a5098103b62d2819b01d90c5636f83150b7d171636f813c8a43417c811852120a1017e82090bb2322017c84941af8d5206ba1f5c3eb1c3504a616182bf0c5e04a202fc05f2349169637786df0ea216922e1c20d033517068c1854f07064b6a2dfd2710279153e2a791828b6716cc44f45bb8b021e141898471038d08ce37c86e50359071e0d381c68407080c11982e28b732b6c43b8ae6863b0f5c0d386a900c20c722dbd4ad1ce516ce90d85b329c62e7c5d59489175d16cea728c048b4b066c7394555845a48722a6c39f25fd021e04392588a8f167c3ef45358ed616649b845138f522252240cbeb17e62fbc2408bc889f32ae427c8ab08a0714dc29a8dd689ff14dc5ff44f9954a108c55b44e987860a74a5f4491892214dc29a8dd08923378429c8dcc890b2bbc2118b32889b0b5424343ff95ea14dc57c43ed8ada15a46f8436397ba14dc5ec429d8ad22fd2138c54718a5061e6d981b51b81047e6938021853a0df401081871876355c08f856d073e09c40ed85a5176a0bb61778e9084e33f9c1e3852928fe40bc0c08707090a076c5d8411f84e20bb41b181db023d0d8e2948569078e3f9ca3f902f03021c1c2428d3106c62ec2176cc3d06c62dc2138cd5d06c62ef2124c51309d1061e010829d015b1eb4056411f977637ec5da402184e20df414e85b305da061c010811f074e1dc42cf87bb056a352a08fc5b7023e0fcc177889f2436511436389f7148e2e1c16e8aa680430bb41be829d04e216cc0c38503072e0e9c2b6873512fe30fc2c58021187205d47c886f11d221534785820529de0e0c1798c332852334c124844d120a19cc33385f910961a6c33892130066532c30c871107d9008601081d916e100861cb852900622b045b88673092200820c3c3a7186a31640c38d370de253bca6b4187830e07645d941879a7e0f1c0d189f30ada1d94580852907e6138ca6b902f285a51fca5f889f25260bbc38787130cd2061c0c280f110fa2ecc0b68e69148e34d436383d309f10bb614e827106fa16cc61d82ed1a710d861028f90823f0eec2b6852907e651fc44f818924362bfc5d8944505ba05b4363811f19110bb62b682ed0a52352c0ba855f0de2047c1d18d2d072e16340c484ff06790bb61dd947f030206240e18d2c85270eec1cb858d034615b43b2852907e60ffca3f889d113e0b5c0c4818524360d84a228555107e1b2414982ec87e315b42c68523078e068c3b2852909c600c481794bf252619e433b870f0e2603c41f845b38b6e0312138c271176d16965de8fe7176113fe1a88c8c84e307641be859f018a09c40f2829d0de205d408f84331a7a323c585427186fa4a540628589074e0a741be816d086639a45028c3d1a7a2c2c6a785b329a235240d183bb09c613242d28271113a227c0c08189030a061c90b921310fa34c427f81c12892357407886c70ece1e3ca1684f9106a188c387866907a5015e3788eb905e639bc47d83a91f2201c402b8299258207cc89880731d5a537a14ec5b905390c661be9294853b0df418c8bb703b216ec14e8d3a8b77167c0f28c3b0a6205b42c6856d0b4e227c90d8d39160e1554a2282dd018a19cc3638e3b19190c6618c85b983b62eda18cc3190a62354a18cc37d1876355418c85b783b22eda2a2c21128090c6669c8d53160e0eec5db831928fe062401b82dd05b60bbc646802119b10c6629f8569079a352c2a28036853b12ac58440b385de0eac0d2816d01c64f8c18c8e6b01660a72293c3950a4d16d60c4827a8b6715b42b48d4e8b630e5c1b545af8b02050217dc6c305f505a629881688b4313246b64255912a05d41d382548b2f14a46d94595873a47645fa43a38e420e8a2c9c5310a5e369a2bbc8771b01152e298854a86fb0df42bb40b9817236922bbc1d30aed15e6294853117ed15de0e68bda878b0f149fe8bfe86fb07441be41698a5235d20a7d2f502d2053c9c3457585a22e5228cc3530a3115ce1668ba88ae30b3468f456590ee0d322b1c5810d1a02aa2b0c53116c1152e384902e8a1b0b3457c4509975e21dc5cf437d86fa07345db443b85aa2c5a1bec1cd05aa2ad215ac6f11d2253bc3b0875b05e642aa031c57b00c5019e15a816300cd00560c790ea80230054008819680bb1a24379805c867f0df41c1833e809706540c7804a80fb0364346858100f90bd6080948c82c70bd40b194208703254413e437385de2cc432d93830c620e02055c3ab29da02aa01cc58105de00e4a6690f10a12013201cc3ab07b21bd401c426b8f4a1e1c14c86e926960dcc1b892a50d0202fc019879d0c5e1d6205dc58126b2206421d40398dc600e40cd9289017608dc03040398b0200e405d80e4838b1664083826a81fb0f643d28787038a03f41b9850d033602ec019450d8f4a1b6c95241c58bb61ab40e245098d021a1c07241498f0a4954306814884d71ac4135405387621614a30805287c30e0c1798088852b0a541f042258f7a) (ReplayFast.packedGroup 6 0x30c0b6804500b2018c1ff82d707e9016602c80c302da003c022cebd0df239bc17180450031016602c858d05ba0b6c6428c830b6231fa031c059018605b41d483dd001e167c0688567055606e417180d31d7a0bbc18887bf00c5034e2b4856d07ba167c6fa854706ba1ee48ce40d1a82203bc95a837b07060bbc7e840c387ba02d6009929480f71b1c75e405987ba02d2008c58900222af403d84bf0b4e227490b8e4b178d00462c4801100b102d60098abc815735fc6c38569062e1a6204fc3bf03120f3429f947e80f701ec1dd8589031251fc19e8569072a0b7457a407b85ba0b5c57640118022325c65381d7194500462c482ab077651fc0dd8189002101666098c17181630441db85268053062419e4011872a31da007c59f00260044007876900b203b40cc817102ea027c068872d027e030a008c09f001e03442cf81a10022076c07185850f7a0b8c055824d05de0a6c03d81268023167c0098059001e027c0f2801107961da417790af289244ec1b991150dc640440148438813f003c3b4859f00260164068809f02ea05b407680d3021237dc2948fe71939027e009800f0342027c05a4109982e14dc60d40b58b3e004c084409f8b3e0164177913b227e274407181e506e602d2007c59f00260164068800f0796027a09fcdf718ce14a42988fe71b2d030e81d8145267a030a007c00f0b3e004c02c81e502da004600881a0824f4dd431983ea82130164008c01124320dec1788108801f167c0098059001e0f442cf80d1013d02d60b28463171d003e17783d10b3e004c02c80d1124e07943dc816d148e0b8c0bd911524320af437d8ed11dc614749cd85d5016a049c0079067234647e4131941881db0bbc857808705590346009859f01a204fc96883d903ca05b4071858505c60e0c17980ec827f03442cf801300b20f642a3813f02c205c492d86b111d208748d0854f05860e0c11c8e8104ca3a7a0a2c2590a4104fe068859f002601641ec81a10d6223a493682c10706004490c41098022065c90c8c0d00f6453a068c59f00260bbc85780590ed6021c1569115227623a401480d081db3d6c35686a703360184a2a823081a730745c982d3113a484c5cb8b8b22c22e6a04fc7b507cd021e0d5852c80b30ea493e4033966e121459c401383a200cc009811500b210ac1eb81b70322066418f838d23063e0c02fc2c5057e1a9c13680bf0eb9016636f80ec80670734009803303a6167c08a8e748067004c02f83ab006601640db818d03220664043809f1ce61ab43538061063a0c7c17985c2813f06dc0cc83ab1d02499404f80d31e9e155403040d3832206341eb81a703ce06cc145825c813f0eac2ce83d71fd607d418e4087836e0eac1eb85c10dea1b8c0cd85b680bf074c2a3801280b3042408782ad28b500ce1778193215e06dca2d81090559005e5c583531719004e0e68ec1002603a401983131f4a0e240ce81e71e9e082c02c80170de209f432b8418802f00cc189801301d20e240f38f4f1f4a067402c86c7022a005c0e9859f04961204209801c80673e94019838d240d00ce0e980170626067404b8fa5022a167c009805f03de161c5f886ef0dbe0af40d681c708ee00cc043864b0039021e2c4875f013e094404384bc812f167c3dd4087898a04fa02fc01700262fc407481d306263e941c4819d03ce162402f831f028a11d40f8849b0b51017e0e985890e5a0c4c0c88fa5022a005c2cf87b901d20f5c15786c7010e08cc069809705924dd431984bd098a07c4203852f00bd034e0e986c7010e08cc08a940d1fee52aa043c475051e08f424d853c80bf101c02f8431240a145c8eb4013802e074c1eb81a70b3e004c08a83131f4a1eec0438f8304ae06b436f932d063e0e347a7830d057d021e18984711f4a166c08a83d7034e07bc903838306ea0e2c04b838d222a0c5428286af1fed018e8ce915d04be091c8f980d322fd004e00b81d30b3e1ee40098fa50e5a162412b8481063e08340d68ffb29460a3c03185a72402467439d80868903005c0e986c70466092a12bc59b022a3fca125c589051e018a094c26d025103262b68c04810f22749098c0710ee2f3a031d4a30b66169a009c3d700260454189818d0322481c1ba85c08027005c0e9859f0f720f5c363811506263e940c68191010e153c8c1801307060dd404b8e6b13a23ccc2538063098a0a3c064823c83e307c409fc13f0b510326a1d919d0192092c12b91f322fe45743059382802f1da41d5801705de064c8578e4d26120a2c11b82ad0639005e00b86eb09023d3c1898fa503ce07a47c180190711120600b86eb07560f5c08a8313031a06442e044758b120a3ca4f85a708ea1324240449b913a484c23a849b10ee0b745e3449b85ba2f8223ac89d24262ab455d838f90ee0e3c594413f913a484c2dc813f170911be2b483f309c64e5a147c59f282614c429487f105b6344a11ec23d28265064298828e87eb2b8c29b8ade847b14f444e9213047a04fc5718ae722c22b6a11ecc79190e31dc28c8c82827f0b6c5c6401787561da40e983d70b3e1ef444a801707ea03a408a83130712079c7a78f430dea1b8c1c181ad059208b411e813f0efa071a1fac89507561da42dd401787560f5c2cf81150626166c7d29207031a06440ce838305160a3404b85c10056445400b89d10dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x5b41d481a505de0f440d794488117004401c80ab016a05c40ed808b0b2e0662045c3d90ed605b41d481a505de022ca2491150b8905c600881db01da227490b8e4b1b8a4c541a640ed87e636ca05ac1db296502ae0b6858501c61bac10b81e929da47dc3088018807302ac0b880b502e203b4055801102da076401c800f00fe071c29885290a5e37542698ec8838f0e542c681c70ad215ac22084911b1e0d4c0538eb50679071e1ca858d05b62cf405381a103020cf4251827b06a604e20b8c0ed02e20042076c0ab01da0f742a381c701da02ac00881d9007203f42b4834d039f027c16d8b52838f03b41dd80ab0b1a00440e381b70b4e51fc44f921b03b206040078189086a507a0e3c0ed0156004401c81650ad2344c04f8cf082cb0eeca3f8189069903b607680ab0022076c01c81990ad205946da41998b1a04fc2d3403983b200e209fc89d242e392c1a64039807202ca07ec3950b1a169c45482db0fae00dc1008b6081db02ac00881db0a8d02ae00880ab03b203b4009800f065604fa076c07f0022076424781db05b6135a055c0ed002207640ed800f048602ac0cc832b033902ae6e2832b1fce02aa076c01103b203b400783bb1a420cac7f38cf10ad203f20dcc58d0b4e0ed41ca858d0b4e124c1a64199833215a46f9419987760e542c6941128fe06ec0778181033106de2b685691a2903b600881d9001e076c6828cfd065615a407641b3836614a47f38cf0836714a468b41358a5233f207eccf90a9633d2076d4db1a0100460088ba880d3533c6824011802600445be4061879601a2008c01101fa018409a80ed180606767f3834c81db0eac3b480ed056506667008ccd06a63b1c6d1406197ea00441d5806117b61ebc97f40618ad203f42c680110332077c1e5800f17fe300c0da889d2426485c79781cf05160a34116822b00c20ab41c6419997c20d8c5ee83c7205e5224a3f8707178e06049c24161858e1d72093c3c70a9503f600880fd024e04d65fa856909fe0eec1ca858d0b4e5044a3f88a905ae03bc0c087d717fe2e5476382010699049e00880130b3e04d408c812703c904d6008816103be2f6a07ec3d90f4a1bac09a80fd098215243d090ef0ec1059604f8d7e82c32ab4093c7a90a9900460088ba8821b14a468840b587ba151a008c01316fa30042c6801105fa0e7455a80b517ea077c39a829317b502d65ff836b17e9018e105802a802302d4031858d2946011c2d3889d242e0464008810d175e0f1c81792c70e0e06049c28189173d04362c685a7113a485c7258e61069904262fc80ae816b02d4031858d2946011c2d382db113a485c5ed8e4b07960d341778f37180502d61ec804705b604640088bdb073e4e9a026c54d03c9011e2948bf4808b0b6c5ed4011a946003c02283cb00c616342d3889d008e01340088c07180a0cac1ce827f179d0046007804500c6011c026858d2946169c44e88812426485c725936f17a600445fd404d8b1a528c2d3889f2436227490b839f00d605841014047a946018c2c685a7113a484c90b8045001e0e7c7258047175e0cac9b78cf4808f16340358b9e808b528c022858d0b4e227c90d804705b604245ef40478b1a2e84a478bad174e0dac5d54045802601142c58547170501165bd8b7f170216c45bb401185de01341c28898801f003c022801102ea4b0437b8647063d004600780450ed20eac0b280470af2003c022876907560594008804782da038c89f837b07063f44023810c802f4b446014011801e01143b483ab02ca004c031858d002201ec44e9217002e527203dc29d0b4d005e44e92172426392c9b792d117a500460088017179e2e5c1a88bdc802f005c1ae8355178d01661f98ba6808b003c0938175008a049c0ba80590332067405a807b1d7a1b1c29880c9180a538c476840d179d067602c80130a622dfa0ccc0590a622eaa0bdc56d175905c60ed9412824f0164061c5290a6237ba03fc5290a62344a03dc39f0186003a02cc059002601ec093816d03b62ce45638aef00fe15b42c685a7113e0d1c75e412780f62ad2069c58d09f101fe019858d158d01ee00780d302ea0114069817500b2003c009807f073e4ad4177806300f630145cc8bd106aa049c29f83cc824f2f441df858d0b4e5394a5f889d01de20dc47486b10e0e0ba203dc58d02ea15b42d3889f2436049c03d94e2824f15b40ba839f256a0bbc1c183cb173e0efca5f80ef1fa101fe0ba807f09862af42c68bdf0b4e227c451921b10da2e841ce852329c61de45eb8b8d17ba1b1c3398e0f17c62f5495e863d09960fe2069c059001e049c0b881db2966034c6c28dc72912151c6e540d381a616342b685a7113a485c007812702e201642a38e4b015505c60b683a905de4ad2093c05901a616340938bdf001e528c2d3889d242e484c602936f18121dac101839f02cb0bbc07692b4824f034c2c694a30b4e227c90d8059001e049c08441618b2a2ffa093c127073e4afca5183bf297e03bc19283cb07063f420a2c2f90505049e1e5839f0b1a528c2d3889f2436227409394e30d8e051417782230636000c076414584ce2f2a093cb9f05de3cdc95a8baf0ed603b2084cba129c6139c5ec40d380b2004c03181090b12034a084c1db18ad034e00981db01a33144612842318a9030e17792be80c7004c5be4059801e) (ReplayFast.packedGroup 6 0x1bac3b4875b0ec20ff4877845500e61a4c2f1866f07221cca009c00d06fa004c00c800d06fa004c5be401983b2076ca15401381920bf400680130a62013401081d91b820b542864013809a006417e800d0042004c2b680d101fb076407e82cd059e2ce207ecafb05aa340a068c013009a006417e800d0042130c166817a8027013400c82fd001a00841e180130b1250942d3947f113e062490d80c90752076406882cd16722c7c19394e281a32bb45778afb0a5653ba064c2fd001a0084026819702bd027e16680c8809b013417e81db00320034010809f03be05ec1678ab4813f077c17e800d0b12169c44f921b004250941cf801303b6006408094ef0d8e2a94a718b6280330bf4009809f03b20064024800d004203f41668b9f03ea2eaa04fc01300320bf40068021013e0b3406881f5059e2cda068c049059e2c7a04fc01300320bf4024800d0042027c06881f505aa2be2068c04905aa2bb2059c3c3284a51fc0c48b1f059a2bb200cc1df05fa004c28981db001a0064010404d8a6200ce0ed8bfe80332ad476f880912060f146014013801a16241be8019002600cc02680d103b250da026c00d06fa162400c801303b600ce5bd8b7f16de108c5c040138032004c026803303b215e2026c1d9294500ce009810505fa003401080190b12169c44f921b03b200cc5fb8c0517560a4c5ee4033832e2eb45d3832f1741004e082801905fa003401080330166004a019c44d2965004e17e800d0042041400982ef00321624a1284f90066291c16686c715f208bc57d401985fa00341be8021003201340bf81d929322dda0bfc04d003200341be942a809b00341be804d00330bf4006801903b20414010817f032f0b345ed417f85fa003400c81d9004204140afc5731741006608282fd001a008400c80b3a92a0b54a094019820a0bf40068021003215a4059814f859a0b3c59940b3803215a408282fd001a008457a82d519f9006617e800d0042041400982ef07860eaca5f942501de00641668aad166e05b4523854b222a1b8c59d82df016616647f9401985fa0bbc0068021154a00640d28585148e02cc0bf84f50a69004e0098569029e057c59282d51afd057e0e781f51b69053e67881f51a25004e1e1947f284a004c0c482cd163d04160ef82fd001a076c2bc8021156a03d42744101878651fca128189155503460688c5680d74dbc6e04039891a348200cc3c300fe509457c854b15f9004e1e1807f00235094a3f818915d900360098011001a07bc7c8820d041600e400c8b7c801f015c0eb400d8072004c00681d916f9003608083dd002205d4009859f001e003403581e4801b00340808039002604140068101038e00e4009814f0ada0b6c569414f8a6216241ee85a70a8e06ba006c1010b12071c0078039002205d40098c2f16de30b42b6839700d614c4a11800d1845041616d8ad0820300e4009805f98a601360ed8b7c8073004401c804d03de041405081011f2208340ba86f1071a077c00981e7032e0bc40a78e9102be0dc472e859f0f76041c02f410582ea1bc41c6810504564ffc15f837b1d21079e96081e906f60bc4a2583e081430284a4b419b9b8e07d46c2404d8336013401c81d9011200e40ec8ba88337004401c81d903be066c02484c303ce498c5ee41e7802200e40ef819b05de01241e8889d1e6e151c0f8419b807207640ef80fd97ba07d45e3408985ae2e52026c011007207640ef858d02ea167c0508089020203f41dd948f180206840c085ab242e0132080c2ef04524cd485793db0056040414585bc81fb130c2c6809f019216a42d384c50b2606840c080fd033223b490b81bf077e498c6c14199873a15041e08dac81fb498c6e340c9913a485c7258d80813f34040fa8cee8113077c0ba86f7112a4b0444d83231f1a0e343de837b05e60bc4106819b01120bd428d404d86ce2ffa01cc011009a1bc47c881ef0646083401c80199cde00648a440398b3e004c008804d03de07947c8820d02ea1bc41c68323073e0f2c74882f305e200e2043cfe717a1013600781e70b1a00440ba804d00d6021c04f80c9072a03f42b68da103120cf41a982db16cd03f61ca858d01fa16a4931852f098a04e46ff8b611bae11fc1e0413f85b62d8a064c01103ce003c026817500d6021c064856d1a4607d467b40c9a4c6347204fc1db1b82498c298856d013e3612043c89d242e00440ba800f009a01ac725803680d70ea40cc8063800644ea026c06b001e079c00881750b3e013443c87bf073e032489d808705de4cd48578062819304fc2b680c917a207d6298809e827f498c5ff404d8026167c026406b8026167c475889d242e003c0f3858d0026167c09f832b03e201ac0f241f18b3e1ed42a68dc480d70e7c03541e78022079c02b81c683cf0044009859f038e075e6fd81e4838f004437b8175001e0c8c44d8f8d071a0dec17982f1041a00e60d68436802300440ec8038835f227490982db15aa21dc5624039802600e40d78c2b036f0b6c56741af802600e40b8801083330ea41779335010e42bc7a9802a82e3076c629410d816a36146bf8a1b163e361c1ce83f0816b0efc7f3818904a636e2055c3bb031251fc045c2db292900e600881d9002200e405a808b015604341f681650a520b6c5a8410d802200e4055808b016a06dc0868164816b)) (q (ReplayFast.packedGroup 6 0x53e0068b17022e2d420a6c48707762c6c5aa809f07e614a444e848d092d050605b8b64827b029c1c08466822f045c1f9413b83fe0b6c00581f3026b032405b82cd16a22d9458385690a5206e208ac599098a132c6328c5b02de033470792590d4a4832064c0b7002606da05fc3bd037502ee0428044816f076400540af878e0f0c69f400b80162f6a052c18f02c5002e009800b252900465e889d51795002e00581070021028ea35869b0675023e47f8805113e04142d3400b8026167c00581e481130d64266403191da043401840738ece14bc0394079a8660adca624067832a0682005cbdb00220224074858d001600342cf8ba917862fb4057856b0b52131c5f2853117fe019c60188e924b61e9477f870700f20d32033c53117fe3f9c033404d8a620132044c1c5175203a40058c030a6214bc7f38bff17ca019e1a680a50111002e00580670ad62fb2033c0bf01d101667638c8080170044064800d01d202fc5d48bc3015e14f4262800b17ca028c207845e801713142b68c01001a2f0c05b857b038a11c460181b1004a2ffc1a686e900b201149f880bb0016019c09d808f20760aaa05fc0bf00dd03260648bda821b485c909810588364b1a080c34b005103265fa80e90a520322057c89d1152485c3eb85ab08e60b5c0c080ae8193032403740fd859a047a074c01316f9032614e80bf877616341c9947f037606041a58357015f004405780b39d8e0d32057c08917090116a0583d1002a00aa009c1d303a2167c0068013008a02cc06281cd11d21ac492d81151f4a0c4c074814d032206341c4802b015e1efc05f892d097902fe2be8413281a142a057c3db0ed6069c3d280af0e361c7c1d9850f082e04f2057c0af030639ca059c1d3008a4a8c0e880c4815f060c1af40a183622d2a04fcb39004a2caa022c1cd03a601140e8800d03a62d9458b8af7166a00941668b271d822c1a022c0451751025e2988dc080df00345e1405982e61054287404d8a5e375a009c1cd0026016400981d116a20b6c688403996120ee4166936515f1004e0e98013173a0132009c06f0072074c006809707e6227c450921b0faa27545ef8f8717ba004c7608bc680271b44009409783a62f02043c00d19cd01be026806985b62ea2026c1d1156900e6026803900b3074c6d9404d8072013402c82db05aa335a02cc04d0072074458282cd15e9013601c800d009a016416d8ce3004a3b04678405985b6345a026c03903a200345ab8b15004a3b04592403983a200e402681d3173a2ab2026c03903a20f745ce91968073074c0e8800d07e6227445492130fae3b04284804d00720342026cbc510ee2efa01cc47305b62aaa012c8770b5a11ca00ccabb05b22e6a009c34f277900462b98bb6801b0bf4006801900220df4009401983b60034008837d16f9004e138802080230bf40068021001e0064008856d03b603f2008c025009a004401c801902da003c009800d00d20bf401082cd0b2d0136008803905fa00640b683a9001e004c00680210b3e009402c81d9009901661d487bb0569013629480591dbe201490d82cd1b6e04340cf94e2804b004401c82fd003205b41d4800f001a00841e18589284a51fc2d38189113e486c16681d916722c7c0cf8444802300e400c80250022076417e800d0a5200640b6800f0026008402680698de2157c7c8807103de39bc41d9149071a0834272837b260a0b7c74d80bf0f450046012801905fa003401083c3002651fc0c081c303b20042012c01903b20bf400680250a5200e400c80130042013447d806905aa2bf47f38aec809b04d416a8af4804b0bf400c800d00421624a1285a7113a07640128afc8073076c00cc00f05fa00340108013003215b4a51817b17e205d43788e0f297601bc01c82cd098500e63d68309010e302200cc019009a00e404b82fd001a14a4297800f00420f0c0098589019207bc0508181037e201490b921b113a0b342d48dc3098a06646d24097801a013418c4039809a00e400c82fd001a00841e180130b1251fc2d381810386027a026c04d0073006400782fd001a008401c80af0a5e14a4166800f00262f645ea86f103de025c72e40af8b12169c44f921b059a2f7c5f084f70eca0e74039c0310cf202ba02cc2cd166500e600c82fd00260034010839f00720bbc74880590a52077c1678ab080b30f2417782fd00421624a1285a7113a3cdc0ef8aba80730bf400680390a520e7c00c800f002600841278e9105ce077c14083c3034630043b2839d06de20147258edf164d00e617e800d00420f0ca12947f0312077c5554019801e0bf400680210786004c2c480190072070c390818128fe06fc297880524360164039857105a251146408d0b0d8e050a039c13519f60dfc0f74059873e14ea01cc019001e004c02c80390a5e14a42cf87bb1a221bc40f78e5d1a1500e600c805905fa003401083c3007233fa02cc2ef00260e7c748805907920bbc44e8f37175d006600c82fd001a00840af804d815a004a008c3c3002100666908fe719e5003e00982fd001a0df4010859f003205b40ed81d922c60acc007804d0ad2053c57a82d500d10136059852900e606ca00cc2fd001a008400c8197009903462bb8be081930b346d94073859a02d46bf404d85fa003400c815f0041006600981410aa215242d787af0892) (q (ReplayFast.packedGroup 6 0x764055834d011615ac1dd941128fe03bc16d9337066902ce03f80c900d602cc005806b03b20452059c13f08c20eeca08947f01de0b5c0c08189016632e209fc5290a62378203fc0c900a2002c03f800d027e050416d81d916a1050639a815f05b607640a0413f9ae61cd40af8d7a826b12ec5a8412b83b203da08ac2db15e50416566811715a5039e6378c65022e311a03fc0230015014616d806b001a02dc09a807f00a2053c07380a10ad6498c5b040a181422c4a073cb4f16d2024e2b5926280a301fc0288b651fce0b340498511160e2c9c98a88ec812701ac5a44051801605bc03583b10dd24aac071850f0c1e0144166869301ce1cc43358b651fce2c1c59383d1291901fe0098ace80cb14c4198402f8ece0eec0d183f309c614a444e8835091a5044a16811b28fe11ac23680650c4600ba039c58916722cbc2b6852f0b4d01ae03f806b00e602dc005800d07e6024c59a80d71b6605bc2cc8da51c1e0334313847102de383c06684d30209024e03f83f300d601cc00581ff1b6604ac26284d30b2614f203fc89d242e01ac03980130b3e01fc0498c531c96137c77f8d8081db045c6e1409380fe227490b806b00e6002c009800d01261664076832909bd03b60ff889d242e392c45087d50b060694a098d6509be36046d98dc111d2109c3688707266a1d341ad8ca480d701cc0358cfe816b19a435087d111a501ae039800d016a01ac6e08d65044e370a035c59f016a1ef4049801300e63164005945f00d6061c6e28dc102de038c250849d0e122b5c077938d04c101ae05a809300e62274909806b1b8902d603f801300e6316405a80ed1b8615b42d484c509963694238807300160fcc6d9816f24ba383c0668553020b1bb492184b881db02d4049807f002601cc62c800d113a227c90b921b1df637146b28a391b8606f41cc856d13aa13142658db30782369205ac073001607cc076800b03e6024c03f801300e6316444e92171df634e46d98dc5262a15a405a8d808127004c0398c5280ff01cc05b8b3480e701cc0a68093020a04542cf807f0f7e0b54043816524b6336a03fc00b00e601fc0a68093020a045409d83bb0ee20b540b3884b242e051a09dc3bb11521f5c0b3411580e603fa082c07f012609ac0a681050b1a0b541dd8073022a212c90b81c101de04fc66c4115801a167c673847304363bfc679410580fe024c135814d09d601cc0058013185e15b40828589022a16a2082c073002601fc049826b001a30840a6859f11521f5c16a8473183e3bfc611409380e6004c082813b012600346738d2102c6059611f8d1c82c706c469140938ee2004c005807300fe05340b1810502760eec2c682d502ce212c90b92130382024c9b78d1c827700346108c31036230b2082c00b00e601fc0a6816303e603fc2c681651096485c909813b02b60414690413b801601cc03f814d03e603fc16a813a82cb00346738d1f08e60a8c90a80a281ff004c615407f80e6002c009814d02ca05e4615817b0b1a0b541dd81731096485c0e080ef00fe03fa0bdcc2b03fe021c68884831a3d05e644f88a924361f5c615817903fe05ca0bcc00d19ce347c4ea8d1082e70eec0b3c08726ca34720b2c07302c60fcc6884163829a01cc009889d11521f5c6158073001a058c2398ce682c7484c03980a385ba086c6408d21014633ca0a6c073016e2bda09bc3bb0b1a0034292889d0926485c9098aed038204dc15b931515d101ce16d8072828f167c72581470a5e14c40a68da11dfe35620a6c59902560ca42698d44828f167c29e8037098a04ac091ceff1aa903fe2c181a505a614f42628d4b0d6203fc29a407382c6048c03980c90b1a02dc005800d029a051c2b083bb0b1a160c0d2853d098a2d8429a812b16364d944259217038203bc9c6412b834a1664095847107620d94217416380e6032405b814d0b1a2d840da8b50829b0eec2c6800d113a22a490b87d70b5607040c080ef05ae00e49b28b16824701cc06480b7001a048c16d858d029e051e2b0815a82470b6c0a3409382de024c298852f1c0a356c21f8ddc8127167c29e84cb0246376c0b38e030f7a024c8304039801a2c6457184730071051e03980c90776163405b800d029e051c425814d0ac20b5c2d382ab02ca3f9c1dd858d001a16ac0e0818101de00e40d88b168073003458c8b291d8e00e20a3c00d016e0324039814f0016058c2cf9217242605cc082936f071e14f45b380a5098a051c1668b0882e7032405b8e4b001a01cc0a7800b02c6167c5b48b6b165a480c05284c5161a051e0bc81470f7a0ec4a2f86810431053e0a7889c82cb2024481936f071e2c64051803882c701cc06480b7001a0eec0b2816307e6053e45482cd0fae053a0b1cb5302c62d5a0b2c84b113a05341f98b5302c706c458a414fa4260eec0a6936f071e4c54584414d96d24d9458e407385b601ca09fc599253d04ee90b8e4b0016380c6aa9315006d01ce05b80c900e6002c09d813f0ada1cd40af8b510b3e058c29781651dfe03120a0c3bb0b1a0e542438b550a5206eca3f941105ae0b341a5818101de2b945858ec7165501ce09d80c90b1a0e5405b847b001605040a6814f0ada01cc0b1c16f08e22d0426980cd1c1e497430692430aa612e20a7c0b7027604fa0a6c0b702760504064800d029e05320afc1170525) (ReplayFast.packedGroup 6 0x4040178065069a2fd45ff857d25561ba40a586830aea02140a1404b8b1a0e4c17b8101069900cea29800880630024053858d07762f0c1d3808d180215b41cb8077023e00c4019859900962ffc1b5822f03ea2fd436394ef0699012e1dd858d0012012c1a6818928fe0cf4294835117ea0d845ca4077814e0eec0468c010ada002403b8bff01ba514c60140778012514c0048bc300ee0d340538fe7180500c6600856d00120e9c2cf87bb180603740188bff0a520ad45fa408d9786002403e8bed0ad602345ff85310a9607d4a3f8c03069a0604055c3d501565012046c00900662fb42b582870dd6300c7738fe7069a0bbc02482b31e362fd40aa82ad084214a427183f3011a227c5f2887d0ca5012e0e183a3032a012c1568268815f0ebc2be81490a860ebc0e440ab83ee0a2410840a783a22df2051c52908dd0256305812880af10cc02b408787a251c2041c56f08a500661d6801880273634009406f877602ba035c1a908ad01860d3820880170a44005405982a20bea010c2fd004100ce063810280630ee42464019834a020a009c383066d0026005800903b62ea2005c00b006200240ed800d1786089c5ff400b8012076c00580191801002e00481db180200c4030800903b6002c0098c03156a2ffc2688296802700241d28031002600cc03081db081e0d942698c0317fe1c2456b80ef08be117425e80a711c500c6004801303b600c460180398f5a0252018c00d0012004c0ed8061007216345e18399006601642b6852317da134c06683c10ce600c2019c00903b62f94019856d0012002c030858d03b600340378bc2806700240ed8be5001201ac005806103b601640198c010a72076c55a84cb0a7a227490b921307be2edc0368c0322c24d141a6406b8012076c5f2800d0012076c0358bc30ada002c030858d00df2ad44b384cb010e028c2d48c03113e4cbc0bb8bfe80d700240ed8be50012004c0ed800d00d60164330821317fe2e540fc863d06b6449a02cc0090026076c6fd8c00803300241508012802f485c0d183c7168a05144224013802e2ea400481db0025005e0ed800880272fd400481db00de045c600800903b600e400c80090ad2004c5be858d17fe14dc0da9425113a2edc00b921326dd00e600481db00162ad200cc019001600240ed803900c201642b48bb70a525092051c411176d01ae006800903b62f0a030c00903b603a201cc009002600345678b170a5200e202cc061001100e62c687af074a15a400685a7113a484c01c8e5d248e1b9c383878f02ba2aea01ccaa3252e00e200cc00903b600642818019002601640358be728d22de42c6836b17d101ae03580590996004c0068b7d0b1a2f0c15c8c0080d7016400c800b0026034c550405997ca002c004805900d600640098b7d099615a42c685a3113a484c601936f17fd016600480190016004c02c806b8f52096c2564059959e15a455d8127156d015658c936f16390066294800903b60062029d24904de2e0201cc1f922b9007e17592488033006403781171801006600580090f5e0e9425685810f0a007c2b4800d1d4a01b42c485a7113a484c00c93f30c9a18e499940198aca0062005c1df001300e467f80390156025c05b806b001600240b7803900b202fc05e84c909fa01540518dc301c60ec400680530a7a227490b801309be484c05581a50b3e07d49b78d811b8a031447482d9194a029c0d0827902620ce2062c3d505b232942cc86b106ee09e498e801c817f02dc01c8b3480ab02ac01c8dc0801302ac01c941300b200e40358abf0b12169c44f921b0a82370c01c8db3001a004c01c80ab016e01ac55f80590016015421481a50ed2167c1128dc118a6068c2c285890b4e22843ea889f10fa21cc44e8881242e138c59a80bd0992359436882e108de05540ac815701c6532426f8a39017e11f4949836d1cb203c407988e900121c1c435874b271e4bda05fc48b08d2109202ac0550b3e40fc27091b11b660fec6d240ab807233fc01c801300b202dc05580bf09922cd205fc37909fa163405e8ac6815702ac01c8dc2816703b46d940ab816e002c02c80390026008c6298b351b8a0c3c7f3889d242e00e40098b351b02371498a84de814700e40098c52810f163420881bc80b300e40358dac807302fc05b80ab0072021c1c98058810f021c05b80ab00720034575858d0ad6132409d85a8810f00e405580b7001a028c37f806b1a1e021c02cc3bb0b1a032444e88a9242e1f5c2d581c108e627640c080ef19e60d5c02c80c4814702fc05980b70156163401c80c911521f5c23980a2819315ac2d484c915ed028e44e9213016e02ac01c800b018a04ac051813715f902fe01c806b1a1d02ce055858d001a01ac01c8ce10ad602dc57584c90b52227490b85ab001612dc08f812b19da062498a8cdc815700e407f408d811a0da2044c58b017d01fe1dd858d0111014602888f680cb162403240519092056a01cc0ab0ad60144005800d03b2032416d8b170ac200e2028c0c90156002c028807f011602dc16d858d00d600345b18379066a131481f8657027902ae03580b705b62d22045c3b1053100e61dd858d072a5044a3f85a7037603bc16d82d7030222a41ac87d7007101fe059856b072a032403f808b01fa030c1dd858d03760d64722408b816615ac064800b00fe)))) (q (q (ReplayFast.packedGroup 6 0x24024800f1e4e2ad2007c049007e003c011811f00660ee45a682d115c208147c881350a5251fc0c081c32195012601980230876047a01fc241001d00c62238ace801f003c019837d088e003c1be8ace801f008c08f803306fa00ac004800f006210ec7939294806300c402d856b0ada379a018c11f00620df444e92171dbe392c5b18b61164e08bc1778111007100c601f856b0ada35ba007c0090092008c08f80310ad2003c5e182bb1ae5003e2c6800f083a2ad42bc805900f500c63468023023e00cc1dc803f083a030ca12947f0302432c1448030807f2c5c01f8d788093008c1be806d0ad635b42328de5007201240fa803680db008c08f80090b1a00cc1dc805b113a485c76f8e4b037e060458b80ab164d00ce016802b00da0df4004803518a601dc0198023023e00ac05e94251aca14bc05c859680ef0df4036802b1b5e038a036c03306fa00ac03b4033805a00ca02cc80307bd00ce019802b17b6008c08f837d005601b4054800900b23c9c15d856d162205a4a12406d80460df40158c431e4e0022007cf27001d00ce1be802b001200cc01a80e280b3371c01a8b3918ae00fe2989424806700cc05b837d005601b425280c5240500ce1be802b157e038a011c033007e00b40048e9d0046133c55a403f8056008c5ed4033805a029c011c02d039a002401585890b3e008c15d803f0116034c1c982fd01b215b40198acf009616a444f921b0eee0b543638c3b26263bfc02c8556806700ac2c483ad007e022c06983930b3e040401982d5006e0f543908eff00a202fc26a4033807e022c069802b0b3e00dc77f8033160e40fc03e40d9804600fc0458c6f0b12034c1c9802b0b3e04045b182d5024600da011c58901a60e4c01f802b0b3e008c06c811718ca04046ca8eff0269036601f80230b12034c1c982fd0056167c06c8eff01ce040401b40d988b22d8a069c02d039a034c01f808b05fa00ac2cf8009057600d406c80e3966a314c69c84a508210366474925b0aae3bfc3a880592625034e01f8023005602ca057cb39022e2cca01fc02d007e02bc5ff40b78056370201fc02b015e00fc0048b61019212d2057c02d01b202bc01f80e50012034c05b803f01b215f405780e909a20bf490182d511521f5c2398bb701c60d32074c0b71569038e1428f4b075e0f6c0d3935500d6102408780e281cb054c00440e3885a1e2406092f081b314c42c480b700f622a43eb80d3016e00249b283b9015e3a745db40d3816e00ac5ed40b7839a02be016803f014e02a400480d30a62162405b8359072600fc053805d01b202bc630856b03760b7422383b71832009c01b40af83ea02bc01b40d9807e034c2988589016e0d641c980d9159615ac0dd83b7015e2b1206cc393077607d4032856b015e2c8a069c0090a62162405b8359072600fc05384650376032428040c78a6216241ac8393168e06ec1dd8ace816f0024063803f014e02dc05e80d30056314a069c02b094a480c44e81f5242e162477d80c9005602bc69540c7801202dc01f80a7017a031c064c3b1034a04b414283d9002723a435880130581031e0158abf24c6031644e921709bd02fe00a80db032a51f205ec02b166902de05380a9007d02b615d80088153038400440a780564a52041c3bb0ad60192036c02b158e00240fa80af163d00fe01f802b0a8d00fe01f81cd010500fe036803f005a002408b82270106029c15d84ab005a089c5688b09027201f2053cd4d05aa2d4a041c06d007e00b411380a7010600fa053c2d51771020e1138ab680db00ac01f82271b8100fe0048dff007e00ac1ac8531095100fe015803f1a7a3a740158c57033600fc69e859f1dfd00fe0158035005a371c2988b39284a315c0e6802b17bd00d66d794b30576130a015c02d001200ac74e802b00120e8499788e90d6200fc01a8001002604b202dc58924c604e42d44027a72608a4013403f850a0e841e7876b0b320fdc47486b1022600d4199803f059608849fa868b015101065948227165500ae036802a80732fb455a8bb701022df2015c1d303b60024600802b07424ea408f82271aa500ae6008009005607b45be856d00b65092015cc01005a002455083c300722aa4056802d00722aa42b683a1079e2adc93181f50a62227c55594bf28fe21f417780ef03020d0c0158ed1156205540414039805a089c08b8ab700722ac2015c17507420f3c3b5913b014a029c1078041005606ac1c840a785de06541a182ef0b324454072830505110236569822715a101de2cf802303c901462bf94088097132463040338b320232018c3d50a8900b60ef81d917b600c41c981d116fa16340258c01047e2ffc016805117da00cc5db859900ee01f42638be502020d34046c72109b61a9435581fd1176058203ec56d0eca0eec2c681a3072650cc2d482b1113e22a41b7921b0fae3e2c18089d880a315b42c682fd0012036403b928d031619cc5f284f30a5e014203bc11717e900b60e88b7d0062012c600823f17fe15b417e80090b3e1eec601802d176e01e445984f313aa3e2c3398bf50d8e4a345f684c70aea39745f2402d877616341c98009020e04041a6802d06ae0a52025c1d116fa00c4004804b0ad601f45f6404b87760e4c004804b048201945ff404b8232300c0258bb700fa2fb41c98079098e2f941d783bb0b1a) (q (ReplayFast.packedGroup 6 0xda010c0331fce00140d28009039a076c0108041007e162424380431e4e03e4591802f1649010e243804324361d9c2c48b1b162a0e5c3bc87770a5200bc084404196222b1c07c8fe7163d00fe002800903b600840e6800f0b0a052c2198b1d15863f9c0118b0e8043073401f8021008201340188025006d00c600483ad00a2032c0b7857f000a0a14018404d820a00941de8393001200140268117164a4e6414a835715bd01360048005013e4e64243839316aa2b942948357011100fe020802100120734057803f158d01060108589000a00240e68285075a003c5b58ad50736045c5ab857f03b605bc0288b3b01960404596803187a2029425790d100cd00860048585029600840048005006600941a68023824a161414283ad034a0f440358409026612bc0d6823502260c1a010c1db1669002e016800b0042076c0e681a50062008c0568b4d16c214c438484890a95008e2cf800f0f7216240049495090e169c44e8fe5004500c60028009039a0a141d681a5001e2c745b58b691676017c0b6822f070e000c190402183b6002c0028009039a02341d68031078e3f9c02083d1004215fc02880a5019612bc11a8fc080430bf40078021090e045c02640318062016a005c02d0016076c1d88769034a0014007859f00120a140e6832d00be008c44e805509322c4c0498b1880ab52545a388528047001400792172426008c91480551585017e002800f163a2da456a851d03ea2cb2005c02d03b6002c5b081b11669002e005803185fa003c5b48b3b039a02b41c9803101062b5202dc00f16d22d5c59d81cd0ad20e4c03f8ad4801700b40ed800b001e167c3de89cd28be183417e87010d7a521c007802107e6227490b921300120014030828500320f44011c38f0045002e0078b690012073407080c700150166007859f047501362a58b668093003c601400586fa00b400240438b1a023a01fcfe7075a0144065816f163e029406d8067013a01d4039821f1139008658a8b5316ae06c4599401780123c9c0734005800a005c61d82d500bd005e5678005800a00341d380210786005c1ef8081242e202444e890307e6035c0158fe727fa00fc0218e2717fe3a4403882ef0681010e1ef9217113a0fcc16a8db303b62fd201fc00d074e36446ef82ed1bc900ae006800f1bd237cc7138c02802f0014010800d0056005c5a88e271569005e007801716c900ae0078b651fce2c9c1778021078600341d38b490ad6152c5b08e9116a2005e20083f28017076c59d4005800a005c005802b08f600e46a580ad176d00e61e387670b1a068c2b4852909c640bca5f942d25261c4c07880b480570124005c005002e0f7c40489030056002c2b68039001202b41e29381180100e61f680a90539002e00b83df1012240c015946b01ea2b5c4028005284a1044265803f098a1a7434f87670b1a068c0058009015a1c3c28a882708d200e434693811cf6013201cc4c5243600e46bd8d6709e20f0201cd21b078611ec0d18c0107361ddc27981eb007100fe1ef8809120651ac34e869f01ea2b5c90b889d100a486c23d800b00120fcc3878d7314ea010c6f8839b007d010e0708bf48057005c002800f005615a460180ad1be500ae0079425005602b4601402b801e14a46f94017962e001400b8b63022e2d4400482bb1569005e0548ab4800b16340d1802b000a047c12480170eca15b41cd85a9113e486c3bb87790da61b2c02483c70cfe33a40f586230cce102a00bc0491a8e0c3c44e9217258e09241e3856b042a33a433f86230e0e1c3c28f81a30ad61634187889d021a1d9c949846b242e4b1c0c280f101e6047c005804300b2005c0ed8bba80b3016469e404381e203cc187889f0ad60f1c3b381a3072602240f5811d0242439c46683e907de1f2420181fb06de0bfc02140178ad60f1c2a580171bf6016a00bc00b034615ac2c6830f113a04343b3929308d6485c9638185113e21f408f81db176a254c00b405b83b62ee202cc00b0ad60f1c2a5830f113a485c96381811a762ecc02c86e902de1d7428789c7034101660d1856b0b1a0c3c44e810d0ece4a4c2359217258e061444f887d023e27cc69b801787a613ec051815906060c2c00b4049801e355a002c00f07be020407a88051012486c48180050ada37a46b68a5f15ae51ac1cd800b0e1e1c4c34e803f8eee1de401cc6d3080900161ef9217113a03d4040803915ae379c38387170e120fcc06b80091b2237946ef8dcf075e0014374857d117612c201cc081001e37a2015cb07005600e41e1803f16c215b43b8800f0b3e2cd43dd803300f222cc81f94450d8e0b4472e8ae0807f15b400782270a962c72015cb0700562d8c5b0803f166a00e60ed8038807f2d2400483af0b1a15ac0198fe7005e01e45a8903f25561ba434182d1164e1a24042814315c100ce0078b64805713bc39a800f00de2cd4018856b005500c60508b4e8057003c2a58b648047510c563400f8046003c0068e9d005600b42cf81e500460034007876b07b23bcc0d28091245200c4006828507b200ac2a388e90d621562018c023001a003c3b58f62804700b400480231786008c58b800f0aae008c0188d7b0ada00ac2cf8e9d11d23bfc6238d61093e062473485a104f500c60078023001209140648bc2801f00b4019837d0062008c08f803305aa) (ReplayFast.packedGroup 6 0x1400383a70006003c2cf8011003221dc481884907e60c3c16e801d2406007c3dd8bf9056a301200fc001001a00140038003001e167c2b18beb04aa2e4200ec0110002003400280070006003c2cf84d10ac6300200cc001001a0014142800907ae00541a64011805a004200bc001001a0014003802e802b0e9c0858e4d03260d146c6900480130004016800d000a001c015400180062f0c01680010a5e006400b8003000a00740058021002a0e6c01283dd0796074c5f2856d000a002414284d3019a062c1e0868b0d0a037c06788ed0176007a012c0150022000c5f2839b005e00941a6856d000600142698ec1078211fc5be402f80062f6a010c52900062fd200ec0010b12005c0018bf10016004400e81d309a216a444e810d16f90076005801100062fc42c484d10b522274909810d0aca002400180051d8200c45bb4017803a0e9400283cb26f600840008531003a005c0018bcf1fce074c5bf401d805a0084005801d0002002c0108003155a025c001800f001214a40688bd912064e04424830f17ad0086000852f0a52000c004801917ea0ebc2be86e92556052c3418085117605845f24019800214c400c4017801e3802000c02d0002005c2c4800500120a140018021005e0f2c00a856d0b4e22749098f2f10ee074c5ba402f8042162400180330ada00bc2d3403397be00945e840218b12000c0078bd3181215b42d3889d1152485c3eb8e4b08e6492200bc017000200140e985890006002c00a856d0042169a00ac00318010006000800b002a00cc0048005050a0f2c1ee800303a6004400f889d0a7a035c2688be50d1a033200fc003000a003c9098f2f003d00ce000800b002a0044004800300b2134429e802f913a484c2b24015800a002414283af00020294005801508b6074c008802f246a1a349ce93930886141a017c003000a134429e8021913a4c545be40158012000402c801100120ebc00580010afa000c00a81b100321ba4955814b0d06021445d875d085a0b743268b948033000c5ff401580120ebc001800517ae15ac264830f113a484c7608b77078e4dbc8c4834917ba1c1c11b86e909664aaa008c003156900060018001294600542c585a7113e486c44e9213003221dc0084019802a000400194a3000a00240108393077a0224a1683570d364e4c00c40218006528c2c585a7113a00140108bd9262a074c5bd402180060014007826f17be4c540e98052802b0084000c00b0002005400ec025069900562c5801d002a227200ec00300f500560028009050a000c007921301a20f2c797801c800300140008015002d00ae0019294802b0e940078009050a125491a868d290e4bc40e59123087a1c02000c003000a527c00085890b4e227444f92132436008443b8009002a0e4c1de8089285a0d5c34d80192726004200cc0031726045c5cc40158002000ca4f85890b4e227c010889d242621dc90d80b30022008490d8003000a4c540e9803c8003000ca4f800b0b16169c44e921300320ef408d942d0e0e1a6c43b834d000a021c11b83d1001200541d782850002102421682a9009e0a9200cc003293e002c2c585a7113a484c43b8019178e001400482850006527c2c585a7113a0f2c7979213001e00760e9801e8033005c001949f0016162c2d3889d000a074c98a800316f9005e00180050b3e3caa005c0490007002c0028009039a00740158003015a0cb400b4003805e073400c800318c60ef4025867f0e2e0d32001c033005e0ef40028009039a00646318285075a000c62284c905ba33a49e68c0e800706940014033805e00240e6801918c6009401b8031809600c200cc019006600bc1de83dd039a003c2cf804b006a15ac2278c4500ae126201ac009039a19fc2a58717189a10cc6204033805e009400c834c80630ef40028ce90d360b749c98c18800705b489d80030a3900be0e681708057003c23c801d800a0024005801d03b602b4793832d005e02b400280091e4e0cb40158fe7006e11ec0048005055e4e6401c82dd198100be0598d648057003c6be8021801e380c08b8df2803b002c01580211fce00742b58d908057002c015801d00420024002939905ba09d2015c0050012076c005801d006a2afc02e8022804300742b58009000a003c228844b03b601746d880211b26392c0fa92171bd6212c21984731ae100860118008803b00847f380370042007400283d100120a1415780310056132401c8dde80570014a62926f2865006600c8004803b00847f3803700420f1c2c48005001204642cf83d103b612942d482150cfe33a444e80ef0e0e1a6c90b92c70302049400e8015008a02740b581a0804300841dd8033005e00ec01f818928fe09ec29484c9005500fe0078da2806700cc010800500120a141d681a5001e0f44204803f1afa05b40319228807f00141e8859f001e0f743dd83bb00120a141c980651c0637a4700847f0ef213247c5867328660b7436382a501de333404a8760806700841ee8009000a003c2cf8019005e00ec2198499006500ee00785a10b6a358a019c005077600640078df728fe06246d1402f8b12003c1c981011b4500662c280090046052c00c4021801e076c6e24019801204942c28769050a003c2cf83d100d6008c25785d10226006401d87bc801700b400581cd159e00cc7f380210062))) (q (ReplayFast.packedGroup 4 0x4002c00503ba2ad2000c0010ab9003e007802728c6198a008c0011aee07745e1400f801e141c99a80fa801f4e4c0078229040e0a9c9d18605013609da007c00f01aa000a007c507001e0a7c1148273016204bc9bb400fa726141c1148285020e02c400d938b25f24ddc06082072746181413b400d80022ff2005c00103c21572001c001000607743ba81dd0009000e0ee800280130f441149475067e1c9496b82c8800700046bb81db0006002c00481cd000231a4000839b0025000e000800300121dc40028eff01d50026000800f0f1600240758b5c801300040e68c690002003c00580090726163c00840098016002400680048013000c2c280150011003e00080090006003c00b8dfd18d600041c985911dfe04046cd4017839a000400180f7072631b42c880170202367200bc00101ee2d7c68d8585002b052c011400f800236f407b8dbe80130014004800e80271644008c1011b31003e005800d800239e2005c0011b750026000800502fa000c2ab83d9050a0eb40d28012800f0d4c014400580022d62001c00303ba00046a8400383ba000c00082d516b1000e00081dd03b636ea000c0110ada005c00580010b3e003c0068005000e1dc43dd80dd050a00241eb8015074e000c1a68bff0e2e0ad4023811a8023005c0058001001a) (q (ReplayFast.packedGroup 3 0x485c5ca8e5901de0022007c01b001a496c005800f17b5005e00d86b1001a002c5ed80011802496c00b800f86ba2e540078022802f005c005800d17b60eec1f2884b242e396407784bc8037004c00d801f001a008400e8018804300640108005800a0b745ca40218042008e0348004804300846019399033900860068b7c803f00345ff401b801600345ed4019899e0012004c01b0011003e00c800e8003107c000401d87c6000200dc2e5000100663d38000802f136400040038a66000a00ac63d0005002e0f180008007000c000400580160012009c1d5000100360ee8000800707745f2400180020464001800c8003) (ReplayFast.packedGroup 2 0x2600345be800b001a2f6c00c801b001600345ed800118063f9c0d8834d00220cac00240018036002c2c8800d17b6000460083970006001c1a64003803600340058bdb000230041cb88e90e0e496c2c883bb002e000c00783e5067a02644258181002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h43 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3428,Z6680,(R u1 Z3 1)⟩,⟨Z906,Z4411,(R (R Z7832 u64 64) u108 108),Z906⟩,⟨Z1730,(R (R (R Z5188 u14 14) u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2531 49),(R (R Z5870 u56 56) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3716,Z6951,(R Z162 u12 12)⟩,⟨(R u29 Z1044 29),(R (R Z4695 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R (R Z5323 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2768,Z6114,Z2768,Z2768⟩⟩,⟨⟨Z329,Z3883,(R (R Z7363 u99 99) u108 108),Z329⟩,⟨Z1311,Z4815,Z1311,Z1311⟩,⟨Z2171,Z5461,Z2171,Z2171⟩,⟨Z2996,(R Z6368 u99 99),Z2996,Z2996⟩⟩,⟨⟨Z512,Z4203,(R Z7622 u64 64),Z512⟩,⟨(R u93 Z1492 93),(R Z5071 u14 14),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R (R Z5659 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,(R Z6544 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R Z6763 u64 64),(R u65 Z27 65)⟩,⟨Z958,Z4488,Z958,Z958⟩,⟨Z1763,Z5209,Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z5992,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3760,(R Z7020 u108 108),(R u76 Z184 76)⟩,⟨Z1140,(R Z4751 u14 14),Z1140,Z1140⟩,⟨Z1969,Z5360,Z1969,Z1969⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6166 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4002,(R (R Z7513 u92 92) u99 99),(R u24 Z359 24)⟩,⟨Z1358,Z4839,Z1358,Z1358⟩,⟨(R u43 Z2209 43),(R (R Z5505 u56 56) u120 120),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3032,(R Z6400 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4248,(R Z7725 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1528 93),(R Z5091 u14 14),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2446,(R (R Z5703 u56 56) u120 120),Z2446,Z2446⟩,⟨Z3261,(R Z6578 u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R (R Z6838 u64 64) u92 92),(R u1 Z45 1)⟩,⟨Z988,Z4547,Z988,Z988⟩,⟨Z1830,Z5235,Z1830,Z1830⟩,⟨(R Z2650 u56 56),Z6024,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z269 u14 14),Z3800,(R Z7152 u108 108),(R Z269 u14 14)⟩,⟨(R Z1196 u88 88),Z4770,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5399 u56 56) u120 120),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u113 Z2934 113),Z6218,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z397 80),Z4043,(R Z7537 u99 99),(R u80 Z397 80)⟩,⟨(R Z1408 u92 92),(R (R Z4864 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z5544,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3062,Z6440,Z3062,Z3062⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4300 u56 56) u120 120),Z7761,(R Z748 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5116 u14 14),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R (R Z5747 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z6610,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R (R Z6868 u64 64) u108 108),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z4606 u56 56) u120 120),Z1005,Z1005⟩,⟨(R Z1867 u99 99),(R (R Z5281 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2679 u120 120),(R Z6066 u99 99),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z293,Z3856,Z7285,Z293⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z4795 u56 56) u120 120),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z2082 u120 120),Z5434,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2978,Z6272,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z488 76),(R Z4156 u14 14),Z7559,(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),(R (R Z4898 u56 56) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2325 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6516 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4351,(R Z7797 u108 108),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5147 u14 14),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z5799,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3355,(R Z6648 u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,(R Z6688 u64 64),(R u1 Z11 1)⟩,⟨Z922,Z4418,Z7846,Z922⟩,⟨Z1735,(R Z5192 u14 14),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z5954,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3724,Z6963,(R Z166 u12 12)⟩,⟨(R u93 Z1077 93),(R (R Z4709 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z5328,Z1947,Z1947⟩,⟨Z2778,Z6130,Z2778,Z2778⟩⟩,⟨⟨Z340,(R (R Z3958 u56 56) u120 120),(R Z7377 u108 108),Z340⟩,⟨Z1323,Z4823,Z1323,Z1323⟩,⟨(R Z2183 u108 108),Z5466,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u43 Z3005 43),(R Z6376 u108 108),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4218,(R (R Z7688 u92 92) u99 99),(R u43 Z531 43)⟩,⟨(R u93 Z1496 93),(R Z5075 u14 14),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5668 u56 56) u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3209,Z6552,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z6798,(R u65 Z32 65)⟩,⟨Z967,(R (R Z4499 u56 56) u120 120),Z967,Z967⟩,⟨Z1818,Z5213,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6000,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z190,Z3764,(R Z7035 u64 64),Z190⟩,⟨(R Z1145 u88 88),(R Z4755 u14 14),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1974,Z5371,Z1974,Z1974⟩,⟨(R u103 Z2829 103),Z6184,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z366,Z4011,(R Z7517 u92 92),Z366⟩,⟨Z1369,Z4846,Z1369,Z1369⟩,⟨(R u43 Z2243 43),Z5519,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3046 u107 107),Z6412,(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4258,(R Z7733 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R (R (R Z5098 u14 14) u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5716,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,(R Z6586 u99 99),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z6842,(R u65 Z64 65)⟩,⟨Z992,Z4564,Z992,Z992⟩,⟨Z1834,Z5248,Z1834,Z1834⟩,⟨(R Z2654 u56 56),(R Z6028 u64 64),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z277,Z3816,Z7165,Z277⟩,⟨Z1200,Z4774,Z1200,Z1200⟩,⟨Z2045,(R (R Z5412 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2952,Z6238,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),(R Z4124 u14 14),Z7541,(R u65 Z440 65)⟩,⟨Z1412,(R (R Z4872 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z5557,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3072,(R Z6448 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z759 80),Z4316,(R (R Z7775 u64 64) u99 99),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),(R Z5129 u14 14),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2499 49),Z5751,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3323,Z6618,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z6882 u64 64),(R u1 Z101 1)⟩,⟨Z1009,Z4615,Z1009,Z1009⟩,⟨Z1871,(R (R Z5303 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2693 49),(R Z6076 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z297,Z3866,(R Z7309 u92 92),Z297⟩,⟨(R u29 Z1255 29),Z4799,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2133 u107 107),Z5440,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2984,Z6280,Z2984,Z2984⟩⟩,⟨⟨Z495,(R (R (R Z4174 u14 14) u56 56) u120 120),(R Z7583 u92 92),Z495⟩,⟨(R u29 Z1472 29),Z4902,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z5614,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6524 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4362,(R (R Z7802 u64 64) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R Z5155 u14 14),Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R Z5813 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,Z6656,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R Z6698 u64 64),(R u65 Z19 65)⟩,⟨Z927,Z4430,Z927,Z927⟩,⟨Z1751,Z5196,Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z5966,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3733,(R Z6987 u92 92),(R u76 Z175 76)⟩,⟨Z1095,(R (R Z4716 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1957,Z5342,Z1957,Z1957⟩,⟨(R Z2782 u120 120),(R Z6142 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z3984,(R Z7490 u92 92),(R u103 Z344 103)⟩,⟨Z1342,Z4827,Z1342,Z1342⟩,⟨Z2187,(R (R Z5490 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3012,Z6384,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z543 76),Z4235,(R (R (R Z7704 u64 64) u92 92) u99 99),(R u76 Z543 76)⟩,⟨Z1500,(R Z5079 u14 14),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5676 u56 56) u120 120),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3235 u64 64),Z6562,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,Z6812,(R u1 Z37 1)⟩,⟨Z971,Z4512,Z971,Z971⟩,⟨Z1822,Z5221,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6008,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R Z7086 u99 99),(R u65 Z221 65)⟩,⟨(R u24 Z1151 24),(R Z4761 u14 14),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2012 103),Z5379,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2833 103),(R Z6198 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z381 80),Z4031,Z7523,(R u80 Z381 80)⟩,⟨Z1382,Z4850,Z1382,Z1382⟩,⟨(R u43 Z2248 43),Z5530,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3050 u107 107),Z6420,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨(R u80 Z711 80),Z4274,(R Z7741 u108 108),(R u80 Z711 80)⟩,⟨(R u93 Z1536 93),(R Z5103 u14 14),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2471 80),Z5724,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3306,(R Z6594 u99 99),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R (R Z6849 u99 99) u108 108),(R u65 Z68 65)⟩,⟨Z997,(R (R Z4576 u56 56) u120 120),Z997,Z997⟩,⟨Z1838,Z5261,Z1838,Z1838⟩,⟨Z2668,Z6046,Z2668,Z2668⟩⟩,⟨⟨Z285,Z3823,(R Z7208 u108 108),Z285⟩,⟨(R u24 Z1206 24),Z4781,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5416,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2962,(R Z6250 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z452 65),(R Z4132 u14 14),(R Z7545 u64 64),(R u65 Z452 65)⟩,⟨Z1418,(R (R Z4885 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R (R Z5577 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,(R (R Z6500 u92 92) u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4330,(R (R Z7779 u99 99) u108 108),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5136 u14 14),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z5758,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3330,(R Z6630 u108 108),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,Z6912,(R u65 Z115 65)⟩,⟨Z1031,Z4655,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5309 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,Z6084,Z2731,Z2731⟩⟩,⟨⟨Z302,Z3875,(R Z7313 u108 108),Z302⟩,⟨(R u93 Z1286 93),Z4803,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z5447,Z2151,Z2151⟩,⟨Z2988,(R Z6292 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z499 76),(R Z4184 u14 14),(R (R Z7598 u99 99) u108 108),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R Z5059 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z5624,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R Z6532 u64 64) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4368,(R Z7819 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5163 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3384,Z6664,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z6712 u64 64),(R u65 Z23 65)⟩,⟨Z933,Z4463,Z933,Z933⟩,⟨Z1759,(R (R Z5204 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2575,Z5980,Z2575,Z2575⟩⟩,⟨⟨Z180,Z3741,(R (R Z7002 u99 99) u108 108),Z180⟩,⟨(R u24 Z1111 24),Z4723,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1964,Z5353,Z1964,Z1964⟩,⟨(R Z2786 u120 120),Z6150,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z353,Z3992,Z7495,Z353⟩,⟨(R Z1354 u92 92),Z4835,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2198 43),(R (R Z5499 u56 56) u120 120),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3021,Z6392,Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4240 u56 56) u120 120),(R (R Z7713 u92 92) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),(R Z5086 u14 14),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5698 u56 56) u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3245,(R Z6570 u99 99),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R (R Z6830 u92 92) u99 99),(R u1 Z41 1)⟩,⟨Z981,(R (R Z4537 u56 56) u120 120),Z981,Z981⟩,⟨Z1826,Z5228,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6016,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3794,(R (R Z7121 u92 92) u108 108),Z247⟩,⟨Z1186,(R Z4766 u14 14),Z1186,Z1186⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5386 u56 56) u120 120),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2921 113),Z6210,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4035 u56 56) u120 120),(R (R Z7532 u99 99) u108 108),(R u80 Z388 80)⟩,⟨Z1402,Z4857,Z1402,Z1402⟩,⟨Z2259,(R (R Z5538 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3055,Z6428,Z3055,Z3055⟩⟩,⟨⟨Z722,Z4288,(R Z7750 u108 108),Z722⟩,⟨(R u29 Z1555 29),(R Z5112 u14 14),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u108 108),Z5737,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3313,(R Z6602 u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z87,Z3635,(R Z6862 u64 64),Z87⟩,⟨(R u24 Z1001 24),Z4588,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1860,Z5267,Z1860,Z1860⟩,⟨(R Z2675 u120 120),(R Z6058 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z289,Z3843,(R (R Z7258 u99 99) u108 108),Z289⟩,⟨(R u24 Z1213 24),Z4785,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2061 103),(R (R Z5427 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2970,(R Z6260 u99 99),Z2970,Z2970⟩⟩,⟨⟨Z479,(R Z4140 u14 14),(R Z7549 u108 108),Z479⟩,⟨Z1426,(R (R Z4894 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u109 Z2321 109),Z5584,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u108 108),(R (R Z6508 u92 92) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4336,(R Z7789 u99 99),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5141 u14 14),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R (R Z5784 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,(R Z6638 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z6927,(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),(R (R Z4660 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5316,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2752,Z6094,Z2752,Z2752⟩⟩,⟨⟨(R Z322 u39 39),Z3879,(R Z7319 u64 64),(R Z322 u39 39)⟩,⟨(R u93 Z1299 93),Z4810,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5453,Z2157,Z2157⟩,⟨Z2992,(R Z6360 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z503,Z4194,(R Z7612 u108 108),Z503⟩,⟨(R u93 Z1488 93),(R Z5063 u14 14),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R (R Z5647 u56 56) u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3182 u64 64),Z6540,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,Z4396,(R (R Z7826 u64 64) u108 108),Z894⟩,⟨Z1712,(R Z5176 u14 14),Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,(R Z6672 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z6682,(R u1 Z4 1)⟩,⟨Z907,Z4412,Z7835,Z907⟩,⟨Z1731,(R (R (R Z5189 u14 14) u56 56) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R (R Z5871 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3718,(R Z6952 u108 108),(R Z163 u12 12)⟩,⟨Z1065,(R (R Z4696 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1940,Z5324,Z1940,Z1940⟩,⟨Z2769,Z6118,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z330 103),Z3885,(R (R Z7369 u64 64) u99 99),(R u103 Z330 103)⟩,⟨Z1317,Z4817,Z1317,Z1317⟩,⟨Z2179,Z5462,Z2179,Z2179⟩,⟨Z2997,Z6370,Z2997,Z2997⟩⟩,⟨⟨Z524,Z4204,Z7625,Z524⟩,⟨(R u93 Z1493 93),(R Z5072 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z5660,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3206,Z6546,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R Z6772 u108 108),(R u65 Z28 65)⟩,⟨Z959,Z4496,Z959,Z959⟩,⟨(R u43 Z1773 43),Z5210,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u49 Z2586 49),(R Z5994 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3761,(R (R Z7021 u64 64) u108 108),(R u76 Z185 76)⟩,⟨(R Z1142 u88 88),(R Z4752 u14 14),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1971,Z5366,Z1971,Z1971⟩,⟨(R Z2813 u39 39),Z6172,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z360,Z4004,(R Z7514 u92 92),Z360⟩,⟨(R Z1359 u92 92),Z4840,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2210 43),Z5506,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3034,(R Z6406 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4252,(R (R Z7726 u64 64) u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5092 u14 14),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2456 u64 64),(R (R Z5704 u56 56) u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,(R Z6580 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z61,Z3586,(R Z6839 u99 99),Z61⟩,⟨Z989,Z4548,Z989,Z989⟩,⟨Z1831,Z5236,Z1831,Z1831⟩,⟨(R Z2651 u56 56),(R Z6025 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z270,Z3810,(R Z7154 u108 108),Z270⟩,⟨(R Z1197 u88 88),Z4771,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5401,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u113 Z2939 113),Z6224,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4046,(R (R Z7538 u64 64) u99 99),(R Z402 u88 88)⟩,⟨(R Z1409 u92 92),Z4865,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2303 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3066,Z6442,Z3066,Z3066⟩⟩,⟨⟨Z750,Z4304,(R Z7762 u64 64),Z750⟩,⟨(R u29 Z1567 29),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),(R (R Z5748 u56 56) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,Z6612,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z6873 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1006 24),(R (R Z4607 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5283,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2680 u120 120),(R Z6068 u99 99),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z294,Z3860,(R Z7286 u64 64),Z294⟩,⟨(R (R u24 Z1224 24) u56 56),Z4796,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z5436,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨Z2979,Z6274,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z489 76),(R Z4164 u14 14),Z7564,(R u76 Z489 76)⟩,⟨(R Z1438 u12 12),(R (R Z4899 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2326 109),Z5597,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R Z6518 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4354 u56 56) u120 120),(R Z7798 u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1642 80),(R Z5148 u14 14),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2515 113),Z5801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R (R Z6650 u64 64) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z6690,(R u1 Z12 1)⟩,⟨Z923,Z4420,(R Z7848 u64 64),Z923⟩,⟨Z1736,Z5193,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z5956,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3726,Z6966,(R Z167 u12 12)⟩,⟨(R u93 Z1082 93),(R (R Z4711 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z5330,Z1948,Z1948⟩,⟨Z2779,(R Z6134 u99 99),Z2779,Z2779⟩⟩,⟨⟨(R u103 Z341 103),(R Z3978 u14 14),(R (R Z7382 u64 64) u108 108),(R u103 Z341 103)⟩,⟨Z1326,Z4824,Z1326,Z1326⟩,⟨(R Z2184 u108 108),(R (R Z5469 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3006,Z6378,Z3006,Z3006⟩⟩,⟨⟨(R Z533 u12 12),Z4220,(R (R Z7690 u92 92) u108 108),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),(R Z5076 u14 14),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z5669,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z6554,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,Z6801,(R u65 Z34 65)⟩,⟨Z968,(R (R Z4500 u56 56) u120 120),Z968,Z968⟩,⟨Z1819,(R (R Z5218 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z6002 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3765,Z7054,Z194⟩,⟨Z1146,(R Z4756 u14 14),Z1146,Z1146⟩,⟨Z1975,Z5373,Z1975,Z1975⟩,⟨(R u103 Z2830 103),(R Z6192 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 Z369 24),Z4012,(R Z7519 u92 92),(R u24 Z369 24)⟩,⟨Z1370,Z4847,Z1370,Z1370⟩,⟨(R u43 Z2244 43),Z5521,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3047,(R Z6414 u99 99),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4260,(R (R Z7734 u99 99) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5099 u14 14),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5718,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3296,(R Z6588 u99 99),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z6846,(R u65 Z65 65)⟩,⟨(R u24 Z994 24),Z4572,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1835,(R (R Z5254 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2662,Z6030,Z2662,Z2662⟩⟩,⟨⟨Z281,Z3818,Z7174,Z281⟩,⟨(R u24 Z1202 24),Z4775,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2048,(R (R Z5413 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2953,Z6240,Z2953,Z2953⟩⟩,⟨⟨(R u65 Z441 65),(R Z4126 u14 14),Z7542,(R u65 Z441 65)⟩,⟨Z1414,Z4873,Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z5568 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),(R Z6494 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z776,Z4318,(R (R Z7776 u99 99) u108 108),Z776⟩,⟨(R u93 Z1581 93),(R Z5131 u14 14),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2500 49),Z5752,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3325,Z6620,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,Z6887,(R u1 Z102 1)⟩,⟨Z1018,Z4616,Z1018,Z1018⟩,⟨(R u45 Z1879 45),Z5305,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),Z6078,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z3868,Z7310,Z298⟩,⟨(R u29 Z1266 29),Z4800,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,Z5441,Z2136,Z2136⟩,⟨Z2985,Z6284,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4175 u14 14) u56 56) u120 120),(R (R Z7587 u64 64) u92 92),(R u76 Z496 76)⟩,⟨(R u29 Z1475 29),Z4903,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z5616,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6526 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4363,Z7810,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5158 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z5815,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,Z6658,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z6702,(R u65 Z20 65)⟩,⟨Z930,Z4451,Z930,Z930⟩,⟨Z1753,Z5197,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z5974,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3735,(R (R Z6991 u64 64) u92 92),(R u76 Z176 76)⟩,⟨(R u24 Z1099 24),(R (R Z4718 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1961,Z5345,Z1961,Z1961⟩,⟨(R Z2783 u120 120),(R Z6144 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z3986,(R Z7492 u99 99),(R u103 Z345 103)⟩,⟨Z1343,Z4829,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z5491,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u43 Z3016 43),Z6386,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u76 Z544 76),Z4236,(R (R Z7705 u92 92) u108 108),(R u76 Z544 76)⟩,⟨(R u29 Z1501 29),(R Z5081 u14 14),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z5679,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z6564,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,Z6813,(R u1 Z38 1)⟩,⟨Z972,Z4519,Z972,Z972⟩,⟨Z1823,Z5223,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z6010,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z7087,(R u65 Z226 65)⟩,⟨(R u24 Z1154 24),(R Z4763 u14 14),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2013 103),Z5380,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2835 u120 120),(R Z6200 u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z383,Z4032,(R Z7524 u108 108),Z383⟩,⟨Z1383,Z4852,Z1383,Z1383⟩,⟨(R u43 Z2250 43),Z5531,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3051 u107 107),(R Z6422 u108 108),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u80 Z712 80),Z4276,(R Z7747 u64 64),(R u80 Z712 80)⟩,⟨Z1552,(R Z5104 u14 14),Z1552,Z1552⟩,⟨(R u80 Z2476 80),(R (R Z5734 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3309,(R Z6596 u99 99),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z6850 u99 99),(R u65 Z69 65)⟩,⟨Z998,Z4579,Z998,Z998⟩,⟨Z1844,(R (R Z5264 u56 56) u120 120),Z1844,Z1844⟩,⟨Z2669,Z6048,Z2669,Z2669⟩⟩,⟨⟨Z286,Z3824,(R Z7220 u108 108),Z286⟩,⟨(R u24 Z1207 24),Z4782,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2057 103),Z5418,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2964,(R Z6252 u92 92),Z2964,Z2964⟩⟩,⟨⟨Z455,(R Z4133 u14 14),(R Z7546 u108 108),Z455⟩,⟨Z1420,Z4886,Z1420,Z1420⟩,⟨(R u109 Z2318 109),(R (R Z5581 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,(R Z6502 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4332,(R (R Z7780 u99 99) u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5137 u14 14),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R (R Z5770 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3331,(R Z6632 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z6918,(R u65 Z116 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4656,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5313,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6086,Z2734,Z2734⟩⟩,⟨⟨Z305,Z3876,Z7314,Z305⟩,⟨(R u93 Z1287 93),Z4804,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R (R Z5450 u56 56) u120 120),Z2152,Z2152⟩,⟨Z2989,Z6350,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z500 76),(R Z4186 u14 14),(R (R Z7604 u64 64) u99 99),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),(R Z5060 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z5634 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),(R Z6534 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4377,(R (R Z7822 u64 64) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5164 u14 14),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z5849 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3385,Z6666,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z6730 u64 64),(R u65 Z24 65)⟩,⟨Z934,Z4469,Z934,Z934⟩,⟨Z1760,Z5205,Z1760,Z1760⟩,⟨(R u49 Z2576 49),(R Z5986 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3756,(R (R Z7008 u64 64) u99 99),(R u76 Z181 76)⟩,⟨Z1114,Z4728,Z1114,Z1114⟩,⟨Z1965,Z5354,Z1965,Z1965⟩,⟨Z2787,Z6154,Z2787,Z2787⟩⟩,⟨⟨Z354,Z3994,Z7496,Z354⟩,⟨(R Z1355 u92 92),Z4836,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2199 43),Z5502,(R u43 Z2199 43),(R u43 Z2199 43)⟩,⟨Z3026,Z6394,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z593 76),Z4243,(R (R Z7714 u92 92) u108 108),(R u76 Z593 76)⟩,⟨(R u29 Z1507 29),(R Z5087 u14 14),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5700,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3258,(R Z6572 u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R Z6832 u92 92) u108 108),(R u1 Z42 1)⟩,⟨Z984,(R (R Z4538 u56 56) u120 120),Z984,Z984⟩,⟨Z1827,(R (R Z5231 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2628,Z6018,Z2628,Z2628⟩⟩,⟨⟨Z260,Z3795,(R (R Z7127 u64 64) u92 92),Z260⟩,⟨Z1187,(R Z4767 u14 14),Z1187,Z1187⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5387,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2927 113),Z6212,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4036 u56 56) u120 120),(R Z7533 u99 99),(R u80 Z390 80)⟩,⟨Z1404,Z4858,Z1404,Z1404⟩,⟨(R Z2268 u12 12),Z5539,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3056,Z6430,Z3056,Z3056⟩⟩,⟨⟨Z724,Z4296,(R Z7751 u108 108),Z724⟩,⟨(R u29 Z1556 29),(R Z5113 u14 14),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z5743 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3314 u120 120),(R Z6604 u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z6863 u108 108),Z88⟩,⟨(R u24 Z1002 24),Z4596,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1863,(R (R Z5273 u56 56) u120 120),Z1863,Z1863⟩,⟨(R Z2676 u120 120),(R Z6060 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z290,Z3847,(R (R Z7264 u64 64) u99 99),Z290⟩,⟨(R u24 Z1215 24),Z4787,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2063 103),Z5429,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2973,(R Z6266 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4142 u14 14),(R Z7550 u108 108),(R (R Z480 u12 12) u14 14)⟩,⟨Z1428,Z4895,Z1428,Z1428⟩,⟨(R u109 Z2322 109),Z5585,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6510 u92 92),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4342,(R (R Z7790 u64 64) u99 99),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1595 93),(R (R (R Z5144 u14 14) u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),(R (R Z5785 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R Z6640 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R Z6931 u64 64),(R u65 Z128 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4667,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1924,Z5317,Z1924,Z1924⟩,⟨Z2754,(R Z6098 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z323 u39 39),Z3880,(R (R Z7352 u64 64) u92 92),(R Z323 u39 39)⟩,⟨Z1304,Z4811,Z1304,Z1304⟩,⟨Z2158,Z5454,Z2158,Z2158⟩,⟨Z2993,Z6362,Z2993,Z2993⟩⟩,⟨⟨Z504,Z4195,(R Z7613 u108 108),Z504⟩,⟨(R u93 Z1489 93),(R Z5066 u14 14),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,(R Z6541 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z903,(R (R Z4406 u56 56) u120 120),(R Z7828 u108 108),Z903⟩,⟨Z1723,(R Z5177 u14 14),Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3424,Z6674,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z6684,(R u1 Z8 1)⟩,⟨Z920,Z4413,(R Z7842 u64 64),Z920⟩,⟨Z1733,(R Z5190 u14 14),Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z5872,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z164,Z3719,Z6954,Z164⟩,⟨(R u93 Z1070 93),Z4703,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z5325,Z1943,Z1943⟩,⟨Z2770,(R Z6126 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z332,Z3886,(R Z7370 u108 108),Z332⟩,⟨Z1321,Z4819,Z1321,Z1321⟩,⟨Z2180,Z5463,Z2180,Z2180⟩,⟨Z2998,Z6372,Z2998,Z2998⟩⟩,⟨⟨(R u43 Z525 43),Z4211,(R Z7626 u64 64),(R u43 Z525 43)⟩,⟨(R u93 Z1494 93),(R Z5073 u14 14),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z5661,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,Z6548,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R Z6778 u64 64),(R u65 Z29 65)⟩,⟨Z960,(R (R Z4497 u56 56) u120 120),Z960,Z960⟩,⟨(R u43 Z1774 43),Z5211,(R u43 Z1774 43),(R u43 Z1774 43)⟩,⟨(R u49 Z2587 49),(R Z5996 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z186,Z3762,Z7029,Z186⟩,⟨(R Z1143 u88 88),(R Z4753 u14 14),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R (R Z5369 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u103 Z2827 103),Z6178,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z363 24),Z4009,(R (R Z7515 u92 92) u108 108),(R u24 Z363 24)⟩,⟨Z1360,Z4842,Z1360,Z1360⟩,⟨(R u43 Z2211 43),Z5514,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3038,(R Z6408 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4254,(R (R Z7729 u64 64) u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5093 u14 14),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2457 u16 16),(R (R Z5713 u56 56) u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3291,(R Z6582 u99 99),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z6840,(R u65 Z62 65)⟩,⟨(R u24 Z990 24),Z4552,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1832,Z5238,Z1832,Z1832⟩,⟨Z2652,(R Z6026 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R Z273 u14 14),Z3811,(R Z7156 u108 108),(R Z273 u14 14)⟩,⟨(R Z1198 u88 88),Z4772,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,(R (R Z5408 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2942,Z6228,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4048,(R Z7539 u108 108),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),Z4867,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2306 45),Z5548,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,Z6444,Z3067,Z3067⟩⟩,⟨⟨(R u80 Z755 80),Z4310,(R Z7767 u64 64),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),(R Z5126 u14 14),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),(R (R Z5749 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3320,Z6614,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,Z6876,(R u1 Z99 1)⟩,⟨(R u24 Z1007 24),(R (R Z4608 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5294 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2681,Z6070,Z2681,Z2681⟩⟩,⟨⟨Z295,Z3861,(R Z7291 u64 64),Z295⟩,⟨(R (R u24 Z1227 24) u56 56),Z4797,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u109 Z2115 109),Z5438,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,Z6276,Z2982,Z2982⟩⟩,⟨⟨Z491,(R Z4172 u14 14),(R (R Z7581 u92 92) u108 108),Z491⟩,⟨(R Z1439 u12 12),(R (R Z4900 u56 56) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2328 109),(R (R Z5604 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6520 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z827 80),(R (R Z4356 u56 56) u120 120),(R Z7800 u108 108),(R u80 Z827 80)⟩,⟨(R u80 Z1648 80),(R (R (R Z5153 u14 14) u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2516 113),(R (R Z5811 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R (R Z6652 u64 64) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z6694,(R u1 Z16 1)⟩,⟨Z924,Z4422,Z924,Z924⟩,⟨Z1737,Z5194,Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z5958,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3730,(R Z6970 u64 64),(R u76 Z172 76)⟩,⟨(R u93 Z1083 93),(R (R Z4712 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,(R (R Z5336 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2780,(R Z6136 u99 99),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z342 103),(R Z3980 u14 14),Z7390,(R u103 Z342 103)⟩,⟨Z1327,Z4825,Z1327,Z1327⟩,⟨(R Z2185 u108 108),Z5474,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u43 Z3009 43),Z6380,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u76 Z539 76),Z4227,(R (R Z7696 u64 64) u92 92),(R u76 Z539 76)⟩,⟨(R u93 Z1498 93),(R Z5077 u14 14),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z5671,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3228,Z6558,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z35,Z3546,(R Z6805 u64 64),Z35⟩,⟨Z969,Z4504,Z969,Z969⟩,⟨Z1820,Z5219,Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R Z6004 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,Z7082,(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R Z4757 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1976,Z5375,Z1976,Z1976⟩,⟨Z2831,Z6194,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z372 24),Z4016,(R (R Z7521 u64 64) u92 92),(R u24 Z372 24)⟩,⟨Z1376,Z4848,Z1376,Z1376⟩,⟨(R u43 Z2245 43),(R (R Z5528 u56 56) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3048 u107 107),(R Z6416 u99 99),(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨(R u80 Z708 80),Z4268,(R Z7735 u99 99),(R u80 Z708 80)⟩,⟨(R u93 Z1534 93),(R Z5100 u14 14),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5721 u56 56) u120 120),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3297,(R Z6590 u99 99),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z6847 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z995 24),(R (R Z4573 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1836,Z5255,Z1836,Z1836⟩,⟨Z2663,Z6034,Z2663,Z2663⟩⟩,⟨⟨Z282,Z3820,(R Z7206 u99 99),Z282⟩,⟨(R u24 Z1203 24),Z4777,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5414 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2958,Z6242,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z446 65),(R Z4128 u14 14),Z7543,(R u65 Z446 65)⟩,⟨Z1415,Z4874,Z1415,Z1415⟩,⟨(R u109 Z2315 109),Z5569,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R Z6496 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4319,(R (R Z7777 u99 99) u108 108),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z5134 u14 14) u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2502 49),Z5754,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3327,Z6622,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,(R Z6900 u64 64),(R u1 Z103 1)⟩,⟨Z1019,Z4618,Z1019,Z1019⟩,⟨(R u45 Z1880 45),Z5306,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2713 113),Z6080,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z299,Z3873,(R Z7311 u99 99),Z299⟩,⟨Z1278,Z4801,Z1278,Z1278⟩,⟨Z2149,Z5442,Z2149,Z2149⟩,⟨Z2986,Z6286,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4176 u14 14) u56 56) u120 120),(R Z7590 u108 108),(R u76 Z497 76)⟩,⟨(R u29 Z1476 29),(R Z5057 u14 14),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R (R Z5621 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6528 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4366,(R Z7816 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5161 u14 14) u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z5816,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3378,Z6660,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6704,(R u65 Z21 65)⟩,⟨Z931,Z4452,Z931,Z931⟩,⟨Z1756,Z5198,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z5976,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3737,(R Z6992 u99 99),(R u76 Z178 76)⟩,⟨(R u24 Z1107 24),(R (R Z4719 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1962,(R (R Z5348 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6146,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3988,Z7493,(R u103 Z346 103)⟩,⟨Z1351,Z4831,Z1351,Z1351⟩,⟨(R u43 Z2192 43),Z5492,(R u43 Z2192 43),(R u43 Z2192 43)⟩,⟨Z3017,Z6388,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4238 u56 56) u120 120),(R (R Z7711 u64 64) u92 92),(R u76 Z546 76)⟩,⟨(R u29 Z1502 29),(R (R (R Z5084 u14 14) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5689 u56 56) u120 120),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3242,(R Z6566 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R Z6817 u64 64),(R u1 Z39 1)⟩,⟨Z979,Z4528,Z979,Z979⟩,⟨Z1824,Z5224,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6012,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7088 u108 108),(R u65 Z232 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z4764 u14 14) u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2019 103),Z5381,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2893,(R Z6206 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4033 u56 56) u120 120),(R Z7530 u64 64),(R u80 Z384 80)⟩,⟨Z1386,(R (R Z4855 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2253,Z5533,Z2253,Z2253⟩,⟨Z3052,(R Z6424 u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z713 80),Z4280,(R Z7748 u108 108),(R u80 Z713 80)⟩,⟨Z1553,(R Z5108 u14 14),Z1553,Z1553⟩,⟨(R u80 Z2477 80),Z5735,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3311 u120 120),(R (R Z6598 u64 64) u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R (R Z6855 u64 64) u99 99),(R u65 Z70 65)⟩,⟨Z999,Z4580,Z999,Z999⟩,⟨Z1856,Z5265,Z1856,Z1856⟩,⟨Z2670,Z6050,Z2670,Z2670⟩⟩,⟨⟨Z287,Z3825,(R (R Z7247 u64 64) u92 92),Z287⟩,⟨(R u24 Z1209 24),Z4783,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2058 103),Z5422,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2965,Z6256,Z2965,Z2965⟩⟩,⟨⟨Z459,(R Z4134 u14 14),(R Z7547 u108 108),Z459⟩,⟨Z1422,Z4887,Z1422,Z1422⟩,⟨(R u109 Z2319 109),(R (R Z5582 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3083,(R Z6504 u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4333,(R (R (R Z7781 u64 64) u99 99) u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5138 u14 14),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z5771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,(R Z6634 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z6924,(R u65 Z117 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4657 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5314,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6090,Z2742,Z2742⟩⟩,⟨⟨Z308,Z3877,Z7315,Z308⟩,⟨(R u93 Z1292 93),Z4806,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z5451,Z2154,Z2154⟩,⟨Z2990,Z6352,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z501 76),(R Z4188 u14 14),(R Z7605 u108 108),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),(R Z5061 u14 14),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z5635,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),(R Z6536 u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4384,(R Z7824 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5174 u14 14) u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z5850,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3390,Z6668,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z6747 u64 64),(R u65 Z25 65)⟩,⟨Z936,Z4476,Z936,Z936⟩,⟨Z1761,Z5207,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z5988 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3758,(R Z7016 u108 108),(R u76 Z182 76)⟩,⟨Z1127,Z4731,Z1127,Z1127⟩,⟨Z1966,Z5356,Z1966,Z1966⟩,⟨Z2802,Z6156,Z2802,Z2802⟩⟩,⟨⟨(R u24 Z356 24),Z3996,(R Z7500 u64 64),(R u24 Z356 24)⟩,⟨(R Z1356 u92 92),Z4837,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2203 43),(R (R Z5503 u56 56) u120 120),(R u43 Z2203 43),(R u43 Z2203 43)⟩,⟨Z3029,Z6396,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4244,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5088 u14 14),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z5701,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3259,(R (R Z6574 u99 99) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R Z6833 u92 92),(R u1 Z43 1)⟩,⟨Z985,(R (R Z4539 u56 56) u120 120),Z985,Z985⟩,⟨Z1828,Z5233,Z1828,Z1828⟩,⟨Z2648,Z6020,Z2648,Z2648⟩⟩,⟨⟨Z263,Z3797,(R Z7130 u108 108),Z263⟩,⟨Z1193,Z4768,Z1193,Z1193⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5388,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2928 113),Z6214,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z392,Z4039,(R Z7534 u99 99),Z392⟩,⟨Z1406,Z4861,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z5540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3060,Z6432,Z3060,Z3060⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4297 u56 56) u120 120),(R Z7752 u108 108),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5114 u14 14),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2491 49),Z5745,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3315 u120 120),Z6606,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z6866 u108 108),(R u1 Z89 1)⟩,⟨Z1003,Z4603,Z1003,Z1003⟩,⟨(R (R Z1865 u99 99) u108 108),Z5274,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2677 u120 120),Z6062,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z291,Z3854,(R Z7272 u108 108),Z291⟩,⟨(R u24 Z1218 24),Z4789,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2067,Z5431,Z2067,Z2067⟩,⟨Z2975,(R Z6268 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R Z483 u12 12),(R Z4144 u14 14),(R (R Z7551 u64 64) u108 108),(R Z483 u12 12)⟩,⟨Z1431,Z4896,Z1431,Z1431⟩,⟨(R u109 Z2323 109),Z5586,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6512 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4344,(R (R Z7793 u64 64) u99 99),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1606,(R Z5145 u14 14),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z5787,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,(R Z6644 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3708,Z6946,(R Z139 u99 99)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4672,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1930,Z5318,Z1930,Z1930⟩,⟨(R Z2757 u56 56),Z6102,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z324 u39 39),Z3881,(R Z7355 u108 108),(R Z324 u39 39)⟩,⟨Z1307,Z4812,Z1307,Z1307⟩,⟨Z2159,Z5457,Z2159,Z2159⟩,⟨Z2994,Z6364,Z2994,Z2994⟩⟩,⟨⟨Z505,Z4196,(R Z7615 u108 108),Z505⟩,⟨(R u93 Z1490 93),(R (R (R Z5069 u14 14) u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3201,(R Z6542 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z904,(R (R Z4407 u56 56) u120 120),(R (R Z7829 u64 64) u108 108),Z904⟩,⟨Z1727,(R (R (R Z5183 u14 14) u56 56) u120 120),Z1727,Z1727⟩,⟨(R u49 Z2529 49),Z5868,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3425,Z6676,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R Z6686 u64 64),(R u1 Z9 1)⟩,⟨Z921,Z4415,Z7844,Z921⟩,⟨Z1734,(R Z5191 u14 14),Z1734,Z1734⟩,⟨(R u113 Z2550 113),Z5934,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3722,(R Z6958 u64 64),(R Z165 u12 12)⟩,⟨(R u93 Z1076 93),Z4708,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z5326,Z1946,Z1946⟩,⟨Z2777,(R Z6128 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z336 103),Z3894,(R Z7376 u64 64),(R u103 Z336 103)⟩,⟨Z1322,(R (R Z4822 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2182,Z5464,Z2182,Z2182⟩,⟨Z2999,(R Z6374 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z530 43),Z4216,(R Z7631 u64 64),(R u43 Z530 43)⟩,⟨(R u93 Z1495 93),(R Z5074 u14 14),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2381,Z5662,Z2381,Z2381⟩,⟨Z3208,Z6550,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R Z6795 u92 92),(R u65 Z30 65)⟩,⟨Z962,(R (R Z4498 u56 56) u120 120),Z962,Z962⟩,⟨(R Z1788 u39 39),Z5212,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z5998,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3763,(R Z7030 u64 64),(R u76 Z187 76)⟩,⟨(R Z1144 u88 88),(R Z4754 u14 14),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1973,Z5370,Z1973,Z1973⟩,⟨Z2828,Z6180,Z2828,Z2828⟩⟩,⟨⟨(R u24 Z365 24),Z4010,(R Z7516 u92 92),(R u24 Z365 24)⟩,⟨Z1368,(R (R Z4845 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u43 Z2212 43),(R (R Z5517 u56 56) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3043,Z6410,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4256,(R (R Z7731 u64 64) u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5095 u14 14),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5714,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3293,(R Z6584 u99 99),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z6841 u108 108),(R u65 Z63 65)⟩,⟨Z991,Z4553,Z991,Z991⟩,⟨Z1833,(R (R Z5243 u56 56) u120 120),Z1833,Z1833⟩,⟨(R Z2653 u56 56),(R Z6027 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z276,Z3813,(R (R Z7157 u64 64) u108 108),Z276⟩,⟨(R Z1199 u88 88),Z4773,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5409,Z2041,Z2041⟩,⟨Z2946,(R Z6230 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4122 u14 14),Z7540,(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z4869,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z5555 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3068,(R Z6446 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u80 Z757 80),Z4314,(R (R Z7769 u99 99) u108 108),(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),(R Z5127 u14 14),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2498 49),Z5750,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3321,Z6616,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R Z6877 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z1008 24),Z4611,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1870 u108 108),Z5295,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2682 49),(R Z6074 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3864,Z7307,Z296⟩,⟨Z1254,Z4798,Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R (R Z5439 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2983,Z6278,Z2983,Z2983⟩⟩,⟨⟨Z492,(R (R (R Z4173 u14 14) u56 56) u120 120),(R Z7582 u92 92),Z492⟩,⟨(R u29 Z1471 29),Z4901,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,(R (R Z5613 u56 56) u120 120),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6522 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4359,(R Z7801 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5154 u14 14),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z5812 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3372,Z6654,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6696,(R u1 Z18 1)⟩,⟨Z926,Z4428,Z926,Z926⟩,⟨Z1749,Z5195,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z5962,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z173,Z3732,(R Z6984 u92 92),Z173⟩,⟨Z1091,(R (R Z4715 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1951,Z5338,Z1951,Z1951⟩,⟨(R Z2781 u120 120),Z6138,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z343,Z3983,(R Z7396 u64 64),Z343⟩,⟨Z1341,Z4826,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R Z5477 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u43 Z3011 43),Z6382,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u76 Z541 76),Z4228,(R (R (R Z7698 u92 92) u99 99) u108 108),(R u76 Z541 76)⟩,⟨(R u93 Z1499 93),(R Z5078 u14 14),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5673,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3234 u64 64),Z6560,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R Z6807 u92 92),(R u1 Z36 1)⟩,⟨Z970,Z4507,Z970,Z970⟩,⟨Z1821,Z5220,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6006,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3769,Z7085,(R u1 Z207 1)⟩,⟨Z1148,(R Z4758 u14 14),Z1148,Z1148⟩,⟨(R u103 Z2011 103),(R (R Z5378 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2832 103),Z6196,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z380,Z4024,(R Z7522 u99 99),Z380⟩,⟨Z1380,Z4849,Z1380,Z1380⟩,⟨(R u43 Z2247 43),Z5529,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3049 u107 107),Z6418,(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨(R u80 Z710 80),Z4272,(R (R Z7740 u64 64) u99 99),(R u80 Z710 80)⟩,⟨(R u93 Z1535 93),(R Z5101 u14 14),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2470 80),Z5723,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3303,(R Z6592 u99 99),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R Z6848 u99 99),(R u65 Z67 65)⟩,⟨(R u24 Z996 24),(R (R Z4574 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1837,Z5258,Z1837,Z1837⟩,⟨Z2664,Z6038,Z2664,Z2664⟩⟩,⟨⟨Z283,Z3821,Z7207,Z283⟩,⟨(R u24 Z1204 24),(R (R Z4780 u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5415,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2959,Z6244,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z447 65),(R Z4130 u14 14),Z7544,(R u65 Z447 65)⟩,⟨Z1417,Z4875,Z1417,Z1417⟩,⟨(R u109 Z2316 109),Z5570,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R (R Z6498 u92 92) u99 99),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4322,(R (R Z7778 u99 99) u108 108),(R u80 Z806 80)⟩,⟨(R u93 Z1583 93),(R Z5135 u14 14),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,Z6624,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z6909,(R u1 Z104 1)⟩,⟨Z1025,Z4620,Z1025,Z1025⟩,⟨(R Z1894 u39 39),(R (R Z5308 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2714 113),Z6082,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3874,Z7312,Z300⟩,⟨(R u93 Z1281 93),Z4802,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z5443,Z2150,Z2150⟩,⟨Z2987,Z6288,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z498 76),(R Z4180 u14 14),(R Z7596 u64 64),(R u76 Z498 76)⟩,⟨(R u29 Z1483 29),(R Z5058 u14 14),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z5623,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6530 u64 64) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4367,(R Z7818 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5162 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R (R Z5847 u56 56) u120 120),Z2522,Z2522⟩,⟨Z3382,Z6662,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z6708 u64 64),(R u65 Z22 65)⟩,⟨Z932,(R (R Z4456 u56 56) u120 120),Z932,Z932⟩,⟨Z1758,Z5201,Z1758,Z1758⟩,⟨(R u113 Z2558 113),Z5978,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z179,Z3739,(R Z6994 u108 108),Z179⟩,⟨(R u24 Z1108 24),(R (R Z4720 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1963,Z5352,Z1963,Z1963⟩,⟨Z2785,Z6148,Z2785,Z2785⟩⟩,⟨⟨Z347,Z3990,(R Z7494 u108 108),Z347⟩,⟨Z1353,(R (R Z4834 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u43 Z2197 43),Z5493,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u43 Z3018 43),Z6390,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4239 u56 56) u120 120),(R (R Z7712 u92 92) u108 108),(R Z564 u107 107)⟩,⟨(R u29 Z1504 29),(R Z5085 u14 14),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z5690,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3243,(R Z6568 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z6829 u92 92),(R u1 Z40 1)⟩,⟨Z980,Z4535,Z980,Z980⟩,⟨Z1825,Z5225,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6014,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3793,Z7090,Z244⟩,⟨(R u24 Z1158 24),(R Z4765 u14 14),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2023 103),Z5383,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2895 49),(R Z6208 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z386,(R (R Z4034 u56 56) u120 120),(R Z7531 u99 99),Z386⟩,⟨Z1401,Z4856,Z1401,Z1401⟩,⟨Z2254,Z5535,Z2254,Z2254⟩,⟨Z3054,Z6426,Z3054,Z3054⟩⟩,⟨⟨Z715,Z4285,(R Z7749 u108 108),Z715⟩,⟨(R u29 Z1554 29),(R (R (R Z5111 u14 14) u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2481 80),Z5736,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3312 u120 120),(R (R Z6600 u64 64) u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z6856 u108 108),(R u65 Z71 65)⟩,⟨(R u24 Z1000 24),Z4583,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1857,Z5266,Z1857,Z1857⟩,⟨Z2674,Z6052,Z2674,Z2674⟩⟩,⟨⟨Z288,Z3830,(R Z7250 u108 108),Z288⟩,⟨(R u24 Z1212 24),Z4784,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2060 103),Z5424,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2968,(R Z6258 u99 99),Z2968,Z2968⟩⟩,⟨⟨Z469,(R Z4136 u14 14),(R Z7548 u108 108),Z469⟩,⟨Z1424,Z4888,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R (R Z5583 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,(R (R Z6506 u92 92) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z813 80),Z4334,(R (R Z7786 u64 64) u99 99),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),(R Z5139 u14 14),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R (R Z5783 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,(R Z6636 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R Z6925 u108 108),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),(R (R Z4659 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5315,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,Z6092,Z2743,Z2743⟩⟩,⟨⟨Z314,Z3878,Z7318,Z314⟩,⟨(R u93 Z1293 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5452,Z2156,Z2156⟩,⟨Z2991,(R Z6358 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z502,Z4192,(R Z7611 u64 64),Z502⟩,⟨(R u93 Z1487 93),(R Z5062 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),Z6538,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,Z4388,(R Z7825 u108 108),Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5175 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z5851,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,(R Z6670 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z6757 u108 108),(R u65 Z26 65)⟩,⟨Z957,Z4478,Z957,Z957⟩,⟨Z1762,Z5208,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z5990,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z183,Z3759,(R Z7018 u108 108),Z183⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨Z1968,(R (R Z5359 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2805,Z6158,Z2805,Z2805⟩⟩,⟨⟨Z357,Z3998,(R Z7512 u92 92),Z357⟩,⟨(R Z1357 u92 92),Z4838,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2205 43),(R (R Z5504 u56 56) u120 120),(R u43 Z2205 43),(R u43 Z2205 43)⟩,⟨Z3030,(R Z6398 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4247,(R (R Z7722 u64 64) u92 92),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5090 u14 14),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R (R Z5702 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3260,(R (R Z6576 u99 99) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R Z6834 u92 92),(R u1 Z44 1)⟩,⟨Z986,(R (R Z4540 u56 56) u120 120),Z986,Z986⟩,⟨Z1829,Z5234,Z1829,Z1829⟩,⟨(R Z2649 u56 56),Z6022,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),Z3799,(R (R Z7144 u64 64) u99 99),(R Z268 u14 14)⟩,⟨(R Z1195 u88 88),Z4769,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2027 103),Z5389,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),Z6216,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4040,(R Z7536 u99 99),(R u80 Z394 80)⟩,⟨(R Z1407 u92 92),Z4863,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2298 45),Z5541,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3061,Z6434,Z3061,Z3061⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4298 u56 56) u120 120),(R (R Z7753 u64 64) u108 108),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5115 u14 14),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),Z5746,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3316 u120 120),Z6608,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z6867 u108 108),(R u1 Z90 1)⟩,⟨Z1004,(R (R Z4605 u56 56) u120 120),Z1004,Z1004⟩,⟨(R (R Z1866 u99 99) u108 108),Z5278,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2678,Z6064,Z2678,Z2678⟩⟩,⟨⟨Z292,Z3855,(R (R Z7277 u64 64) u108 108),Z292⟩,⟨(R u24 Z1222 24),Z4792,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2069,Z5433,Z2069,Z2069⟩,⟨Z2976,Z6270,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z486 76),(R Z4152 u14 14),(R Z7556 u64 64),(R u76 Z486 76)⟩,⟨(R Z1434 u12 12),Z4897,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2324 109),Z5588,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6514 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4350,(R (R Z7795 u64 64) u99 99),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u24 Z1617 24),(R Z5146 u14 14),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2513 113),(R (R Z5798 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3353,(R Z6646 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z6950 u99 99),Z141⟩,⟨Z1042,(R (R Z4694 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1936,Z5320,Z1936,Z1936⟩,⟨(R Z2758 u56 56),Z6106,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z325 u39 39),Z3882,(R Z7361 u64 64),(R Z325 u39 39)⟩,⟨Z1310,Z4814,Z1310,Z1310⟩,⟨Z2170,(R (R Z5460 u56 56) u120 120),Z2170,Z2170⟩,⟨Z2995,(R Z6366 u99 99),Z2995,Z2995⟩⟩,⟨⟨Z510,Z4197,(R (R Z7617 u64 64) u108 108),Z510⟩,⟨(R u93 Z1491 93),(R Z5070 u14 14),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z5656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3202,(R Z6543 u108 108),Z3202,Z3202⟩⟩,⟨⟨Z905,(R (R Z4408 u56 56) u120 120),(R (R Z7831 u64 64) u108 108),Z905⟩,⟨Z1729,(R (R (R Z5187 u14 14) u56 56) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2530 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3427,Z6678,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
