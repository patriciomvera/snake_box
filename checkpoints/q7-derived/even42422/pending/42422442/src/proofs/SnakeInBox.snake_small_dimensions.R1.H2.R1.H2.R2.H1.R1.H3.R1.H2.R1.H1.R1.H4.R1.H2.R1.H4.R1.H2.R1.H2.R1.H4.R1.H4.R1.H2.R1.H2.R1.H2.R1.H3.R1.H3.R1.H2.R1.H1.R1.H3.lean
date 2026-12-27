import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s30186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443547838) (lf 7969822192339821985828) (lf 57349)) (node (lf 972878684850667668) (lf 15033172035) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516139) (lf 8855401012569777553438) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1130512368053829652) (lf 2056403) (lf 2056403))) (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652258) (lf 1144026463994478659) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115557171377) (lf 7896071249239915102252) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 882796796832153638) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3440987) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458762415) (lf 7896125277042280857616) (lf 131404458762415) (lf 131404458762415)) (node (lf 5167947789) (lf 8855355989767643299894) (lf 5167947789) (lf 5167947789)) (node (lf 7315742797) (lf 1130533263338471512) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108257235077) (lf 864780748853870616) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 139648446742556) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 1130538755527983112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 101165002326036) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597575) (lf 3293443) (lf 1597575) (lf 1597575)) (node (lf 103914386137229) (lf 878301994572759086) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 131953073193006) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268778629) (lf 3522871) (lf 10268778629) (lf 10268778629)) (node (lf 59926403964965) (lf 1144046255204073539) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940565911115702338) (lf 8264952088618760306734) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638241477) (lf 1130511270421233712) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854093) (lf 3195245) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695688721) (lf 98966247473176) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040845511) (lf 9371900858127027437632) (lf 16040845511) (lf 16040845511)) (node (lf 1080994218401956012) (lf 76974940848136) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47832447000599) (lf 783715955829489692) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 9371810766343270563868) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1130511268005314572) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547861) (lf 91269531746326) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 1144013269854871604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 116561118134336) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 16845930564) (lf 1827031) (lf 1827031))) (node (node (lf 24740957921293) (lf 3195205) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 100065222246416) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736550504384708614) (lf 9371900848231422787630) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 972878684984377400) (lf 7986798631) (lf 7986798631))) (node (node (lf 792713258540826760) (lf 3416479) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607889) (lf 8855247886883911794712) (lf 132504104607889) (lf 132504104607889)) (node (lf 184725470445584) (lf 9372026969911710318676) (lf 184725470445584) (lf 184725470445584)) (node (lf 16040943791) (lf 78074720927756) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488007) (lf 10940039198) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054346960920) (lf 10403037198) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 17114783927) (lf 107763145932836) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 963875884313002048) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 139652339056726) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 16846340214) (lf 843877) (lf 843877))) (node (node (lf 112710479126669) (lf 3244369) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060967) (lf 7527055287578597376016) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638143113) (lf 8855355988668131672116) (lf 15638143113) (lf 15638143113)) (node (lf 197919610052710) (lf 1098986071620747332) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 46731190509587) (lf 864770297789153296) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 9371954879332323426328) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 1130500272620437512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 8560027917512914272268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759285257) (lf 11543085091) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 8264961087021922041886) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939)) (node (lf 135256306680024) (lf 135253084520516) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 90119) (lf 1040481) (lf 8560262117887677497380) (lf 90119)) (node (lf 237595) (lf 17046683683) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 9372026940224896368670) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130533258775068692) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13745036271621) (lf 3457327) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 1144030864524427348) (lf 1400875) (lf 1400875)) (node (lf 106115624304816) (lf 7822338316140471222316) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 972868789379727398) (lf 1876069) (lf 1876069))) (node (node (lf 9731956871) (lf 3318163) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 9371900831738748370960) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 9371909859828724056118) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1130538760896692312) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136348821) (lf 954846689523949592) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 7084333436405832597532) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 698140415009931276) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 130851816718356) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 990895282651873428) (lf 1144009971319988270) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 116560312827956) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1107970730551590934) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 9371630615761105649680) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295867589) (lf 8264961095818015064110) (lf 14295867589) (lf 14295867589)) (node (lf 15906676901) (lf 1044931880975925296) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473615) (lf 3285391) (lf 3288473615) (lf 3288473615)) (node (lf 62126769446929) (lf 117657945423896) (lf 62126769446929) (lf 62126769446929)) (node (lf 122059348295822) (lf 8855446067257749012544) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826438324271) (lf 82472499068936) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 87421443301523) (lf 864780749122306076) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 9371864809538799108124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 1130522263121756172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 118757322850326) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074084997) (lf 3490067) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 954863182198366262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864795044384964764) (lf 139650862661696) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826975) (lf 14496235547) (lf 1826975) (lf 1826975))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 117657408552976) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036103) (lf 8855446057362144362542) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 1071957876786708536) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 8855256894083166552088) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16309199059) (lf 9372026976508780085344) (lf 16309199059) (lf 16309199059)) (node (lf 17114718383) (lf 6051207673089068548108) (lf 17114718383) (lf 17114718383))) (node (node (lf 6715326495144419672198) (lf 864780749256523806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 7084324430306089467934) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 1130494775464869902) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310192311) (lf 129753378816036) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631049378) (lf 1008913531800387648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 7084333445201925619756) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 882795697320525860) (lf 942187) (lf 942187))) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 34637770711055) (lf 7084360451406527102992) (lf 34637770711055) (lf 34637770711055)) (node (lf 127557845958792) (lf 8265105214304626065460) (lf 127557845958792) (lf 127557845958792)) (node (lf 1908967) (lf 972886381565771846) (lf 1908967) (lf 1908967))) (node (node (lf 46732801155093) (lf 1008885487811190800) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 8855148809891132719132) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 1130511267736879112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161841) (lf 90169483231246) (lf 7584161841) (lf 7584161841))) (node (node (lf 10330428896601853558792) (lf 12080930868) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639157) (lf 7822284265248361283614) (lf 12416639157) (lf 12416639157)) (node (lf 679963) (lf 698140415546802196) (lf 679963) (lf 679963)) (node (lf 135255501242552) (lf 129756868477016) (lf 135255501242552) (lf 135255501242552))))) (node (node (node (node (lf 1106053) (lf 925761) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 123156845821996) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 1130538756333289492) (lf 794717) (lf 794717))) (node (node (lf 1188963496369373188) (lf 3244337) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745468587) (lf 1144031961552699459) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 8855392013067104190508) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1130533259983028262) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 9371954874934276915216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629901) (lf 7822338327135587500096) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1130537662458789992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 738675560435449868) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 6789140490831622602772) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 3227913) (lf 872488965) (lf 872488965)) (node (lf 34636696838159) (lf 864790088998453300) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 105565330604086) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 16845684774) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 86871082516496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295801989) (lf 7822284274044454305838) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 1071953478740197424) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3195253) (lf 3288473609) (lf 3288473609)) (node (lf 97318524526737) (lf 7084324427007554584600) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978770662473870) (lf 8855392030659290234956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194347) (lf 101164197019656) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985504407) (lf 963859940924637212) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407757334) (lf 9371909845535072895004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1130533258238197772) (lf 1777753) (lf 1777753)) (node (lf 69826975162423) (lf 134150485868566) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 131955086458956) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 16846225512) (lf 794719) (lf 794719))) (node (node (lf 112709673787531) (lf 3293511) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 6420241635954756255760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15637995717) (lf 8264961099116549947444) (lf 15637995717) (lf 15637995717)) (node (lf 16040911015) (lf 1130512371275055172) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3277185) (lf 12013707411) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 8265006119719660945432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 698139315229851656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211053) (lf 101164465455116) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551489900678) (lf 954849988058832926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 8264925058224903012382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 1130511268139532302) (lf 15101272277) (lf 15101272277)) (node (lf 16577896633) (lf 118758396592166) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1044925283906158628) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3408215) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 7527091316375616405520) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 9371954894725486215220) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1130533262130511942) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 1143993478645571600) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 1044920334828765192) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 135249460641806) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094462613) (lf 13691543628) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 9371810767442782191646) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 738675560972320788) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 135255768875116) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 10478020865789331144716) (lf 1008900880973979692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1130494776001740822) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907719) (lf 3359031) (lf 9731907719) (lf 9731907719)) (node (lf 15772016811) (lf 1144037461594194016) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1130537658029604902) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 3228009) (lf 11745353871) (lf 11745353871)) (node (lf 26941189365777) (lf 8855139800492854706200) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097464460) (lf 9371864829330008408128) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 1099009161364930670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238247673875) (lf 1143997876692082712) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772796967) (lf 7527136358968959959068) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 1130500272888872972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 9002749779680795328532) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 1008905279020490804) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499757) (lf 123157516910646) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 12349300792) (lf 15101321431) (lf 15101321431))) (node (node (lf 15944059559947) (lf 3440961) (lf 15944059559947) (lf 15944059559947)) (node (lf 90673421238059478307602444) (lf 9371657637358869921808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 882806692436803640) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015049) (lf 3187075) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849681) (lf 8264925054926368129048) (lf 132503030849681) (lf 132503030849681)) (node (lf 7584096273) (lf 9371954907919625748556) (lf 7584096273) (lf 7584096273)) (node (lf 140203907735727) (lf 129751499767816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 1080953531236483100) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 94568603549726) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1130537656284774412) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880279) (lf 8707908120375079010326) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 918839888039215168) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 131955623329876) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095064) (lf 16846274670) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 86321394720901) (lf 3457357) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488437388) (lf 8855211853688846254096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15637995657) (lf 8265006135112823734324) (lf 15637995657) (lf 15637995657)) (node (lf 1908841) (lf 1062957274601717828) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 774698305241579536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8855355973274968883224) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 16845438984) (lf 48933972254741) (lf 48933972254741)) (node (lf 925807) (lf 135249326424076) (lf 925807) (lf 925807))) (node (node (lf 48929945346069) (lf 1008913529518686238) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 8264952079822667284510) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843417) (lf 1130522263255973902) (lf 1843417) (lf 1843417)) (node (lf 16443580633) (lf 135251742343216) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 1008918473160097859) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592313) (lf 7084369473998944649260) (lf 4362592313) (lf 4362592313)) (node (lf 1892547) (lf 1107975678689460260) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 7822284257551779889168) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996997) (lf 7896071254737473241142) (lf 5167996997) (lf 5167996997)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657349) (lf 10939990040) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740197) (lf 116558702215196) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1130534357481406472) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 9002686729286012026900) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 119307280490633) (lf 14362632278) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 8265096195010743402526) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 828747553519894548) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 7231871364596804927524) (lf 8523800687) (lf 8523800687)))))) (node (node (node (node (node (lf 90117) (lf 1148555359906676926) (lf 8560118002699601379364) (lf 90117)) (node (lf 972878684850667656) (lf 15033983072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 9371909846634584522782) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 972862741596012564) (lf 1728667) (lf 1728667))) (node (node (lf 7305658333200028598407) (lf 3506477) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 963886874261880899) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 869299194305118384) (lf 8265006130714777223212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 3473755) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 8855355968876922372112) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315496973) (lf 8265096208204882935862) (lf 7315496973) (lf 7315496973)) (node (lf 7315742765) (lf 1071975468972752984) (lf 7315742765) (lf 7315742765))) (node (node (lf 117110136316053) (lf 864774695835664408) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 8264916049926136627228) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 698136016963354636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 118757188632596) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1204363) (lf 3326211) (lf 1204363) (lf 1204363)) (node (lf 121506572181645) (lf 864786796906020910) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 139649654702126) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 1130533258909286422) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268844169) (lf 3178809) (lf 10268844169) (lf 10268844169)) (node (lf 33538393350181) (lf 1144046259834699888) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953868503918561476612) (lf 8855247898978539700270) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241445) (lf 891809493645049904) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973581) (lf 3244397) (lf 1140973581) (lf 1140973581)) (node (lf 35737416605713) (lf 105563317338136) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966907023) (lf 8265105220901695832128) (lf 14966907023) (lf 14966907023)) (node (lf 1067481769849749676) (lf 9076428662987640897544) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650327059) (lf 810737553593761820) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508503) (lf 7896125283639350624284) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 891797947766325260) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 96767089967126) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 4630814725) (lf 4630814725)) (node (lf 999886538786652302) (lf 864791194952532022) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 117660629778496) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 13288128539) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 3227973) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 105562780467216) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761479) (lf 8265105211006091182126) (lf 1761479) (lf 1761479)) (node (lf 6912794663) (lf 1130522266074546232) (lf 6912794663) (lf 6912794663))) (node (node (lf 96766755192972) (lf 3441021) (lf 96766755192972) (lf 96766755192972)) (node (lf 864788446912544912) (lf 9371756720948718764056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513271053890715664) (lf 8855446079352376918102) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 17114718439) (lf 81373255860236) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532423) (lf 774706001822973982) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 123155906297886) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384981) (lf 16845488142) (lf 14564384981) (lf 14564384981)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 963875879145463872) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 131956428636256) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 747687708499165220) (lf 827427) (lf 827427))) (node (node (lf 112711552868493) (lf 3293521) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060943) (lf 8264925050528321617936) (lf 61026184060943) (lf 61026184060943)) (node (lf 127557845958852) (lf 8265096207105371308084) (lf 127557845958852) (lf 127557845958852)) (node (lf 197919610052708) (lf 1130537660042870852) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 29139004497941) (lf 918813493921341456) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 9372026936926361485336) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 828747552714588168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 925805) (lf 6789149493632830849036) (lf 925805) (lf 925805))) (node (node (lf 48929945329673) (lf 11544059948) (lf 48929945329673) (lf 48929945329673)) (node (lf 1405158271937314840) (lf 8855256897381701435422) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761931) (lf 1130534357884059662) (lf 761931) (lf 761931)) (node (lf 135256306679992) (lf 118760544075846) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 155655) (lf 1040449) (lf 8781695104366632828964) (lf 155655)) (node (lf 253979) (lf 17046986878) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1071941933398343700) (lf 1810525) (lf 1810525))) (node (node (lf 9739988966106397196292) (lf 3506479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154485291) (lf 1144030862041055299) (lf 3154485291) (lf 3154485291)) (node (lf 106115624272048) (lf 8265060173910305767468) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315726437) (lf 1130522264866586662) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 8855401004873196158992) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 8855446061760190873654) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1130533264412213352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6641530511650192507012) (lf 963853888912908312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 8264925057125391384604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1130485979237498892) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 134150351650836) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 990895282651873420) (lf 819754099167117364) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 123157382692916) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 11007123492) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 85771570872336) (lf 59927477723173) (lf 59927477723173)) (node (lf 15369609413) (lf 8855256906177794457646) (lf 15369609413) (lf 15369609413)) (node (lf 16443547845) (lf 1130531061630828592) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 3309935) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124826914795126800) (lf 123155503644696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130855441318030) (lf 9371954901322555981888) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826438291503) (lf 90169080578056) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615582834835) (lf 864776894858919964) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 8265096193911231774748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1044920335097200652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 127553416003606) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3162391) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 954870335600754742) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 14496784472) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 123154966773776) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503909063) (lf 9371954891426951331886) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 1130534360702631992) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 7527136356769936703512) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 698134917183275016) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 90169349013516) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 864777994370547742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 8855211861385427648542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777879) (lf 792718756098211854) (lf 1777879) (lf 1777879)) (node (lf 9372058511608756486326) (lf 130852890460196) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 4764917767) (lf 4764917767)) (node (lf 1026915284114751620) (lf 1080969474624847936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 8264925065921484406828) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 891802896575283236) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552966797) (lf 3473749) (lf 112711552966797) (lf 112711552966797)) (node (lf 61027123585063) (lf 8264952072126085890064) (lf 61027123585063) (lf 61027123585063)) (node (lf 127557845942408) (lf 8855401024664405458996) (lf 127557845942408) (lf 127557845942408)) (node (lf 16175145189) (lf 1130522267014070342) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801187861) (lf 1008913528579162128) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 9371657643955939688476) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 891797947497889800) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584161841) (lf 96766553096206) (lf 7584161841) (lf 7584161841))) (node (node (lf 10330573028832560988180) (lf 12215148598) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719513) (lf 7896071241543333707806) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955020955674) (lf 1130485979774369812) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 134155989614776) (lf 135254426697816) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 1138821) (lf 794689) (lf 1138821) (lf 1138821)) (node (lf 1269907) (lf 864785690951942188) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 131952938975276) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 16845553686) (lf 6510321693) (lf 6510321693))) (node (node (lf 1188963496839159814) (lf 3162419) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11611234443) (lf 1080987066810892384) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 9371900847131911159852) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1071947981182058534) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 9372026932528314974224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097464516) (lf 7896125303430559924288) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 1130538761970434152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957683957892) (lf 1080947480969371672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 8855247889082935050268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 747682759690207244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679253) (lf 7969732111551181389844) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 1409359877) (lf 1409359877)) (node (lf 52228882882575) (lf 918833290969448500) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074909) (lf 112162400469046) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 11811553307) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 7084261372214724771856) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125908377247941) (lf 7896071250339426730030) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1130534360165761072) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035244958226898321416) (lf 3277173) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 132503030849709) (lf 8855211858086892765208) (lf 132503030849709) (lf 132503030849709)) (node (lf 7584096333) (lf 8265105227498765598796) (lf 7584096333) (lf 7584096333)) (node (lf 140203907735783) (lf 107761266884616) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171548823) (lf 1008895937198424092) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 8855446047466539712540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1071941932861472780) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 135249997512726) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 1008906378532118582) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 139651667968076) (lf 8523358271) (lf 8523358271)) (node (lf 794713) (lf 15838961772) (lf 794713) (lf 794713))) (node (node (lf 95118293049483) (lf 3342663) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 7084324422609508073488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13356277897) (lf 7527136372163099492404) (lf 13356277897) (lf 13356277897)) (node (lf 16577781959) (lf 972885282054144068) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 10939924496) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 8855301930079440338968) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1130484879457419272) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 127552744914956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 8855220868584682405918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 891797947900542990) (lf 1777877) (lf 1777877)) (node (lf 16577798361) (lf 135251071254566) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 11208302727) (lf 11208302727)) (node (lf 30239724199943) (lf 1144019866924638272) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325151) (lf 7822230229749414133804) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 1062939682415673380) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582794) (lf 3424599) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122169870) (lf 8264961079325340647440) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925323) (lf 9372026952319524274228) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 1071965573368102982) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 734172511369134104) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 100066027552796) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 1130531058946473992) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074417) (lf 82473304375316) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307280507029) (lf 13691805772) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526453) (lf 7896125284738862252062) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 747682760227078164) (lf 2056413) (lf 2056413)) (node (lf 958573) (lf 135255903092846) (lf 958573) (lf 958573))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606868) (lf 1080958479508570156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 112161863598126) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 792718756635082774) (lf 761933) (lf 761933))) (node (node (lf 10268778631) (lf 3408183) (lf 10268778631) (lf 10268778631)) (node (lf 8633859947400709554314) (lf 1144037459110920259) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 9371954890327439704108) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1107976778201088038) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 3260777) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 7084261376612771282968) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 7896161332227578953792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 1108016360619688046) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 30238650343447) (lf 734173611149213724) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796951) (lf 7896071240443822080028) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038389123694614) (lf 828747552983023628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724904574675183108148) (lf 9076536755975767752724) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 2483134469) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 1080962874132160564) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499741) (lf 131953610063926) (lf 499741) (lf 499741)) (node (lf 1843423) (lf 16845832248) (lf 1843423) (lf 1843423))) (node (node (lf 24740957888523) (lf 3522881) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390292645) (lf 94567664025616) (lf 97318390292645) (lf 97318390292645)) (node (lf 1468229559387742274) (lf 7896125293534955274286) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7449927751) (lf 1130511270958104632) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 3219847) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 8855220865286147522584) (lf 106114751766673) (lf 106114751766673)) (node (lf 184725470445644) (lf 9372026965513663807564) (lf 184725470445644) (lf 184725470445644)) (node (lf 16175194287) (lf 130851011411976) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488019) (lf 1080949679992627228) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 95668115193886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346977364) (lf 1107970729880502284) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880247) (lf 91270471270436) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 1006706695) (lf 1006706695)) (node (lf 55528894341157) (lf 918839882200670272) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 139652204838996) (lf 4228243487) (lf 4228243487)) (node (lf 15101313244) (lf 16846323828) (lf 15101313244) (lf 15101313244))) (node (node (lf 95117487743109) (lf 3490125) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 9371720687753653223440) (lf 1433647) (lf 1433647)) (node (lf 15638143173) (lf 8855301945472603127860) (lf 15638143173) (lf 15638143173)) (node (lf 1621357445551800420) (lf 1130533261996294212) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1220629) (lf 783715955024183312) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 8265096191712208519192) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 738675560167014408) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584210993) (lf 6789140486433576091660) (lf 7584210993) (lf 7584210993))) (node (node (lf 31337759301641) (lf 1080950779504255006) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 8855247890182446678046) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272217) (lf 1044920335231418382) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 135252279214136) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 1080976071694614604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543153) (lf 8855256905078282829868) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 792724804284579878) (lf 1892515) (lf 1892515))) (node (node (lf 25840603766799) (lf 3277145) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 8265006115321614434320) (lf 105015240155303) (lf 105015240155303)) (node (lf 5167996941) (lf 8265006136212335362102) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234301610) (lf 1107994370387132486) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339658901) (lf 774708756306296856) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1098963530357309448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990128) (lf 90169885884436) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 119309428007061) (lf 14362894422) (lf 119309428007061) (lf 119309428007061)) (node (lf 499763) (lf 8855392005370522796062) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1130504671472320532) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 7969741127546529169444) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 155653) (lf 9408965512754617893054) (lf 7969876235535350530084) (lf 155653)) (node (lf 972878684850651272) (lf 16107462768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11584834534455200006170) (lf 8855446048566051340318) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 1130522263658627092) (lf 2056395) (lf 2056395))) (node (node (lf 1122313) (lf 3359023) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 1008922871206674499) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 869299194305118384) (lf 8855301941074556616748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 891803996086911014) (lf 1990819) (lf 1990819))) (node (node (lf 9731956875) (lf 3490139) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 9371864802941729341456) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 8265105215404137693238) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 1130534362850115672) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339626117) (lf 918823944382414872) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 8855211860285916020764) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 698139315498287116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 127553281785876) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 846763051944411276) (lf 1008901984982138926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 105565196386356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1071941933532561430) (lf 15101304989) (lf 15101304989))) (node (node (lf 684626317392527492) (lf 3211577) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 83572547584016) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940561512599404548) (lf 9371756733043346669614) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 1130512369932877872) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 3162479) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446957) (lf 112160387203096) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040648847) (lf 8855401031261475225664) (lf 16040648847) (lf 16040648847)) (node (lf 1080994217999302828) (lf 78074452492296) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47832447049751) (lf 819740898585133084) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 8265060165114212745244) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1130512367516958732) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443416757) (lf 101165136543766) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459926) (lf 864791188510081078) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 123158187999296) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 13288824902) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 3293509) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 112159850332176) (lf 97318390243469) (lf 97318390243469)) (node (lf 1892551) (lf 8855401021365870575662) (lf 1892551) (lf 1892551)) (node (lf 16040927463) (lf 1130531062167699512) (lf 16040927463) (lf 16040927463))) (node (node (lf 96766755192968) (lf 3473789) (lf 96766755192968) (lf 96766755192968)) (node (lf 1080961229026328720) (lf 7084369463003828371480) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 9371954913417183887446) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 6051198665889813790732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 131951999451166) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764505) (lf 738675560569667598) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781943) (lf 118758262374436) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 2617368583) (lf 2617368583)) (node (lf 125905692565637) (lf 1008911880586788928) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 139653010145376) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 792723704772952100) (lf 876647) (lf 876647))) (node (node (lf 95118293049477) (lf 3375445) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 8855220860888101011472) (lf 25841409253391) (lf 25841409253391)) (node (lf 118760544960648) (lf 8855392017465150701620) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175145191) (lf 1107993270875504708) (lf 16175145191) (lf 16175145191))) (node (node (lf 46731190542357) (lf 918841536031588368) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 86871887822876) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974708232082422267924) (lf 1130504670667014152) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194609) (lf 8707836057283482812428) (lf 7584194609) (lf 7584194609))) (node (node (lf 48932092846101) (lf 13087637548) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 9371765731446508404766) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 1130537656418992142) (lf 761883) (lf 761883)) (node (lf 135256306548920) (lf 135253218738246) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 155659) (lf 8523620417) (lf 9003074047650059616292) (lf 155659)) (node (lf 221203) (lf 17046683715) (lf 221203) (lf 221203)) (node (lf 1548443) (lf 105564659515436) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1130534358286712852) (lf 6510321749) (lf 6510321749))) (node (node (lf 9739988966106397196292) (lf 3178801) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468875) (lf 1008923970718318659) (lf 3154468875) (lf 3154468875)) (node (lf 106115490054320) (lf 8855355984270085161004) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852597349) (lf 1044926383417786406) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671497359) (lf 3162467) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651750) (lf 9371909838938003128336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793800333) (lf 9371954895824997842998) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 1071984265065775208) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822122132367603810436) (lf 1008895936929988632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 8855220867485170778140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 10403020812) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 135249863294996) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 819754092724666420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 131953475846196) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 16845668388) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3440955) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 8855139796094808195088) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931077) (lf 9371765740242601426990) (lf 13758931077) (lf 13758931077)) (node (lf 16443547813) (lf 1062946279485440048) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 131951596797976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130856783528078) (lf 9372026958916594040896) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503521126143666995246) (lf 91268592222216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879251) (lf 918823944650850332) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 9371900838335818137628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1130531059214909452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 129752439291926) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 963870381587324982) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 117661435084876) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 16846094424) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720907) (lf 3227975) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 131951059927056) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430036103) (lf 9372026949020989390894) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 7822284261949826400280) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551489900690) (lf 918821190502998046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 9371720695450234617886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 828747553117241358) (lf 14564384921) (lf 14564384921)) (node (lf 16577896681) (lf 134151425392676) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682161262724) (lf 1080969471201927232) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325175) (lf 8855220876281263800364) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 8855247882485865283600) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 9371909858729212428340) (lf 1679563) (lf 1679563)) (node (lf 1908965) (lf 1044943975603830854) (lf 1908965) (lf 1908965))) (node (node (lf 86321931657363) (lf 1080953530431176720) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 94568469331996) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1130512367248523272) (lf 134704470319301) (lf 134704470319301)) (node (lf 925745) (lf 101164599672846) (lf 925745) (lf 925745))) (node (node (lf 10330573028832560971784) (lf 12886237248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526455) (lf 8265006123018195828766) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 10403086356) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 135255500439656) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 1729451533659799616) (lf 1204357) (lf 1204357)) (node (lf 1269899) (lf 918828892922937388) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 139649520484396) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 738675561106538518) (lf 6241820749) (lf 6241820749))) (node (node (lf 1188963496839159812) (lf 3424565) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15772000427) (lf 1080987063388209219) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 8855401020266358947884) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130534359494672422) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3178857) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 7084252369413516525592) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 8265060184905422045248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 1130534364192292972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309060) (lf 1080971123154092056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 9371756723147742019612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679221) (lf 8560027921910960783380) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 2483101701) (lf 2483101701)) (node (lf 10551816850382935736334) (lf 954862087988478004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499765) (lf 116560447045686) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 11812429872) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 7526983229984559317008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747289221) (lf 8265006131814288850990) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 1130537658700693552) (lf 7986815079) (lf 7986815079))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 9371720692151699734552) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510190609) (lf 8855401037858544992332) (lf 6510190609) (lf 6510190609)) (node (lf 16175194343) (lf 108860778528776) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615582834823) (lf 1008892084880957468) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 9371954881531346681884) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1130534357749841932) (lf 48934106603545) (lf 48934106603545)) (node (lf 65427854778423) (lf 7231862349700968775702) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 1080963973643788342) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 117661971955796) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 16846258284) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479093899) (lf 3375437) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 7527046280379342618640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638143175) (lf 7822284277342989189172) (lf 15638143175) (lf 15638143175)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 13087408144) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 9371810764144247308312) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 698140414741495816) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211049) (lf 129751768203276) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 1008895937332641822) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 9371729702649489375262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 1130512367651176462) (lf 14564368537) (lf 14564368537)) (node (lf 16577798329) (lf 101166881374256) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 954875282128011340) (lf 56628540203047) (lf 56628540203047)) (node (lf 9371810785588483047582) (lf 8855247897879028072492) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 1071946881670430756) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957943850287122137102) (lf 8855256889685120040976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663115) (lf 7527136373262611120182) (lf 1663115) (lf 1663115)) (node (lf 7315742763) (lf 1130534361642156102) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108525670547) (lf 702645109250031640) (lf 117108525670547) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 105563585773596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 1130533257969762312) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856689) (lf 6051207677487115059220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094462601) (lf 14228414548) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 8265060166213724373022) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 1130494775867523092) (lf 1810587) (lf 1810587)) (node (lf 1711431637323710524) (lf 135256305746036) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 10478164998020038606860) (lf 1144008871808360492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 117659421818926) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 882790749182656534) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432581) (lf 3424567) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 9372026947921477763116) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130504673351368752) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 8264852997332330070040) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097415308) (lf 8265096213702441074752) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994218402152620) (lf 1130538762373087342) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47830836387863) (lf 711654507528044572) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638441930791) (lf 8265006121918684200988) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1130504670935449612) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662549) (lf 9002839851673342902292) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 4630618117) (lf 4630618117)) (node (lf 105014031999119) (lf 1080971125033140276) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 139650191573046) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 13153894427) (lf 17114603743) (lf 17114603743))) (node (node (lf 15944059559941) (lf 3547567) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292621) (lf 95667175669776) (lf 97318390292621) (lf 97318390292621)) (node (lf 1468220762288046086) (lf 8855355985369596788782) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7449927719) (lf 891813891691561016) (lf 7449927719) (lf 7449927719))) (node (node (lf 792713258540826760) (lf 3375485) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607917) (lf 7084360455804573614104) (lf 132504104607917) (lf 132504104607917)) (node (lf 184724396539920) (lf 9371909876321398472788) (lf 184724396539920) (lf 184724396539920)) (node (lf 17114718443) (lf 134149546344456) (lf 17114718443) (lf 17114718443))) (node (node (lf 118208171532435) (lf 1144003926019784732) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 100066161770526) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549287205854937112) (lf 1130538755796418572) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17114783975) (lf 96768029491236) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 1543577607) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 954868685058244672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 123159664394326) (lf 8523341871) (lf 8523341871)) (node (lf 15101313240) (lf 16509747227) (lf 15101313240) (lf 15101313240))) (node (node (lf 112709673787525) (lf 3178833) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189349415) (lf 6641611572038928285712) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564237449) (lf 9371810779537410097204) (lf 14564237449) (lf 14564237449)) (node (lf 1621357445551800420) (lf 1071964473856475204) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 15944596496403) (lf 878297594512916496) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 8265105198911463276568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 7231862344203410636812) (lf 7584194665) (lf 7584194665))) (node (node (lf 48929945346057) (lf 1080971123556745246) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 7084369466302363254814) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777817) (lf 1130531059349127182) (lf 1777817) (lf 1777817)) (node (lf 16443449529) (lf 108864805060676) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 1080976068271767619) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 9371765739143089799212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 1130500274633703462) (lf 1990891) (lf 1990891))) (node (node (lf 9961376916589078724614) (lf 3359067) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524477583) (lf 8855301925681393827856) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241755205) (lf 8855301946572114755638) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 1130538759688732742) (lf 1941613) (lf 1941613))) (node (node (lf 117108525703317) (lf 810737553325326360) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447589) (lf 123155772080156) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 1130537656016338952) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507124957360) (lf 91269397528596) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 828746454143238280) (lf 15033172003) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 9371900839435329765406) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 882790749048438804) (lf 1826971) (lf 1826971)) (node (lf 1148555360443678942) (lf 7305703376888051138596) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 286725) (lf 1040497) (lf 8560172045895129923620) (lf 286725)) (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 9371954882630858309662) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131))) (node (node (lf 13745036271623) (lf 3408175) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1080980469741125716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 9371810775139363586092) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 1130512369261789222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 3539291) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 8855391997673941401616) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 8855401025763917086774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 1130537661385048152) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670533) (lf 954852741401444376) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460757) (lf 9371720694350722990108) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1130484879725854732) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 129752305074196) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 990878240020267148) (lf 1008901980485607470) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 112162266251316) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1098963531296833558) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3277113) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 8855121781696298680336) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 1130522265537675312) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973577) (lf 3244399) (lf 1140973577) (lf 1140973577)) (node (lf 62125695672337) (lf 116558433779736) (lf 62125695672337) (lf 62125695672337)) (node (lf 130856783528134) (lf 9371909865326282195008) (lf 130856783528134) (lf 130856783528134)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 878301993364799516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 8855355975473992138780) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 972862741059141644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 108861718052886) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459918) (lf 954863187500105782) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12684992669) (lf 131954281152576) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 16845946950) (lf 2089183) (lf 2089183))) (node (node (lf 42334217805837) (lf 3342661) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 116557896908816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630343) (lf 9371909855430677545006) (lf 1630343) (lf 1630343)) (node (lf 16577798375) (lf 1130533261190987832) (lf 16577798375) (lf 16577798375))) (node (node (lf 96766755176584) (lf 3506557) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855301943827497320592) (lf 8264961083723387158552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150867) (lf 9372026971011221946454) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 82472767504396) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 810734798842003486) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322663) (lf 139648580960286) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 747682759824424974) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 127554355527716) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 4764852231) (lf 4764852231)) (node (lf 810742502000967812) (lf 1008911876090257472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114341567) (lf 139654083887216) (lf 17114341567) (lf 17114341567)) (node (lf 843811) (lf 828752501791981604) (lf 843811) (lf 843811))) (node (node (lf 112710479093893) (lf 3391829) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049810471) (lf 9371729694952907980816) (lf 61026049810471) (lf 61026049810471)) (node (lf 127556637982856) (lf 9371900851529957670964) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145191) (lf 1130538759554515012) (lf 16175145191) (lf 16175145191))) (node (node (lf 46730922074117) (lf 1008895936393117712) (lf 46730922074117) (lf 46730922074117)) (node (lf 29140480991253) (lf 7084261378811794538524) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 882790748243132424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 925801) (lf 82472901722126) (lf 925801) (lf 925801))) (node (node (lf 48932092846089) (lf 11678277678) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 7527136360068471586846) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 1107970730014720014) (lf 680011) (lf 680011)) (node (lf 1108019664322756792) (lf 127557845188696) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 77978150488493595035746308) (lf 925793) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 17047249022) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130537656821645332) (lf 6510321741) (lf 6510321741))) (node (node (lf 1188959098322862084) (lf 3211569) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7181033515) (lf 1080981565829988419) (lf 7181033515) (lf 7181033515)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130531060959739942) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 8855446040869469945872) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 9372026953419035902006) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 1130534363923857512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957885309074) (lf 1008889885857701912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 9371729701549977747484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 16845471756) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 6125057704176870785044) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 864790095440904244) (lf 1302559) (lf 1302559)) (node (lf 532541) (lf 139650057355316) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 11141341222) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624254603) (lf 3473723) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 9371648630159615164432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15369674949) (lf 7527136368864564609070) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 1130533260654116912) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473613) (lf 3178869) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 139648178307096) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783495310) (lf 8265096220299510841420) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735787) (lf 96766150443016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87421443301511) (lf 954852741669879836) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104703966975552176150) (lf 8855401011470265925660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 1062934733606715404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65428660084791) (lf 130851950936086) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 123158993305676) (lf 4362592303) (lf 4362592303)) (node (lf 6510338137) (lf 15570526312) (lf 6510338137) (lf 6510338137))) (node (node (lf 95117487743115) (lf 3260743) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 139647641436176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564253893) (lf 7084369478396991160372) (lf 14564253893) (lf 14564253893)) (node (lf 16040911047) (lf 891820488761327684) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 7717969971) (lf 7896071238244798824472) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 96766418878476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026202252887867526) (lf 954852741804097566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 7084333437505344225310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 882790748645785614) (lf 14564384921) (lf 14564384921)) (node (lf 16577896665) (lf 135250937036836) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 1080971125838446656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 972867689868099620) (lf 1925349) (lf 1925349))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91276186993368266130636814) (lf 9371756716550672252944) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 8855446060660679245876) (lf 15772262603) (lf 15772262603)) (node (lf 1974505) (lf 1130531063107223622) (lf 1974505) (lf 1974505))) (node (node (lf 99516071190675) (lf 1080971122617221136) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 95667980976156) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 972862740790706184) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 118756785979406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84122774184073) (lf 13690830883) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 8855301933377975222302) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 16845537300) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 134156257230956) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 1286173) (lf 918841537910636588) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 100067235512366) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 747682760361295894) (lf 761941) (lf 761941))) (node (node (lf 84122371432583) (lf 3522869) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 1080987068958376032) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1098969578946330662) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 3211625) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062962225558880396) (lf 8855355995265201438784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 1130537662727225452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 1144003925751349272) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 792718755963994124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 8707601874500905631764) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 963877534721294388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 117659958689846) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 16845766704) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 8264852992934283558928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670172895966150788) (lf 8855301942174068244526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 1130538758212337712) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316511015053) (lf 3449251) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607919) (lf 7084333434206809341976) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583932433) (lf 8855446073854818779212) (lf 7583932433) (lf 7583932433)) (node (lf 17114734831) (lf 127552476479496) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879239) (lf 1008913529384468508) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 9372026939125384740892) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1098963530625744908) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783987) (lf 8707836062781040951318) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 1144014369366499382) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 123159530176596) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 15973179502) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552835723) (lf 3440973) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 8264916043329066860560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564253833) (lf 7896071253637961613364) (lf 14564253833) (lf 14564253833)) (node (lf 15503777959) (lf 1130531062973005892) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 774708755769425936) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 8265060162915189489688) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 10402988040) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913457) (lf 134149814779916) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 1008893184392585246) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 7084360459103108497438) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 972862741193359374) (lf 14564368537) (lf 14564368537)) (node (lf 16577667257) (lf 118759067680816) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 10134610055) (lf 10134610055)) (node (lf 10846928735012479320070) (lf 954875276826345539) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581121) (lf 9371756731943835041836) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1098968479434702884) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582788) (lf 3539287) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524510375) (lf 9371765723749927010320) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1098987171132375110) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 711652308504789016) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 112160655638556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 1071941932593037320) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 6124994653782087483412) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 8855355976573503766558) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 1130500273425743892) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 6789149506826970382372) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 810743601377476654) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 123156980039726) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 891797948437413910) (lf 761885) (lf 761885))) (node (node (lf 9731907717) (lf 3506487) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 1144046257687216240) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 882802294390292528) (lf 15906709733) (lf 15906709733))) (node (node (lf 9346855575561) (lf 3342697) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446959) (lf 8855148807692109463576) (lf 62126769446959) (lf 62126769446959)) (node (lf 13624729743) (lf 8855392024062220468288) (lf 13624729743) (lf 13624729743)) (node (lf 8855504637150434525356) (lf 1130538762775740532) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238247673863) (lf 10940022812) (lf 30238247673863) (lf 30238247673863)) (node (lf 31339772698647) (lf 8855301932278463594524) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 882790748511567884) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 90170020102166) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 2483200005) (lf 2483200005)) (node (lf 122606218043535) (lf 1144013272338382900) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559213) (lf 112163071557696) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 13154607172) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740152582149) (lf 3178821) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577771) (lf 98965710602256) (lf 130304007577771) (lf 130304007577771)) (node (lf 1468229558381068294) (lf 8855392014166615818286) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 79724123619464) (lf 3391869) (lf 79724123619464) (lf 79724123619464)) (node (lf 132503030833297) (lf 8264952076524132401176) (lf 132503030833297) (lf 132503030833297)) (node (lf 184725470281744) (lf 8855446078252865290324) (lf 184725470281744) (lf 184725470281744)) (node (lf 140203773485231) (lf 135249057988616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145171) (lf 1144000075715338268) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 105563719991326) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346977304) (lf 698140415144149006) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17114783959) (lf 101166076067876) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 954868679756505152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341855) (lf 131955757547606) (lf 8523341855) (lf 8523341855)) (node (lf 15101296856) (lf 16510050422) (lf 15101296856) (lf 15101296856))) (node (node (lf 95118293082253) (lf 3211601) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189316623) (lf 7084333429808762830864) (lf 26941189316623) (lf 26941189316623)) (node (lf 15637979273) (lf 7896125296833490157620) (lf 15637979273) (lf 15637979273)) (node (lf 197919140266084) (lf 1130534361507938372) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 29139004465171) (lf 864780748316999696) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 8855446045267516456984) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 1130494775062216712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 7969732107153134878732) (lf 7584194665) (lf 7584194665))) (node (node (lf 48932092846103) (lf 1144001175226966046) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 7527091324072197799966) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 1130533258372415502) (lf 778333) (lf 778333)) (node (lf 15638143161) (lf 118760409858116) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 13355901063) (lf 13355901063)) (node (lf 819750800901554310) (lf 1080976073842098252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115691389105) (lf 7822284272944942678060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 1130504672680280102) (lf 1925315) (lf 1925315))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 9371810759746200797200) (lf 131403519221927) (lf 131403519221927)) (node (lf 7315497029) (lf 7896125297933001785398) (lf 7315497029) (lf 7315497029)) (node (lf 7584194667) (lf 1130531064315183192) (lf 7584194667) (lf 7584194667))) (node (node (lf 99516071190661) (lf 819744752580083736) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 131951865233436) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1107970729612066824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506990739632) (lf 96766955749396) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 972861642219094152) (lf 15033720928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 891797948303196180) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678910) (lf 7231952429390097743908) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p30186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2342284c50d0a1218222d1c5a30c11459e35d84be878f1edc34343c187820f1c21251658cc24302487c93b121e19aa8b1c2530509458646590daa29f453c04650e1804603d204ac6c121c1024e049800101290eee1dd8284a2bf123c01b84a6a0f307c483c515d8d8643028adc85110b9456614c8424a197432c46051578442064a8aac0370b5d454e12686c304f5420e3659082a1ab09340ed839f21aa024a8a8c2df04f1453e41b914d9166234c86d46bf89221afc2c584c0a2970bfc83f514988e6192c1225147923a1b7a890c6b9073e4484861913e85930b2415e8424a28b41544655143921221e289dc8d122761b6a8a0c2cb0a1e03c289fc68b0dbd44f689c86dea277242448e5139a16a245289bc2c90442441289ac2e104f116be24786990aae129a2d6c5ad0bee16ba899c5c50a8e16aa898c559094d164635f8591098144be8858061123a20d604883d3921220d21e8c3d108220f4a896c045026a43ca855c24b215544861269120a25709341d0827b21861b82894c935107d449e00a80110391449600881caa247093413c90d30121448635c806904f50e563df87c103990e461ca84090721447e32084c30b4d414e0409052a23b05f4314857ea23718ec32d51198c8e1cdc3fe505b88e2416a88bc42f087231c288ac813101631920e8c045014a006c07841cd83a200740e645758f8215d2793cf271e7a0dcc795511384a2013c133511189da14a2887c14f03151c962ec865c8e43008c06a90288cdf1c943378720a21b2514440c92d1101442e35b86dea2130a2c17951078ade1822882c0ab01d9440e089802c850f11ac2378286a20311a41e550ff829e072a87ec5fb0a51247e459891ea1f71a9c82150f9829e064287bc0ab023543d63208608a1e702ac07841578422055c30450f184a61b5414350ef8bda17c4293465f892e188431184b68cbb197c2f6865c929b0eb44a6889d926e2272876c4970d5612dc31485792025091e23782468457083c11550eb815603ba874c215041e03ba873c5490f1d43964658931927624c2871c255052600b2860c061218143861d0827aa1bf118c2414819905a206446484bea1bb007c34350db8d8612fe24884be9267124403684c090db21b44948932a1b30d4c21250d784a61b4434350d584f6434e810882ca1a318ec29450cf8da201cc1414f23825e04c479150cd811e21a643490cb927620ba864c919112324d444850c78dba431613c90c3a0422452471c90911c5223649c888ca183124425f90bf811e42f64648939105942ee0378528a173250c474c93711d11e2e34387ef0f161822252c48f094912ee24884baa16f219c85ac939119142ce2fa86070a290976125825ca16301bc03a85288f0f1fbc3c350af891e1a3c252486b907621aa856c63b0cad1e1e3c38608a1570db4348803f04bd42a634786de91470f8443989391145429e0a7818c81ef192c239880281e703cc00980f6a04711ac81150a58c4e12a428a50a38fda190c3e48800a143082c22b819b046d427e377877ea13b119c84dc7ed0f6e2002122c211048942663f684671005425e2cb9095904e217a849cc07100e30120cac1951a56201c69441959022202c6a4418f831e00540ca400d801a001428080c8891b094402486ad070209b2245c48d080e122a40ec82f1037003c40e881aa1231fb43db88010bee1e3a847c32f207d213649b884ca11b11c4402508b8eae1acc37050898d220972843c2530505420e1299082a10b094c36b8282a1070ee4142508187de1fa22bac46d0ffd15b62b685750c1141fe12986cb050541f63138518a0f71e943f348a5a0e6229247dc9391229207e40f88fb0b7941e60a781ce900b1fb440248a79252229a13fc25304fd41de24b825100ae00b283ac6270c11378e83a86de924b24e44924de19bc637843045075a0e6245a462c909118941ce49d8868a0e30544212487180a60e240c84825904a21c205ac21501690bee17d82f7084941be49488faa0db13b428a506b8daa0a12834c253050d419e0a781c8a0cb04641885063888e08a2830c18702ea00b282fc171030200b2114c62904514176313857c848f19241088119048d413e107904ea0b71fb432387491005416612986d7050d415e2208488a09b10fc243483b926a20ea491c20f2099225e49a8922905720ac44b505592762302829c6d7050941464918935118523be4a588ee90ff250443f48f5921623d2413c82711e5413e315904d888208aa825c8c5121221ba47cc8c1127623e280ac62b2029412644a893710a51ffe3f687fea08f1b7c822c8c11276245a821c6f70e394106148830c928f20a44a3503f887e120a81ec0e7045540ee12a8257084940962269024a07322dc428c94110a1055e0ab8244a06f126c24e8608a06b15142cb50338e0e0ad2818c353205f0a442218424a05b082430f821aa05711140bd9012a05308ac11384450321409e1798403075940961a683aca04708440d88244a04324e44394f6b81f63daa45dc82b1175243640c890d0cd522264968888910b252c442501f829e00b280ec211048d406e2a3857e927f250449f5019916a216e4a5885a929f253c431c90b10c5405e21e8482a02b083c0758447045520a64148856908b21444a088448453083c0be8228a027083c114501189de144a807c4f30a4d) (ReplayFast.packedGroup 6 0x3e463b386e09f1f245441dd0b5211d057635b84bf0d1e44f2007d0030d724002006c00d1f1e3fdc80191c51f2100362478ffb1f263d7c804824d00ca00e409180a922e622fc461800f107605740064f8f83ca3e3c7a28f951ff31ae48234f5d8d1e09ea07ed0071ff23d7403286b9234e048c05480fca3f71d9c471c6530a82238c37051f99ef63efc8fbc1e51f8905de0bb8158a3eb1a3436f5173807a45ca8f9c76b0dc147c634c84a6a3df191c8f6c7c123d711b440051e9a08a12828f3c46b049147960948fbca3c717e432d51e18882404a8efc46504814776467906f0b7d40067ff8f91200646bc80051db8c56089a8ecc57d23af17fc28a50cf85fe433a8eac8e11185474e43285ea8dc72454370c6e30cc21b828e8cfc31f8a16347cf51cf8d4e46ca8e6c6530b81472e32582489cdb39ac7368608a393192412151c78a0212928c0d181094946fe7b481231e9546e68229178a357430c8bc40fd81fa21da8cdd1790d1e010448b9055094d463e032919aa2fb1ae413c48e391c624728bcc68f0db9402e3b5875b201514362869118a2e714048574387870e15ea8b8c0390ab21404251512380ce448a439c873211d40a60a79028a2a317dc2ff8528a26f0334016512b8c7e4072823c501007a1a3c82390aea247423c36182df10e7234c4398278a18f14ac844c2ff207b1b4484350338c9211cc80e50298396073c812c46b12a3192480e48fba15a18ec47d494b83b245c24a0c6b9225524ee02f91229273083c81449378d72431a49ac68b231d025635c8094925b08448d548a380be228a494c06d22f1244e21c9032922301148df490b80de46e2484c05b2335241e02f9150920704dc89b43a780da0e9a480c06d22f9092e12590888437082410d4235841608d211cc20b0471236e315903c84bf092c12f421d8412087210fc209043d086610482188943123c25044a3891e128a45ec3d9204908ee105823a846f082c11b4277849a09da260c491098109e61268278914322f44504865917a219242cc8bd10b10536485814c9167242c46d48239166208a41bc8b3106d2086484882091a3242446848419212210246cc92d11b1211e4968846912b24dc44a48ab928222aa40bc941102d22b64a588ac9133252c44c48ff92522542470c93511c120e649d883886a324e41a8400f9272003a335c9130cd523f6488866a8bd7241c2f548b1920217aa457c9030bd522b647e85ea915723fc2f5440591621012449c8ad080921264578404902f22ac202435191260d420a6c8490299003e40b800e9043208400748239046003a8b3c20f22e5454e0339166a23301b48a9428784a60a1a867c253219d439e3f790e6a1b71fb488c508f80da436a401c463211d056610981588f1f1fbc3c7429b84aa0a6a3fec7ed0ff920063f688008df71fb4401428184a60a02112c20f0449089e1078226845b083c116426f84a209ba136c25104d909a6128826884d7094413544b7892e12da2a8c7f10df50d7612b835c893b12742a8426784a2099a121c21104850926108824884830844120506b80fa41aa3a4c6470e91420e03e90828b2301e42c850a388da428a07bc7ed01ed41660409058a38b1ae48d751c38832104c1e651c1835200b28dfc13b01490b66080802c84f71ae412691ad04f50b4e169840b05b146f62f8852ca37716bc47c85c0a37304e405251b58e9e1b6a482c5eb080a46d44825131808244c28dbc18b004603b247dc5f10a5120fe35b883f11f6442a818c4692061215e42b8405236b242c45848c986be064243dc073077521ce459887a907f09342488873119209ec26083970b0e073a1dac3b5084903f649a883f01f94316126908b05c243128d9c4ed0a31431e12682e10eae431a8d8d0c30db94236321908ca35f010485490452261025604a91ada1861b7a835c253079241aa8d5c253050e09028d4c6410b550a1627685268507094c1428283076a0bea390c62b0e410eee12983ba91cf25044735131891e1a3c898519f80be1b7c8c891a0a07340e423e51078922467a2bbc577220d129e24784a6a34f093413d516f849a1ae48b748198d6e20628d2c11f011d468e35b84bea0a7094c82951a18066078c048519f8b1a130289ac24d226946762c988f38bd623cc49b8900a0a70ee4829519b8d7245428ccc0af0c11465e34786b30eae1b721ddc6d507754656822910aa3271bdc38d491f906e247c36e5191923e20da3a4c7492119463e3b086dca31b432c04845a5a1a6022a2d1c5a50b45148e2918608924324ec490452f89da1822295c52b0bf214ba451c3a11146025241ec9391079249e49a8926911b2234195518b814e03fa454c94b115210128c4c467091145461269150a30f45d48b35185a2fe02328bcc58d22f1460e34f86f70ede1c7a8c0c661097d45fe41b88b311a612f624884bca2f31244361917922fb0e7c8a9514d80da45348a9458584a6414a1e8c7c707a116062c085ef0b0945ee3dd8686a2db01b48b6514da29a21ea8bcc50d098145de25f917581fe44a446651738c52089a8b0c5ff0bf2169a460c8c1127601b48b0488d911a21ca8b8c0410ab2052c25381a7117e212e49c884aa2df0e7c13d516d8d7e143404a516b89da14b204ac24d012945a6379870aa2870e0c0c7459185fa41fa1d3c491074e16448a9850da286)) (q (ReplayFast.packedGroup 6 0x20b290fc6bd00be049c176837d811e434c13c42fb80fa4742141c2c3050619b4136826b06f20aec17d8425076e09fa161c2c306fa099a90ec2bb0849486e02d9153217a023290cc76b0db9485e470853ea28b13dc25f91450949485680184a4a42700ec152825ca4230104907c36d04bd483647488b0a41745bc48b50c9865643243705209835a0562903c04900e64742902c6a304d521ee839887aa407247437050f58a8e43d28d4c5472351480631391b2a3ff010c34e91fd06da231c412825ea3fb156425351fb80e202928fcc83b10cd47967c786dca3bb07bc05251d58d3a097482584a6a3a31b2c3519031a2c6421c136903104d54716357826ca37f104c16a51b98d5e09aa8d5c2c504d5207e7e0858d103e233a8cac07103ea02928c0c04904cd45ee85586911bc545c603980a4a2df41cc12f51078c920912863c06f0149430e0bd9047888a18ac809502980861a4436e891720aa41cc252825d09ee0a74896500d8d221b7a804c8d1123a401e35c90a89193010c253825f0aa623227cac6b91f29401644d83ac8a3b017c8d045178a2e17c428e4fff8d8601b417088729e9301047a44ffd8dae043c8434ff78d1e46548b94fcb86121b4483442d9829e0b6487f4fc9861240f27e3d1b922e53f0e23583ce9f8301ac8834f6987d6120a006c00d1ed13efe27b871a9eeb118424248dd807a140446e4f619102212246ec53f11be237482a90b523012646033915305c645d24b5c3530715244614c868691f717dc2ff852c91c74114370487b922e1b6a17bc5fd0c0e14a2006c00d05ee019c7e284e109ba3f1c0ae8fc08b7b177405245bb80e6431a1e0c579096d003617b8067097200342d883c1093e138c47185bd10f6420c7e791d10d7e194c467906f0b76155c7fb48e385ee12e40068073218e47922dec00d05ee12e403985b10782127c27186cb22c6421c03382531f7e194c47d8fcf20d6238c7cf80a303be16f247dcfbf0b623dd40ea81df23f240a47cf45bd8a5623ec3a089910b79238e29588fb0e8225ac2dec6ed22f50f061e08fc109be3f1a1e0c5b105ee019c25c800d00e61b6435b84e3097e012c46688cf216a23848378915227e238c43d83c1023a46fc0528fc91f9e143c0ea81f70b163d842de43c192220034039876b078212e429548e38d6e019c25f90b5122a44fc467906f009616c403988e3023a47948df80a51f92143c16580f303aa1a9c25b817d0aa608042de906b0b163f3a471c0670d6e12fc85a891523e61adc03384bf119a238447187551223194c2a048e380e63f2c1e0d0891f790bde17b83c11f8514ee37c80ad05350bde80282f70ed604a447142f785ee003403983c1218e3ff21e0c4d71f890bde00680731ffe04748f291bf1c5638b47e190891222136426986d70b0a3f2c0ea8fc71f82421c1cb86b30eaa1a3c16d82f70db6245c48a89191236415449288e120de44c43968f7b0de607bc7e48f9f0596018c803853b0b7e13dc2c780f31f9e08841e050078a6a1a3c48b891520aa212c85784a1000a16cc0d34fff9f7a3ffc802800d00e62444006807321123f0c2698fcb1f823d2c3aa9001a2e614042e04fff801a01cc8448fff200214aa802cfc3200313647e34fff801a01cc8448fff2002018c7e184d31f963f047cf86b30d1e07bc7bd91312007411436d5001801a01cc8448fff0142028c03982531f86126426986d71f963f0484386b30d1e0b6c36d8917122a246482a883d11c245cc89880ff0a7e3d2c7bd80a709ee00b40b680ee9fff1d547e54ff988ca1222006c00d1ed13eee3d2857a801b00347dd4ff78fb63f32006cff7224600347de4ff79f763fdc0068fbd0dc63f1a7cdc4ff215d23e685785c1a3aa14fa006c00d1ed114f62e088f9094500367dd800d0a7a3fe27a4c559094514f62708fc5049a019484788cf20de3ffc7a488cb1072415424884d909c23e6c29e809f02763d2c80080a9007a1404064881b0946085c0a4855303193e6e8df8045122200740388f9f23a2194c2df85bb03be07642a985571f7e3dec0c883831f9914f684788cd11c23ffc7a486530a7a13dc28084ff1e963f247ccc2cb03a13d262708fc5211e233c83781d51f3207bc7cf858d1e913e6632985c10b7e155c2ac858b1f321f347cd50019ef645c47a54fff89be3f027fdc6230ca93fe60068ff789b23f0a7dac46d08493e5e165877106893dd635f858b23b900360068fba9ec3154c25b86a70d563e5c2ad900c9ebf102c1154f5d8d1a1b6a7add06f1e93194c2df400d801a3f1a7a2c6a7096d00360068fc3211e42d448a8f90801b3eec0068f6881fb01a48b7400f88c6121a006c4d300ea135c006800f122203f480490051ff23d7a07ec07512223f1c8df91fa801f134c26b81f71fee3f12006c4d71f8a134c03284d71eea0034007813b1f8e1ae47c88917122a415481091a701fa45cc7a4839f1eb503f67da839f1ffd003e006807500ca02940238fc7001e430c7c8400d80ea003409d90291f8e1ae47c8891720aa3f048d791731e8900360328075014a005402280470396073c117839701fa3d740068f6102462a927bac06509a63fec7e38f91122a40847df916f1f3d003e35c800f22de3ed48d78f749ff707bc7fbcfc70d723f048d78f7a9f2b463c3b591aa8dc7463c3b590210dc53e4e25f87552275) (ReplayFast.packedGroup 6 0x4bc2808ad48a37146c729408b80ba075c045451b881a107c16a8a1726c6355c639804b1c7e17d4303804b0a3639ca639c02f0c0e17d46a5804b0092011c28d8d9f1b5e36449b28dab18e64d443ec8d851b3e17d43018da70afa15646444c739b0a36446cf840d0bea106c3018db70726160c6395365849621bc4628f9aa6c7363430385f50a3204ac1548085081a107c16a8503028e2b529b0d0cb011d4d7e3cf838e98e715741b98c72a6bb04bc6a5488fa0e6223a9adc3b9224d39ce1548e72a6b3084c10881d503c2075c7338e1526af0ee40e4534fa322023a76cc2e302420caa739c505181d36be739934f1b5d39ce15282a91ce53ab675682e305be3a4a756c6070bfa17d43018dc705c2378250bc40d083e0b5430382130bea085476c8ead1b2e4d6473282ad142e4d5c28d4a179cca0ab41098215142e14149ab8e9ea6b3103420f82d526994d5674082df1b9d4d36109821526993b6676c840d083e0b5430385f50a324d541548503142d4d56109821526aa36441538a1726a24d5e24b89e300594d56109821504a241dc016935113e54d3613582510ce200b250bc213042a285450b802c9db3103420f82d5042608546d78ed9005a094473982a513c53b66206841f05aa36bc30385f5092e146c76c934d1ce60a942808a16a6a71adc86053518a0613fc6cf534f854e36429a6c67104d5499636b808124c94d2e063821ca6931c343898686a68f1a9c352857aa68b19143e381c50b5522e644e88b8a6870954129830aa68318a405980ab0c12103c11541c38c264ac20dec1bd038600b2996c38926594cfe14b8310a67b11ac32281c504894cee23581b1048106ce32281b304854ce632281b304894cde23581c104810ff630993348573039c11642b385720ff41595335886e030410e53338c5e18c45f853318c2e1e643fa90b9265f15142da8562a64710ac18b9322a65b1ab413745e78bce13e42b043138f7e190c400430f8626104c187532b82fa459a983c445260d4ca6087873b06720c42993c7bf21b54c963df8748a6470a2c15a532182fa15f298fc1b704054c76312902aa6370384113531987161e8c93853178f320dda98ac46326270fdc97a5311862a18e211dc63708be1ecc11d530f887a0fc4243530d80f209fa985c5850a554c2605b82aea60f05ec11253058d5209aa952c437254a1e6442c894925d949d61459274a6070ee403e9066a6031e34942494f887a121a11dc1a50ff6253c11d52ff915221f415852fd88c64bee1f984869117218c44552f988824aca97bc3410915251e9768947043d4bd62208486a5e7220c414821ea5e3038482752ef88c60cdc24452ed8e12186c3fa52eb89da144a974c7390ae94b9e1ff8376a5b713d496d4821904223f2972c7150e1e1a1a971c5db0cb93da62308f68a5c318842e890aca593111c06f822502da05e494f85f1012e00b487192c9027202d296fc7370ef54b7606d80cf00594b6e08280b4a5b30d4c1c752d7913a217a96ac6d105014b4e39c8471061a01e418852cd888e4b3232bc63d0cad4b462a58158a59f216447652cd8c4a4a7a965c3f709054b2606f822505aa0b3c0bc92c78d5209b2962c17b071d4aa621f832f25514b0e2a385a8a583132c34352bf867a18e61fb848a8b9318e42e48658a57b060c1c752bb80f200b295cc6250bb642b295bc62522354ad61f9848aa56711841f68486a563058c10d52af8312404a956c8e90abd4aae19a92a988c61222953c34d11510da61b482b6a54b10c430a80c7254705ac10f52a18ba2188432c529f81be08aa80bc46107ca405a94ec05304cd09a63518268a537189411543eb88c20fac243529980be1b0c04890bd0981484e34e9212a52f07bc87f52958d4601241355293a4520dbc452529180b60494045486983c24844434809290930e74424501f80ee407a947c13101254a363618278a517484c09590cca513198413c528787a6024a942c15106b93f2e03c8fcaa5071a4401a882f105a41cc810824b04be45f4218828b24f94a0601a812b219a497a93fc12d012549f635c805f22fa469c1a6845510930bcc4448848a4f71ae43489218a31b46342d75279828e2b128f8c55d23e13f2603c8fc8a4ef1ae436f41a38346206a174c691006a1ae402d882f105a41cc810824b04be24248be91a7069a10c417282e924eb22a443e82b4a4e700cc8fe5271809e09aa2a1c6530a8549be34d8373011649b6434825ea467014c91948c98d3a2322935c645203949a60278140a4cf11ec1f15157809a455a932c6af00ae40c2931c053070a099c223910ea4c3014c356838904d9467631685452339497e3489212a4bb1abc02b84b6a4b7023c92cc3d32405495e35b803524ab1a4448f525380624302928c29b0849493e37c829aa49b00dc048524b8d221acc3ab887b24254696018805b234949261c0826ca48f00c4359812d248b1d5448fc91f011d451e1e99146a487079c0494f938d663e4a920c69d23f948fe34e84a504ba13dc14e90f2a47b015c8e8523b854a0caa291c51f0a4544d635e9134a47314fc91bc8e1106148d615280caa4671a8c918c37f04d948a61b79228a45f13dc916c69d094948ae4a487f4a4531a6c12f51c78d3a471a913c6bb006204b486044ef89de1542912c353079d229645283e0a4471af413c52219076))) (q (q (ReplayFast.packedGroup 6 0x1dbc30385f509a2145438d4ae584a6375a2d5c215042612645728253005a00bc71a8607083e10542fa84d10a2a354482990850fbe0eec1888ffd1aaa04c42fe86030b5610544028b011dba3b4c7728b0d1c392c062fe86030b562c046d38f030a0235aa580c4150bfa20145808dbb1e3638a4280875b00ba077429f923701192c0658085011b663624586c58f0ff22c32580cb010b1e38946b5c75b0dde2c0a6aac5fd0c0616ac30385f50a2a352c6b38d5526ba35bc6bf85010b1e2c026a8c6ef1aa1357623d86531889354671a8d510262135430385f509a2145420685fd082a121432a8d5d1ad63b2475c8ec10a021d6c3298d369ad735ac04981e71c9535ae3b688311122083c23d8b9f1a2e031c1964d5d8bea17f432a8db31b36369c3ad847b0ca634a26a8c6070bea134428a8ae51c6a352c6bb8d67025e1d6c28086ef16063ff40a04c739c06079c6fc4ae59ad6352c57284990c0e084c2fa8603042a35741289077005a14546b380530a02354426a8c731add357628d8ae51aba1dbc37b869f0c0e107c20685f5059e134428a871e9abb35ac6ae8ae51c6a107c20a830d1aee0b842688d4b0c0e17d428a8d670a02306a6ebc69f0836180c37b86870fb61f543c74d6b9c6a04c4572851b0d3e181c2fa8dd71b26017c6b5851515a2023c4169021226a32246d94f199cd21d6c91d45a580be169489a4dd79c6a04c4572851b0d3e181c2fa8d6b0a2a32240188499042608546eb8251005a014c8bb805f011e20bc4169055204244d476e8e0b0a0247c47a48f190fb23c0a8bbcdd7042a084c24c8251005a014c7498e811be61d6c28092390126078c26a8e889baf00c46eb8e811cc6450e909904b238d375e018805f011e20bc4169073204244d473a92131db935ae2688ae5870638d420f8213081a08546d58d711d1a04ac5728f0d1bae3b5483b82cf1ce20a946b58aba9baf2b94786805f025600c4280808f105e20b482a9021094a19844838dd695cb017c0958adf806244d443c83d3011d2b4e6c98e931d0a26446e34ad1806200dc6cf4325864a0c7c569831b15f90c7e18b831f15b10c965688ae5064a2b7a85fc6bb218121ae43580caa0030fa41c74e15806a00c46c84dd78a4a376a6b1c05326592c2e0549176898342fc2604383a00238d46ab83830a36081c0988dd71b4e1dac8a1934f09723644348803526ae20bc41883d320aa238448e86dd0d661ad46d98d630b3a133c2928d9f0a8214fc0a084a70c1a13e48ce8b0a9baf375c9b986070bea08541098dd720ee145428d86a92002464c10a82131bae41dc36c84eb1c6a355c0988dd70ed6385292bd3691c39375e71a8d5702620e0c92b93771c564dc46eb50019c6a355c1c1851b02624dac018900126e64d4c9bb53798612398a9bbc6070bfa17d43018e6d2502492c02f805b1de63a147e48dd2a6eb3b3c77d8e68a6e71b64109821526df41dc27350019aae146c71a838326d61b6410982152002375c737907709d5375e940924b00b63c0c2928dd6a003146c71a83831aae4dac9b88e2b0a3638d46ab838326d64dbc3a681311c2b4dc424c8213042a094483b802d00a6400476e8dfd211600c448b891d20aa0f4c93f808b03aa4da470a536f8e9a04c492c936e9c2b084c10a8e1520ee45cc70e536f806249fc8d2808f03aa01749b4936ea6e3497c940924b10de016c02e83d324fe07549b48e2526df14946df536b82621d346d39143269e364401a935707a624743a686e0a6af4a3c04781d500ba4d5a9a7d1430932084c10a82510d5241dc0168d9f005e014c6c2934f251e022c0ea9357a6d236229a7c82f07a6415448e91f1232e45e46db8db30d6a1ae437b8dbb1b261e1486b5143842608546d191430d6e018483b8d9f006e4d3c8bc525780624d4a8a1cd911b463bee03092569c73023c0308e449c4f181c2fe85269af701b449b4991815204844c84d6b8a4a05023b4c06722ed0e0e71a8213042a0e0c3b48d4b1ace41dc6b58d5a8ed338fc71a8213041e085483b87691b221a4401a91f3122e247483983d304be4a3c1af81d503ba078c6c48d8500aa443a3b4cd6b0256085410990770ed200c4109821124fe023c0ea81e703ba017c7338e1526ae398a6b5d25f20e635aa6b1cdbb1cf24a04925806100b63c6c77d85251bcd0e0e1c18e3489830184260438387061da61e9891d23e50e0e6b18769070641546b54383806e1a3c89884a70b5e154c71c8383025649fc04781d51af6017c1078e97228637ca6bdcd7b0707083c6c28db70706063c0ea81f1012201746c44d7b841e0844095927f011e07540ee80611af64c0c0c783831c4d35ee6ff90531bd1358e3b48d4b1ac635ec35a86b91afe0eec6ae4d7b807a1a3c109820f0dbe46bc48b8d5120aa41cc25385af2426154c6bd8d5b0706014c0c947698d1e084c10787690dbe46bc48b891d20aa41cc1e9936b1a96354401e9213094e16bc6ad85531af6014c9b6c38903251da63b48d6b922e47ca3b4c6b90d6e084c10a905520e644c43b486e1123a0f4c9b58d4b1ad635746a8921304a6356c029849900594dae0f3928ea6d3084c108859f03954d9e34786911d3e015c73253658d6a1b7a9b1c261059d4d4604783d3123a47d2739c0611b5f079c0484c898ede464a33ac6750e4531ce2be85591895146e28d8e34942f) (ReplayFast.packedGroup 6 0x16ae0ee858d2531048604f8e351b1a04840958dc100de355a130c0430d3a0984909451b85be279a130d04b094902ee92f869110f5027e4ab851b017616ac368908705b638d404f812f0e4e09841298e0304e2223c7678d710d6e019c585488f842a084c05d8253111e00b471a85ab1f92027c09786070bea098470185150a02050c4b2488f9c6a02ec30385f504c2094c7018515013e04bc20f840d111d255e71a80bb0c0e17d413082531c06145404f812f083e084c2068215093200b4447c049059e083c562451b8a3602ec30385f504c2094c70185150b56223c7e48e35013e107c109840d042a3b5428082f7093200b402482cf1ce20a94607488f9f92181c2fe888e813f02ec2d5851b0c0e17f47e4809f1b56223e5808528813f38d405d85ab1f9209841298607042617f410a809f00920eea04fc2530ed6360c0948607042617f410a809f077700b424c8528813f094c7018d9f008e361404f83bb1b761ad48cd855d0ab236dc3ee8da6813f011c6c28d91081a106c6cd838b06da027c55f45ab84c202ec1298607042617f410a85ab0092255a2d5ce3504c202ec4f285ab0c0e17d41298e030a2a107c2068415059e26840238e27210a0b6c1888a11025e223c0878a16911f3b547348edd1e32223c92f4a119422367a4d0c607042617f410a8957805a23e624c85268b570a742d582531c06255c10982150706268424c802d005e011c508812f054a1404738900b11f128466d58db31b0a1dac359919b0ab2135c6d349e58c0e09842fe84d90a4d255e6a58d9e8013140400448dd82d24cc205dc261083e103420a8b0d059e237405d830d1c4e126410982151816255c4f3802c92af181c10785f5009614545b78c1b018e363205dc0bb1ade255a4d0c6070bfa17d43018da3054a39b246ec0bb1ade103420f8b0d059e098471a88dd1aee268471a48dd92ae279446e8e6305c239d246ec2a511ba2844746924b1d2528461708edd1e1a1dac35c8fc693cb364c1708db2934338bc1708e5692af149472240bb881a107c58682cf04c238d428d8d7f01763ab44ab8841054a268492f886f118a23748b9935491bb012c46e49a19bb60b7c74648419cc60b7c6e240bb9c6a35fc0978415083e0c2c2068b0d059e146c303820f0bfa279433986811422268415280bb1cc63714032852d01fe210443c8df91cc6463c73849e584c22794701c213042a125c025802c93cb38d46bf812f083e35bc2068b0d059e09843038213041e17d410a851513ca2b140164d7f883e35bc2068b0d059e098471a851b0c0e084c2fe85f5042a368c6c98d83093214b46bf802d009614546cf91831f2a36aa6bfc415083e0c2c71a8d931b0604a416f814312b535be206841f161a0b3c1308e350a36181c2fa8d6f1c061454097820f1afe2b1604f8aab158a031c55d4e03809635fe71582a511b935de28d86f7081a107c58682cf0d3e37e26b7c4b90c0e17f46c98d911ace36ac4ab85269acf3e3c93d4d4b854a39a2586c215042641dc30385f50a2a09846c6821504260944024802d20ee38fc28089f293cb126472248df883e105410a82110236149418648dd842608544f189e5005916ae024934c870712e471342618a3638d41c185ab161a181c20f8213081a17f410a826109ee237409888df0a4e14a48c182cf20ee3f246a585011d9e356e8ae8e809a97368c8ae8d9291bf084c10a8e1520ee2b4246ec26109ee38d41c185ab161a146c303841f042610342fe82151a9614046b39077059e35da130c51b1c6a0e0c2d58b0d0d3e181c10985f5042a09846b78d5b20ee14546448e26801300f429f88dd11be002441c80ca9adf16ac30385fd0a4e103420f8259059e38d428d83830b562c344abc69f1c05098671a8131070616ac58682611b460184109821512ae364483b8ad11b3e35ae047882f20aa4594252495780c2146c34f8e35083e103412c8035059e023c41888e11ade380c6d942619c6a0e0c2d58b0d0a36181c20f840d0bea00c4130825922860b3c4ab85151d9e460c9138edc92af35ac130840d083e09641678c0f092e103420f8259059e38d40988213042a12b4016814712ad098671a83830b562c3428d8607083e10342fe85f50c0609841678e6d0d3e489c71442619ad616ac30382130bea085483b85151afe0854109907704a2083c6078b7713e61394016805304c237fc613816302d62c942ea8c4a9aff38d40988d7f119a23847254d719dba35c46e74e4b8eda14fa6bfc061042a084c83b80311c6a04c4047882f20aa181c2fa85150b562b140a086070bfa423c25f86610a4e12946b8cfc91d0135be3ad853e9ad735ac4178e35054a0a74018851b070616ac586869f1ade35c49138d7f1c5339d4701c6f71bf31dbc38e4d7f853a181c10985fd0bea085483b85151aef460c2934d71a0aa0a9414e86070426083c2fa82151cd641dc28a8ecf091e129433186991dee358c6ff8b77017605826b7ce35026216ac30382130bea08540308e6b20ee145493c4d6b9c6a0a9414e8131070616ac5868d6b00c2017c02e8e851cd6387c9a6908300a63af46ff81e1012535ae71a8d5580623546098808e894739d476492331c15058682a881b02c2128a586cdab1ae23bb40988213042a2c349b78e70961b01840189165251516ae1c18e4f0a3616ac580c69f0dee)) (q (ReplayFast.packedGroup 6 0x23a174c05f126d081e2b883a70dc61c7c028804d009e081c1748e350ed624242928b0d0d1e1b840088211122e247482a907307a6129c047809300ba07546bd8de926b64da46394d7b9af64d62586c2111cd237f43488edd0d661b7448b891d20e60f4c855809301163ae40ea935b1c3924263b5805105d2013c02684991ca62c347348dfd1b9e1a4402d808f105e0f4c839891d04be1b741b986b50d663b8477289091db92c363b5805105d2013c0268499010a394c1078d97215e13dc0a280f3053a36dc41783d320e62474125919722f237c435a91f1161936de047805b1b81365e10888c720aa20dc48b808f012645e402d805d03aa1ad46df8de70792449a6bdc16904bd2c3673a8e791cee242637b87850d4a435a174ce53041e047409881271d3e372c2928eb10d661d548bc891720aa41cc7498dbb01e5081e38f80110ae2081c08e8131024e237c6e54207874e1c7c02680110dc615c4103808f0126017c02e81d51be6385c9b481e31d11081e1d3871f009e013402880170dc615c405b83d3123a2424174805f040d0ba61e9891d105e415424c8e531cf63a048ce8df30ed61bdc36791f122f23a5c35a86a51d361e1434342078d2220bc839825f049610c41e9891d105a4084103927b161a45f43aa828b05d249f2484ce691cca398c347876b0d721b7238fc6e30ae212641d38e53042608546bf871f09ee143c6e98d7b1b6e023c417882d20aa408474990af1cd23a041288909005a01ec6cb4db78426085402c805f005a09447314d7b874e1b8c38f8dd30ae212646bf8db71af5374e729820f042a047409880ed1b76412c7494db79ca6143c27b882f07a6415448e8e93215e49ec740471f8ae212646bf86e3074e083c10a80f521d20a7408e871f049621bc1e98d7b811e2b7e02f8e2e8e3f43a408e8e53042a083c07a82cd053a12646bf8e651cc61dac02f86b910f6023c73a882d07a6408448e890922f236da371c57109320e9c729820f042a00040178037006a35ec6bf81310ed61c7c28780f5053a0b34731887b15be1b8c6dbc5251b2d1c7e8058e688ae30e9c0428e531c4e36dc2b8802f006e00d4019871f0a1e38fa38fc20f042a03d41668e691be21a9c25b857309d115c638f81310ae220bc71c45718262394c303820f0bfa17d4301821520aa41cc2b88e3f215e13dc07a829d059a092c9a98e6c8ae304c40428e530c0e083c2fe85f50c060854353850f096e03d42748571053a0b341258e6d1cee018435b868d011e464490c471f9ca61bdc0088051009e37fc38f84f701ba374c82a90af1d9e39a470fc1310ed63bea6ffc04f00220a7406d8dd320e6092c7154dd39ba6232c8d18e449ba70854108806100be016c7428dd30612046a38fc04f009a0144107821101e6047438f882f011e024c030805f00ba07547678dff1cd63a1470f868f10d24d6c75e471f9ca641cc7518dfd26ea39a43a6869104be1c7c1b986a51dc13a8e82a868f26a637fc735886923e244c475e8ef70fba3ba26dbce53041e085475180611b6e35ec047882f07a64154839891d1b763a4c07a936722153a4e27b850f215e3a7a6ddce53053a0b341258e649af7083c10a8d7a9b6f0184729820f042a04746db802f006e03bc2878e9e9b6f0474729820f042a36dc07780ed09ee143c14e82cd1d3e42bc73288c7104a092a6dbc11d0d6e083c0278e651b6e014474f93670d6e45126dbc0f3053a092c85b84be9b570a7407a4adf841e085476e8adf1ce9365e10782151b9e2b7c6e24d7b805e00dc01a8e9f1cca2b7e28782cd01e9255e35c805f21890e9e04f8957242601e46dd83a71b263a149138e92874f027c90980791b76255c56f807700b2048435c8dab0062365c6d18d89074e36cc6bd90d50d1a366c3e88db69b571ae404f80590242023c416902122fa36ac17090c11d4536ae35c812121823bca56fc09f00b204847548dab1d1a2b7c7864dbb813e484c03c8957024236ec7768dab1d1a3efe018915c9b7748ec72986f7013e01640908dbb0d6e430425f8ad1006223343538d9711c21dac7df853e9b77255c04f805902423a8c3b59246874f36246c983a71b7548ee91d80311b1948ee090809f00b2255c90980790e9a491c91d915d1d19491e7768da30062496a91dc6b70242430291cc6c3120d48de6e291531ce9484e17b8957813e021403d814112ad46767468e93232e3a02569cad31cf5464e1f483f50399402e027900aa2ef014428780f4a2cb014c48250cd80ae2412134c2c704d142c6026813ea10b06e4100500b8d520b341354f1b826a04e404f4f19827214a2764c049120939c60c683929c97084c10a867f0d0200b2714c6070bfa42c404f4905858e4c12119d0cb234108c611882331209380e35692489b3f22fc16d8d9e9bf315e49b64d9fa04209e26c8c2df03b60e7c94890d304ed35fe109821504a602040164d778d3a010c866825c9ae3181c10785f5042a03cc07680510a2535be0ed80929a97174c2744b6f8d7a1d547e34b6da49209b41bf857e961b1ae492a4ae185be2b82585c73b06212c0631b8238958b1a2c36e4a17818a030c5b64a11a22a31124f2cacf1586203456549a1810242124b2c691248d255e090840d082a255c565848910262b0a4abc5fd0bea196a447c6070bfa14b2446d191126921ee170888d2269) (ReplayFast.packedGroup 6 0x20d427b850f053a1b8c0a58253005a1264333812112a9052e2a18215041e003404f80ed053a394c874850f09ee20d4108814b21ee237c16d876d061219520a5c00d013e150c729883521d2143c3718215041e03b414e84f7083e084c20a830b0242052c420895b12ba00b20a5ce530a86003404f883521d213dc2878215041e03b414e86e30242052c109851b0612126426c8ed5005a1dac4b6412189460c241c1400d8a86081c72985fd0c0601d4039809b00de01c42d48571024243a441a850f0a3600322b8c415083e0c2c1088abd154a2ac4564819d1c36385c16f8dbe8a37085410780ed053a43a427b8e53106a1b8c40d83098d3a1c7a103c30909ae081a184c51b0c0e17f42b8820709ba150c1848ea91dda21cc3608e8d0a52199e30385fd1e36199c29346c190e60854108806d2246376c78d86c1023521ce039806f1d1a448c6ed45438022011404f43098612150c4394835841e085441a45438132150c04f48739ca6083c10a8e29106b0b3407643099c52181c2fe85430dc642ec184481b9d9e3a048918dce8613083c10a80ef09ee03b414e8607042617f42fa86030422206c01683090d1e1c7c73686b724321dac48a896f070643dc41d93790a4d0c2630385fd04223b3c73486b70ed61a4436e896f122a128c41d90f71d020c24293481b8422094c17b90f705b61db4348871f0cab3b3c32a8e808edb181c2fe85f50c0639b4731865580da195238fc0430e3d1b8e7328e9f008620d22a1c6070bfa150a2b8c0211aae38a472986070bfa01140a58543826a14a228dc02109c2355a251c1291b9d0e0e0948dc4840f00846ab41a380861a7412e414b841e0854076871701dd0086010814b1c8900860108e350ae2081c24c8d7f09a2128c0d188df023a2b7c71f84991afe0854109802d04a20e0c01b808f105a408489a85250a850e0e1c18e80834712642b88d7f0346017c02d8dc68347105424c85711afe107c1858e350262085410984a3005a09447258021040e394c26881a30ede1b8c6e7851b1d011b8e128820709a212642b88d7f1c6a00dc047882f105a415481083830dc613dc91684a510824a22371c2071ca61a7c38d4383841e085473183830dc635da251c021040e394c26884990ae235fc71a841f082a016403d830b0946402c0d144a3803e1b2424c869f0945068e09881a30a87083c10a8e751dba00d46bb808f053a20bc07a9055245d068e10782150eb6068c14e80f509ee0e0c89a921710ed0e0e7318e81006a4d8491641a390f6398c6bb8e808043008471a814b013e04841c180591ca6081c34f8da30062023c416902105ee01e4742913519123bca010c5711c6a027c090838300b200841038085083e10543648d7f00fe01ec268830b02822b44047882f10e6068c6c98d891b0636446cd41a3883610541e582110a863a0470b8dc7091e14040548963156a068c57845439036150c70e876d1b7d21ce04f801f0042394c6eb888e90373ae46e6876d8a022b822a1c41508360f5c1cf8d910796373c2808af089471bdc3b7874b10e61a1a1c1d0b309ee027c02c8121029638d410384d109b6368c7748031011e20c4470876d0a85052e71a8571040e084c107814b006200cc1c1812115a238546c284db2466369c6cd81e7012620cc45384a303260d7c93344a3840e0e0c0a580310066361456884db1b4e048470a92331b36079c049883320de154c8e64383829600d4715900b1ca5052e1c1814b097238d472982070d3e17f437b876f0e361c7427b850f053a0b3407184a32222199c09880611aee356a333c21504220c2403c811a8947018473481311ad50f8601090dc8297027c72982070972052c17b807700f21a7c37b876f00c20484047882d216a1c6c030915d097a42cc70b858d09b63a220a5c0610242023c41988a7105a42d4810882f013e124471a85711ca6081c34f8607083e17f420a85f50c0624241888aab0d9601f486086610cce1aec6d98de11c4a4a2c0549237103609b40a5828106be128c1cb81db07c12aae25c8ad31d5a4a32484c0610242023c4169021013e01e472b91351c5d21ce2fe8415213520d6729820f042a03bc07684f7053a0b34732869d0e3f1294825825c8dc713dc6d545718ae238d2360c2db0ca9169648481e1106a21ba2b8c5710022027c72982070b4a389a32ac6c310e515c6008809f040e195426a805f0d92013c0268051005e005c00880191ca61a7c2b886c11be204c40478d77105e20b414e9055204248b489a84f72306382a360c05f009e00bc7298d51105e20b482a9021226a04c43609273094a39bc78184f71aee0a748c146c1809e394c34e8e750b4b1a7c37b876f0e3603a438e457180be394c6fe8e691da615c409891a10b4a49bc4168edd1dc2408437b86870f0a3b9436089070a4a373a32ac131040e004404f804f1c5e1354028802f0dc61c7c55581e3012620bc4199055114e195475c92411ccd1956008809f00a2013402786030bea15f45638e690ab210342fe84150bea121432a847b0ca63472563c36d24cd2aae7698e6f1d8221a634e886892131a74908471f8c0617d4008809f00a201342be86c90032394c20f820f082a2b942c289a106223ff45638aab02ca05ac55283e7157d1b8e008809f009a37b22b8c1e31da607540eb9256840f081c72743a7824a)))) (q (q (q (ReplayFast.packedGroup 6 0x2012909c88110c1419639d9064a42310441aa91fd822e40728f8d15b1d3513be38684ee83071e940c18390a3d71b343e551d58dde13a28e7c1a9022d473638b82d28dc703dc39786e29d7b3af42d451cb89861392874d0e9183d471e3d590daa1c31cdc87051c18c8e45aa8dcc42d0ed946d638b86271cd946ae324873b235546c612c8390a35704648b5519d84ae3c0a8cbc333052211c439c871f1ae21b54820518780f2421a895d12b071545f64058ccaa2ef1fc414a842484c7110c13187a307193bde105885b110a3bdc4544e9b8c6e3a6a8abc411080e0e3a8a2c8f92229450e0d791c09dd303ac774514184c61e8c1c848f9823a1fdc47c512b84b24c24116511d86861dea635cc6b1c3a2e2a881c1a925a1045e08b9102a1eb307c07d8bc2a1d32f0c72b8c5ca1c3191c37d45c58b8a151c88e502f869622a2770c45b04713b761098355205d0ece2e68202822b0bbc20183b28223045408842b9830a0ae273ace751dc2319272bc0fb08b6395a73ac8f914ca29a463287370dde436c44787770f6e4b9247ccc651cea406447c8edca1bb4c8c86ac88110a923e673a8c650e6e191c47c86ef0eee436c387871513fe0f1a862c629206d42ee3259022a0a34144385417382e606140164efb88da0d4c3778f1b0aea1f0477d87e921461cbc3998963079a0f3c2ee83e121ae00ac0e543af832e0eba737c6271cdd39ee0ce8e7aa16f113c2288bd0a13706f41224dfd8b9637f284bc62b23654246368908d80fa421a825c8111525406682d8c64a0032d740d28b1c822304440164d05968e34140ce8be09ffb0d5c3c74fc3871a0e3c029826a95272a4c54b868699171c1c6454f1b86ae1e7c848418988860624314822d059a0e42786c7bf2119154627985509e070d540164efb8f461f8a77bc2ef074a08d2779c6ef0eed3bb630b893f0fe93ba6315822c9dcb0c8c608498d98ca30ac73c898d1dc3416c76ec7371dab0d0c7564ebd8bfe149a6b8c30d1d7a0c42303c5f50c0e35c428c4ed380a213aa75cd0131d7208aa488d03b12221092767c31d064631aa760c04f24093af603c91629d7301340784a518456404c02690f2944b0f1c86d498d988a0f5c2178e670e1e1c5475883150ee20ccc07b864721b623e437d844b08da11f445a885b07ea0f1c4c689d5144a39145284eb18e6e3ab6377877c9d5304b47a74ea386ae109274fc4970932138a74dc0fb04713a5e0d2823491f3126c47c4e93989e1db45be4e678dde399a746d01908f90de6221837924393a2602884b69d0b008c0e74e81863a307a73dc5b51f5139e673a8c449cef01cc13f4e759022318a737c4a90a250a6e058829a9cdb02dc8d94e6b831208b23a2c7450d0d39a61948c629b1318a46c44e678e6e1dda459c709116539963e090da921f174c48747498f821d22731c5d52641395e31a82389c97114411c4e4581f6066c11a4e398e7e13ba71ac46b084938a602791aa9b5311146d44e27834a18d411b4e258306160270ec61f2669386e6cb826b009213aa487c4a90b0109f63438e1704fa0f323c9c793121d385e3dd87c50d0d22ce06282b4910722cc44142b18562205c12c834b07191cc639887350d0d38561a98fc29c1711148094dff8c8214b26fec4c30b5937ce58692c8958b1ae456245e7841e4d022f1c5e30bcd36be02f8dae9be3019c8c34ded8d6e48626f4c05f21a91c8600987209b071e946c14c7389da31ca6f3c465158d25b6316896c8a371acc28d4de18d1a4d921c1c69b07050c7e18e831e9bb700d48a148dd886a2372045c0330115375e22292c49ba710cc9584dcf8076471a6e6c04323a9372e02091fc841b01448a0414d841a05321a8c24f06a1364621b8d9091bf10ec46f488f8c8e223a6e3c04324593716036928c9b7f01048f84dbb83e24c0a6dbc071252d36ce21c92ec9b57111c94f4da98c524aba481c04d1205369e232912a9b471d4c35d82e30de61cb246dc20f11b5366e220822899131924644426f8d5209ba1e0c6ab078135fe24c8d7e9b2f015c8dc4d9388ca4ce26c8c61d26953626809822b015641826c2c1870459360e1a98189200135ee30b81650876086a6b5c7bb0f8a4d226adc63d23d53546215832308f91db630e876c991311bc08c824898e7473c28a4b0d81be4c1a578c0e126552b963e083ce95c31ce407b4adf9b52369c3044ad3a12e08da568c635033a08da563c33b09112ad607c8238955719244b7c10d203925b62d9903492c7192c239880092bb06c423583ca92b71cdc07b4909861a0c4405592ba91bf187c10e488f8e861ef43fe48778e2e0b52439c7bf0fc921063df87fc906b18ac115481b8e7a1a1a3b6c0c304391c7e23887390ffd0f1e3de83c68dc711cc32580f710021ccc1e346c188e6472a333c44d062e0a2c23e840507630e64177426f809e0b3413743af87620ffc1d74655806a1a448974603809a088487091568ae3017c8be4543a0aa41cc46443c180aa0f0228dc68b2369128e31384ed21e90eee038814f03de073a1cfc00d1ca6083c10a82cb22ed0e0e1b9825e840f01b47c9414ba36209e2090c39f04f5027e34789368043194c62e400d8042355c006809f00de3c6a04fc00d0132150c30382130bfa08541dd841504a64d0c4f38e2f1b820b7c71a400d8a86394c109820f042a003404f90e901da) (ReplayFast.packedGroup 6 0x122c08e9255068a093c222923b05610ace4318404856321f412784452682201442389b305661bf45c582b1041649544a8834b06a6307c1459367174a217421c881692a30e343548fc28563082c127844516722d8421c828b26ce3a6c42e887f05610ace159887d849e11149a08bc28567093c2228487183e093c222934126ce26cc1458805108e49549aa887d082211841c68ba504b2217421c887f05660abc62780b7209d0ace0628709056521f6127844516722d8458e843905164d9c74d820b10ba21fc40b88b306962d5c1c6862b04b24c248d948479bae10449874805a126211c37e9255049e254460f8791088a4d044d9831905162ed443e89d513b210e48868bf50c5631ac4a1894511d2220415a80b709da20141168bf902b6185c9978bff26e24a32635c7910fea185c3d28bf890fb093c22293410f22307c42386fd136649544a88bb510fa02dc40280c501f60a2c18c93670d4a31ac1a98461090a1dc46a4886110be222441382ef04e20f3495d87ab0f0a065c3e387c51a5e18ac386822d07c243fa697cd391a5e34cc31b82f09a9303ec74d8e57046a34e46a2819709da461c6ff4c6ba6ce2e9442e8439127e1fd430b8c5690fb03ec145831926ce10e415a887d1102216c4a282390bbe1fd25dad3670f222d8458e84391d361e9442e8eed16b52e9674d8e451a192e2e92a9354908f122c18a824f183e11149a0909324aa4d9c608828b171627544ec8846971703ec5c5886111120bcc3938ef297173a6c54c8a9d108d26de145910c92a311140bd9307261e104498c4847a6e23bca410c31d0632320a395d0d50569093e635824f228a2e72394c2710799092622e888511320922127d035049d0d3e37e9200849f08241a7925506be1cac65a8c830876030418c828b1c3a211c39489b7080e093c07c80fb12a22fb2127c28b0632215444089131a5204741278e7484e709d41398820944b01dc0e44847886e213c43e8219108e0aba4dbc437071a0e3c12c815b14491cae60f843d069e49543958b8b06a60e341c7825902b64dac21d89b7205a215444086c126da030414582ae9717307c395843d069e26cc14580c1086e49549b582091c3a213c42a8881055e244c12c8d0b071a11548174b838b86406a4dbd23b1a911cae60f843d069e1cac2328485062a26dc1a9838d071e09640ad89b3086e03041458a25a6d208624dbc43d183e1cac2328485062a0d3c104843b136603041458e1d109e215444082af04b20e341a588a921c24dba4d9d2551821211e0ad91b08e5710f492a848708ce47c2394c34b06a622a422a8cfa8ccf1774277c6ef0fd50d3e6359379173a0d3c4088bb2869f4de46359255173a3b3c5c5834f0f222e0c145910d174a1e8c87089b71366104c2778a24869f2e744058bb4849f11741458319109e21544288829110a22a44238881116e0bcc177824f02660ad4157872b0e52017c34b803504be219c81091a7069e199c533890ca6f331ac9bc537f97da202c603537d99064dee4058c9aa6f349548a28cb5190610e470e83190516030442a888112260ad469486fd14ca29a408e87a30f3e1cc488e537789fe371a9bac46520394dce3138512a6e31e8c3cf8730a21b10e46d9910d116531ae6358465129d31ae21e923b18d649548f84c6b887a4954243846721ea31aa9b7c45508ba3432811c6492045424e23390e0903b20740484d49a6da4d9c9b590931a922ed44038bb29a930a2c0608e1d109e215442d88811d36244c6a4536d9936201c64c536b86420c6464c5369a1aa0aba1d8c85d10c2205c44483b0a4572164915518786a64aec8c383ce98d7332c5e8845f18d547c69b38c1116fa31945e191f11c394d9e22d845d180d4d9622a820910ad1aae355851289df1cbc2774c6b99962f44635915b16014d7630085f30af94d6e42a888105654d66427845d10b63a6a9abc20503fa173c0e95355983e0c646084ad38a8a18d4569534b8c324d2a734ce6918894d4e20982551e36206a9a7c1af23914d3630c842d2697059410d53438e8e458c1854e819d0231129a0c465090d4bb621d876ca4ab40d492a92ed08ce31122dec5bd04014cc621d902ca5db40d49768c44a65b1b943f452ed87e64bb243bcc6523e221da990c7170ef54c0e2a687b90f3e3ff22a8d2e50aa21a1a43bcb7d0876237c74980b710ed4bb624592c9867a492a962c54515a54aee1a983caa56317bc11652af8c924a7e122807720394a5e221818501ca0892948c04501494a36261928b8c82149a75ec6411d79495692a903507e631128c3c6d5230d4a2603780a50026046a93dd12723f549e646f88450265206e323888f10361bea925d24b18c549be1bd8424a4af22644275255a492110c243524b900e3192924d035188925760d8924912b9473e3248245239e4072924c3cf0daa421c03c8240a48f0d4c3e083cca48301c40e7523b88ce121a91bc015039d41960399162a06b11dc8a246c18f82258a1d7c1970d810bd6199829108de4192178c5b52069092617a840305de0bc407c87f9075e092217ac3a90756065c3fc824901f20bd2917c19b075948b639b877c9cd7065c12248058c5239aa3e4c64108da1f24402521d8c6e428290cd1510b51485e59583dd187121b6436879aa04f192c07b8963048a407439387ab032e03e481348058e6e)) (q (ReplayFast.packedGroup 6 0x6d643b8e7910ee39b46228c1f089e2df41278c2b08663a0404483af06b6217442d8851116a3a4c23e8717036a2e921add32721d106d650189ff07ae0f641ef8c39165611b48f687c10aea06d42f685f90e661cbc3b9835b0d0e1aac3f14e6d8112258c3d5864b08e621dc6228c1f089e2df41278c2b08663a043608c391cd622e61ec88b897571aa438d4ba58e6e4c820ccc433033248aa508d15b1cad27f6012801f0235100e201834b174a0bba43bc3af255221da44ac43f25650eb61ed83ac90ef21dc5be861f075e10fc044824f1856119c189848721d20fdc42e8895165521de60f8877187211541278c2b187202245be861f075e10fc233864b048a065c1a689630f56121c1eb83f7075a2cac44d889590a2374a43bc6c10111208e22a92a68ff711541a688568f6310cc91590492491022604483af25522842335c5ed23790eae7a8812f1fa902260448c6514220ebc21f8bc321ea201442e8851049e30ac5be861f100e374c6318b2b067a0fdc7ba887686eb18cc3fd428d8dfa1e443fa40898112284213ac4c309d109663138e6d11bd09260b48baa833f0fb4242408998ca307c23283af087e092461c819f011209d45954089849e30ac1a68b7d0c3e1174219820913fa28041d7829d023a058c6e983db109e214c44c88a9112a0a24146828f06ee0dd43cb879504b2201c16882cf18c61c5c05b8649011109d623292ca849311940cf83ed207e0eba0cfd2c9075d06660b591868113022416e83a90756065c0cf81990f62090433590eb005e208a044c28f04920b9413a92790cd60224412825ca36311342298d0ca177065c85d41eb833a07aa49dc6c3127542ee2eb82009ec303dc18190328d931b24343436388120f3a157c36d06c63d841574f8188623e02185c367055d09c622b889910b60ea411a827101f20c2a5b0cb6110a5406602691b6860f08443f684730c9640cc07b8313048a4a7c0e78155084a02c618380b09f03213c42a88a911023a8e2018361055d244e3e782049053174c3f543af849e2df46088c2b0c3e10cc99a8851116e0ebc1eb88291786244c7518c4508a211f2489c829075e2df430f8c11266a213c42d891316563e0460f90e92362428c8f84f8197862df430f9335109e216c7c083ed18713e0690e901892270fdc1d74829875e0f5c5be861f18224cd442888b7049e30ac21988291d46311423e91151022113c07b8c630e72307a414c3af07da091c8d843af96fa187c608933510a222dc427885b049e30ac21983af178620a47518c4510161144632847d07b2416c61c90a321d120a61d78b7d0c3e304499a884f10b604742458829183e43a48d883450f9247c2414c3372582318a1d7c24f185604741d78ea3188a4b147ea880b07b20f7c6328c3921762caa1d7cb7d0c3e304499a885912922154440884f113203041278c2b0866122c18a8829066e318c95d880712261c1c61c8c650802100c3fa921106de0eba414cc1109160c54232848708122df430f933510aa220441480c1049e30ac219811d183e46c41a2828b055e3e044ae8b2a9f03122c2328487049e30ac219820902c6256c632845d080a0d843248f511f02240c80e52c5868631141a4880b15c2319295dd2bb18c54b064039018a577201c3608c649eeb10fc7ba527186b6439e3ce90e6a4ab0124136524f9c8a17fc8524bb588b62ed20dac7c10aea0f341e786d1036a421a899c1b90c8244ca45ec71724010ebe4b180f70f560c0c1d783ac917322e445e524982d64c5a39fc7a10f3a1cfa45cc8b908f948de3d087eaa45710cc30c816b04354866023818a9c4f115c7134877978630e460f845523621214209846710ee492a90bc80b19e14846060935b1c39471602b91c4a3fb069431a83ad25ae08da86fc33721bd46c61278c2b1822307c61c8b7d069a0a2c21c93651c39461e8248376a2b3005400e80a4a28b1e8434350d58c3e10ec91588de81df009400b80ee8e8b013c026838a8e7f1cfc3a2505d960248dc0785037871e014c1c64b0180360044078480588be2c02127c24f048e20124c6c44513193f0e2ee84ea900b4924127880508d210f41f28486931b05ec4ec9306900b40dc402914519f52016127905b1f8640dc82e90d526fe0f5c1af811d08ae31146a888b510b6201490e898ca1ab093c92a905b26f941761fa8fc2a06f0fcc7e15035909e3872817c81118093f0e7e1905b049d3f0e7e18a10a037485c6224fc3849e003e21e800e9de7118c9874eed8bba080269bc7091a6d3b96261864124313b3e35287229d473b946224e758342066c5ff430fa6160c3a722c4a920b938d612a8253061937fe1c588f904d534be2ee91d48ff71ecc3fd427d86a61e8c3cf827c99131fc48ac41c1838206ec016411982323224697807d061535263f78ea29a67013402783909a5f4d0c188424f9a5e34cc3fb824f06be04744c640b18162493a699ca111a5f0fcc12742b98c56111415c4c6b8c9240dc8fe4bb590b6221411a82ef032e2e9613883ca9717217c5b0c84d03d52ce6296852b09e64b024ecc8f924e20e2a47cc38b0d5a0e3a127c24f167223e44ec4b5788d60f3259ccc65101627661278c4493ab192490849b3888a06141c8804f044921f61a98e3490c71e443d587e290433b3c4108cb4900b2d444058b60856318d42da92c4849f) (ReplayFast.packedGroup 6 0xb7c0a55353831a4c3c0c9534f87e6437a581c7070e122c0a885c68f22154d0e2208224a3af189c8eb858282971ae40a550b1808e42c2172c45108520d3423e82e511694d06311911aa64310fc19e8488a633119c40053178c7e1194122530b833642841ed8b8aa0eb13b483a53098eb621ea980c035011d4bfe1628d96a5db017c0474ec1858a3b0296bc8f30b3524ce3618932a5ab11cc12252cb8c46195a964c80b18cd28962208a24a58f4d04245843f06894b164048d40a583189c2bd51bb8aae46ea95ec80918cd3e062328f80a5770fdc33352a7a662456c11b52a39ba6456c568527986a60f9c95e524b88e21ffa923c6e909c548fe219821aa2070fa4923484787e2211a77dc3e91df5398e3148e629ce700d47394721841e1c8274bc4571d2d38e622093409bcf05c48814299853238e26c1c4451b050e0e01f8382883f10fc6f341c38866070a206c41f001a1bf420682d4907f01b441f4231841608c20b0c48f02c138d6021923e921338d448442d980ee0b624a5c48f129505de25881770059492621b821ca45f101c1e7418387ea060a33ac16f0ce918be31786310c5a300a908c62f0c622ae2904c45115a13b8607d8ee0a3fb4bb45c351f18bf6181429651ed8c8216a2298c5f70a61006e00d801101d93a2636b86868aa3143c74442958d0e0a542a851bd8bfe17c42bf51b78822101c1c65145a5aa4cdc843511382f6081284dc05f12814266011801501e141e62fd86050a4d40b622f8c2282ef152c0bb487d842221f20b9c173202539d635487229a6734cc87946758a9e19d268dce75169a16dc68d4e758b7216cc5a7418588b632b2028c445030a01441124d499cea3522800c445233a0e3c1c6825102e50d5606e802c82ef0d540bb4fb988b6306233ac355241119b633686748027004c008811a9f6b3f9c35b8fe29d131a9c7444f97808e0e4a560cac1177d3d067a08123024e3c827a0cf41025a3c92781c7ed06a63ed2754c17f02de045a742c6b30db939d609781311e4135267548f2e9773138c353872295772aec5dc4c0b888a083c5ddd03b1e0610925dccc191772303255dcc0b157519f6070883485371114107867d053635225dcc31915852b065dd8317177114c62ff8530957b0f745604abb95762af2605c323063a302a734c62d0b25341600d8e8495770c5c55d4c8ba456456c71341b3821a06ca172c45b04160b923cec79d22892d7e27680e320f925be2358aaa927b114c2288c068f1b043481943bd880e20021d7cc2b249624f42338c630f1a0ef49789057067619bc1d784670882121c183864710020c4c98987d5039a0d1c3b38fb8877b492c233893d12de492c82d893d060e1e346318bc316fa30e460883bd183d2b1e22d8ad092df10fc563493d81122b2a489c2d500a64b1a44cc3ed09151d764038b10877b0c6c1458433041611541a6861f0e0e22a497f884f127a1ca41b9902c872b0ef45d243078c9211944b742e590b62264454823505ca0ea215fcb11100e2c3a044ce790112492c220846725f60afa164d113253a089215fd24b08ce022422084892496119c82d878d0fda022422086471002426408e834512260afc1fb924b0f560b2418987d5072a0d1c1838fab0eba3eb215fc20f1f2e0afc112930108490d1e1a38d04952f115c64545a5806e1692512c6290455244e9258089088248ea013c9fd004e1a1a1aec35d084922e61f08a24868f39d4800430796be33bc6858c051a860d341ed909a8593492c3f680890c960b245d28a9708e609148198963041e0c1c1a3844502f64c1c1fa903b0156450c699804512250f0e61c8c2b07b231121a3c08924961fb44b180f708e640cc32582c9174a2a5c183824503520d741a384270d82065c3d58e69188a204445c4347841e40ec21291b701610c1e92584730d821fb4044864b05922e947348a97048a4a7c1078d2902aa053c1a38445060e1094112935305821e8c1c94347a0360fe47ea42c9a0f2492c239864b0112083c3f6811d07860d1c8198245088e0b2481d8a97236f045c8c3c0e521eb05e41124a97952e204453443c3a49611cc32580890fda0f0c94f8245059234a623986c10626073a164c447041e05540a782c904490f0e83c924b023a0d1a1aec3c306b922e66858d2919de113445c5079a4960224220934107e60ef64b18441268211cc3258245077a4a7c81980f7041e1fb41ae842501620b24112831320f13d868ac924087c3008c00e811a804f0f84013811a87ab095c014801f03960f521a3cf61068d0d760aa835c8f1b47bc925435d8f1a0d72874c34d2137115c8fe5049886618649514e938c5605e47494e6b8c9239aa81fc7a525793e06322909a93b30fc40bd9307261e10444ec42af84123e04157821e9dd3111c7744271833609c27fccba5048e0d126c2c629088e03946c2445988ca441a1bac45906e93a6e22e8e9a8493058c124419f88c2067a0ccc34d03313dd621483769d27039c1134e6d8f7215342d342dd85ba0ea269bc117269e00b23c5c6d30f1532660b4932e9917217c44e887698d70a2c2188816974b11047fc4877869a0f6c9174729886a1fd2355c7c70b861f92177c85d10c2205c444834b0e520bba1d7c3af0e0a322a1d7cd37193106d6324820f207618ac46d84ed02ae31aa044c1b520b602221adc3d91d19))) (q (q (ReplayFast.packedGroup 6 0x37ea4fbd055272115c6170857093e70b6c17089a11abd27be00c8e4693c3432c976437d8256017c1be49558b5e41148544935a70e388a3d6c7f11ce91c063d68c0f13c21c0448647ad8e061c244f7890c8ecf414423d46ff8fe22eaa181c6c50e960c0c29445838c0a43f22aec7f10d520b1c391450580ce468a00cc0191c810576362907880b31bbc50393888033144c3f887ef04a2016400c86a309fe141200cc059003201040ad85130be618040ae86ad0b0615747cd90451269157678884ff0aba312a0aec0590d2a0064020851309221fc43f787ed04a205743b384ff13e627bc62984a518a21bfc34388bf0ea21ac48108f0f121a435c3668e8f1e261eb488c476782ba016428984ff0ebe31420aec059003201043a6815d0e9a016434a80190082144c25c87ef04a213fc4f984a509ce230c024889704d60a748b487311e1d057634a86b70dba245c82a8f9a80b300640ad851309721fc43f7825100b24d740ae86ad0ece25542ac89f71bd525563f88f011dfe1bbc38d47678c0a17ec2f986010d6e46bc7fb81fb9e02402c56f415d80b212e40ae86d909c5057600c815b00b24d7428984b90ece24142ae89f709ca138c4fd81fa80b3006428985d300b225543b389050d3215744fb89fb1e1636c40fd804f02b927ee3f887ef04a2402c3548dad0d0e1b9c38d476782b6103c2f980b70a0208b46258b770aba05ac0b28f11184e2c941fa876692ab006428980591fee442c9c2890480b3103c20b87ed0d5a1f743ec89fb1fee25546d88e2900b125563f8840f082e1fb44aa49fb8fe2103c20b87ed1e16255639182c700b100ae86b90788033006493086010be600ac2e9857a926b1adc3af9178920b3c5c8058db882bb1a8c0ae900b1c5235d47578061006e457c098936083a30b1409d81d08a0b27cc9c44485881e17cc1bf81f7272a063c09d822a88f700f42824059890a17649c7402b8032498428984b90fe211ec27f850100b21a8c01581fb0e361dbc83c41fb8d461fc43f782511e2e36c47148eaf03f61a1c36586c51d2223e67ff8f1483f727dc27085571e0100ae02992050d4649843f887ef04a205748058e291e2e35d47578061006e04c4047882f20aa455478090bf1e2a1b14343802b12aa037c2ee818c82bb1a8c3f88d4d1b6200dc482871b1b321dbc09890bf1b69016627f850103f6014c25c84e309ce07e449a8059214e27ec6c5806b02b9016628084ff00a623e4052805902ba27ee8058e5482bb05746d648f9a4c2014c2f988f90ce236ac135493580a617cc94e818f032236ac8ac41fb897248c41bf86a9253a36c427184e703f64e5406f818e88f711ec28987ed18a617644048c4e91f3103c2f980992002033411547679d9a27cc3f887ef082e107412886a30d0e1b2c36383cd1d323c7c1d08c3288f7144c4f984b90fe21fbc12884e30d464e2200cc51309721d9c23d8019189623e470284e50aae123470748f98fda1f747078799184e17641f9938e88f7144c2f986010aa6160c9ae86ad0fb211ec703476789fe14042d4ce092016361a23dc7f10d6e11ec6c38fc70e9a1d7c38d8e0888f71a3c8058e291c1237dc27f91e91269006628988f90b5238146fd840f082e00643ec8e070ece3fdc6c3900b1c5237dc242877f08f6311a00cc4b90fe21fbc207841d04a20e3c13680190092013c3438d5309ce361c91386c51c1923e620785f3083a180435486ad11f23824707858309fe312c3cc8c268b5312e412885b10b521a8c27145a98b6212e43f887ef0bf618042d485a71c22162c4fd8deba48e1a1a2d4c5a90b1a401c6f586c320d637d22d4c5b126ba12e43f887ef0bf618049ce85a920d637d49cf89332012381a9cfc7f10fde1b1c34389f70f9a155c707539d93f61a1c36384e2a00f1fbc3f685870b1a37ac8358df500da12fc8a688d1072e24743e590070d8e381a40fc1df103d4e6e1cb858707754e3e88a938ea733018401981e101214e5e4608dbea72b01241bf81f7272745640c85391922e146a9c7cc4910123112762ce8f0f56105c20e8ec5079a0e8461d523180a648c29c6c48d0fd14e2e3f98f10a7131ba434345138c0a17cc28a900b0a254bfe1708c208ea71b2412886af1d123a3c3a98d968a3318142f990cd25fe146260bcd791abe108420b830d182e3582364c2510d461b2260bc2e1182d16763f787ed0da616729c3c05d03b649329c2d0451b7d4e0e92c8092a70300dc7cd4e898fe21fbc24c8e888b433b1c7f88f170dc2245c48e905507a645546b78f011c460f262d083c8a6ff45fc04846d58ed61d547594389871209ba1e4c7ef0fda1b541e487caa6fb23448d15379a6ca4d9c34691f31d694d9e36e876b26cd464636e919125d91d4e14e936500be3aac3678f0f26f236b41668f0b0ea604c443d5379a6ca1b3c787829d00be3aac0959308a44348848d0450d8a1a24ca364c7f10fde12643645371809e0b14879c13721e54db601880331b0d37e602b8df88e9f3a4484d8ff0812b4d9435784970fe2181421185fb0be609443c586cf012a3c743a78ff0812b4d9436787551e2a3a54345805f01294dae018812d011d141628284a48b3b16743e553698f86169a9b3c7551d4a1b3c75953658fe21fbc12884970d5e1a1a349c6930aae13fc2504dd99d163a9c8c78dd8a6b70a9c12e535580ca) (ReplayFast.packedGroup 6 0x27e7288e311bde38dc345803305d100664f7826713420204332825113de099c7448689013e1b2400c81fb1dae3aac01b84ff094a04c43b285c083f7027c00c875f03f63902133c09f13de1b2400c826706061d7c34583c91d423a0c9aa805f1ba224dc2928ede8793027c00c89ef0d92099c181875f2702415448b8ac51c610c0e76b8eab1d1e00dc34a84ff02620aa64f084a484cf027c4f786c90032099c76b80370d2a13fc25288c311c20aa43b1853e855327bc36480190a26049c0968ddd26e236b2133c09f00321d7c1338e830d72017c56289152042469c15485031b4238a435687f31dc50aa61cb89ef0d92006404285130fda314c275859d1dce1ecc2e58c4c84cf006404f875f03f7238c9c0409f93de1b2424c80190a261fc43f78251013e07ec76d8f0b006e14043478db104ce3c5436786870d5a3c5c1548e910d72017c1748eaf26e2377c093935085d31ae4098876b23210aa60fd82510fde1fc44f7849904ce3c5436786870d5a3c5c00c8edb006e1b24785808121123f247578ddf02621dac02d808f105e0f4c82a891d22aa37847808ff10fae1682133c1fb13de1b2478580190842105c393875504ce3a444d082a91d5e1de41888131021e2b32154c1fb13de099c74889a10e4e146a133c1fb013e3b6c2808db113de1b24785868f003200dc289805f243e24dc6ef93711d5d07ee04f89ef0d92126400c85130fde094480586a90aba1bfc3d692e51d121b3c0fd85011b5a36d46cc8d950d1e0ba20fdc25113de1aa474485130aba1b2400c8ed703f63a844ab8e82813f27bc2898421082e094404f8edb03f61aa42ae87271d123a8418682671d05027e4f786c90932006428987ef04a200dc04f8f0b0d52157437f87ad25ca27ec7448eab0d621b3c7478f0f03a30b841be409f803200dc04289ef0d9213ac289868f215e231c82a8837122e027c37f84850e9a3a1204fc68f013e49dc748409f93de00641288e890d5a3c5c6f08ff10fae0f2449a8ec68033144c00c8251013e1a8c3648ed103a20aa477884ff20f21fc43f786c50d0e1bbc53f42a98a261bbc37f41d18032027c36481d11d4a144c3a687650dfe3bc20e8c09f00321b246b69295053a3b4435185130fe218142fd87ed04a215747148ef11b4a1a5427f847b1186225c0e8874d0ea20c0c77a41d18fe21fbc8b48ef50d8a1dcc53f8686813f0064723851303a20aa404f8d751ad2402c37f84851a9a1d343598fc6813f027c0fd8e55090b126428987f10fde094480586a90dfe1a1c3a686b10d9e3f1c6da41fb89321fc43f782511db63b7c35486cf0d0d027e28982510eaa027c76d900b0d5215743d68da11d123a8414e8e83025e0b84864409f8d661d5434784d70db6245c82a917303f644c404f890524c216a20fdc6050bf617cc30081fa813f1acc3aa868f0db6245c82a91730a2609442d780011caa402c354855d1d12366404f8d948553074424c85130fe210843f7841704a23c2c76b900b0d5215746d68e890d0e3aac2808e8f0d9e3c3c186826785c2306a0e8c1d105523944720807504ce268426b84850ccb422428dc2fd23e11216133848504a23a243568e5a890b09441338e890d5a18042f9857b09fe1d7c37e8513090a1de462d8f04890b12142ab8e4c890b268439d8d3084cf13fc3af86fd0932144c3f887ef0be61804128848504ce1b3c34386ad0a363a6426b8e8b0af6155c3bf8d308a371ae427f875f0d161b7426b8917122a246482a902111c214946ec86930a7e3ad40948de4890b396427f875f0d1638c412887ef0fe2126436786870d5a1ae424283d709ae1faa242c2510fde1fc424c86cf0d0e1ab490a8041007a135c80184a10aa612142ab8db91c1e2b7c09d9394890b3b0c2428e048553074437e84990a261fc43f782511ae635e46b4868b0ebe1b3c24784ff0d0e1ab46be82a91a9a146c89f8917122a246482a88e11f36128400387930cd219946af87671ac20b1438047679f2a14946a74665810242247e48d611a9e04a429f451b9ae61ae46af808121121dfc62842a989fe1d7c34591731186415444b89170db6199435c870b1abe0aa404090891ac107460e88d731ad21acc28d8d610ece35346c391728ecf1c9c289937123e1146e0e88d6909fe1d4439386fd0a260c54133c77918a107463a887270dfa144c12880490ece074418a877904ce13fc6284267862a1a2c03a87510e4e1264210840f082e17cc133851b062237444d093551d05146e09a80ab21d60294016816d2025099e18a86fd0842103c16a8da10a060aa464641d19c82144c6a986ad197a1d9c35984d71896146c4fb86010be615ec27f868b00921d44289841d124241548b4917322620a746dc8e0f04ce074409d84851bae03ca4fbc9f70d25146e27f86b30d163c1c28d84a11b0f4154625451b891e1acc34586f30a36245c82a8793000e3e6a65ec7510e4e1bf42f986011d421de475a84ff09ae32f47534d5389321fc43f78251098a1a1a625c917227d1d9e02487510de61bf476b869509fe312c7558d5304d638a414e87671b59354e356938a98973b5c39385130be6180418a877909ae3bfc62586ad1e2232f62bd8c5b8aae34c2625c513062a1c9c20b82511d12386c747904105c232f2607c07123b92eae4048c5a964b017c0a54adf9d763b0c766913124c2)) (q (ReplayFast.packedGroup 6 0x1fbc269802b0032016426990790032497428c805909ba134c04a809f26ca47146cb85fb0fda180436685a702363bac7808ea71d163c2438b876b00da317c4a08c670f663b0c1f48c3a823717ec00c86af00b2134c26e860126ca1b342d3925d0a32025436c809f1b2e046c0fd81d124c248c43f3411b80321abc02c84d326ca1b3492e8519012a027c35891c506be365c24b87ef04a2057424682e30e62046a0fdc5fb0032016426984dd0c02169c92e8519012a1b6404f8d970ab64e340fd42e39d4a3a7473e916d1d6d07467008df71c12074470841fb9df23c5c75a8f1f03a31c5c3b5858b18bd05760ae8f171d6a1c5c08d415d8d1a05743b5811b0db61c5c48a8ef11d223fc485a806d0d7d05767528e7d1d6e01b43c086bf21ca1e6a08dc76b18b1025602c801909be394202cc09f00321abc02c80952462046c0ae81d10d921d4c8668f0a83a300649b286b11de23bbc700900b219a1b1436580331b4a3a9477a81d11d0d057608d80190d5e025491891c50702016404f93650d62365c14e84970fe21fbc0ae8ef11df2380480590cd0d1a00cc6d284851d4a1dac17493671d0e246448e90d711220f4c77a832b1db2022c16d8dd51c420ee4986415d812a00640ae8519099e05dc92e415d84a200643578e891c6200649b286cf0daa471408d82510d5e3a2424285fb092e17cc3f8860508461e2c04a838100b2027c358805f061a023c1e9891d26f1046e00c8059013e365c14e93651aea35b480590cd0d921b3c6a68d611ae61b546bc812f13e6432204ac05900324d9435784970fe2181421185fb082e17cc20e8251023602546b68d651d121e2c3678d5f079a36041d08c16812b016400c9365012a1b5c72340958236121402c80191b2e0a749b280950ea63bbc7528e870d8a017c9848ef4812b046c2428059013e00649b286b1012a402c0ae8da51d4a3afc74380310ed60df402f894105c23bf43668ef482bb1b64242801926ca1ac46cb829d0d5e015c24b87f10c0a108c2fd84170be61074128878b0d9e0f3436a830303f6057474e8ecb03a239fa0aec49702ba39f474a91f32192246448e82e311220f4c6e4832d24fe35bc0ea81e1157a079c70c8df51d16167c16c415d80be250475b887b1e39025600c8d97053a4d947788eaf1d8e3a44367809500be21ec78a411b80b2027c00c86af092e1fc430284230bf617cc12890cd1de235d476386c91d121e2c78580950e9d016602c8019219a027c72a405989721fc400c84970fde1abc015801926ca016408d8d610ed61d6c6b986c51af1046e02c809f090a046c3b5875b02ba3c5474a900b1f7e10820aec01926ca1b147858e8f20163efc6d6411b890a027c00c93650d623abc80592531b31016604f801926ca046c0ae80591d5e3aac80586c51b32489c759405980324d9408d815d090a027c35880590d8a1b34785900b03f6430202cc3c900321abc3f887ef04a23ffc02c8f0e82bb12e40ae8d728237046c2628d611abe3ffc6bc44c5813e01841e49259090a023c0188421201623e47574485813e04c40968eaf20163662210cd991ffe36d21e4c09f1d223a5480592271b29046e36c809f00324d94366811b00c20f247488e7d201604c40fd925a8793006403093650d9a027c1868e3700c204c440c92ec861b1b6400c86af006607ec8058ff11c1225049188ec683f70064357803126da48c4181411b80324d9436691c51abe360403689411aca0e046be8f8f1bc1027e00c93650d621abc30285fb04a21bf404f81fb0792046c6b9875f0d160c346b685270da247946af430d9ac2108420b8e890d9e357c3bc8d79061a4bfa08dc0191b2e1bf4210840f03f60b54262848500324d948e28057092e18142fd841d0c020944294874700de04d4055811b014a41dc754914302b1131683c848589a600621e4c01907924d920fdc01926ca0f2400c851924ba18142fd81fb090a174c78c84e8890b07ec00c91c50a3249749b28057081e10742e9817709d240fc83d87c50f8645c47b08e3b1c2639448908e3084cf1b3483c41fb8032146492e91c50d5e125c3f88605084617ec2f982510f16133c0bb907a813f1bf400c9365238a1abc24b87f10c0a108c2fd85f304a2021404f81fb04ce1464373925d09d205dc3c5907a860736b46ca8dbd21363672133c01926ca099c36486cf0ef1099e00c936502ba006435784970fde0944398877883f7027c042801926ca07ec133875302ba13a2133c09f010a00648e2835f26ca146492e817706061d4424284e90d9e099a242c6c50d8e1b2c78e8f051d963a540f388a28607027c00c851924ba05dc0fd93650d5e125c128830307931b240ae4303810a1fc430284230bf617cc2748e890f163b1478941fb8db2027c042801926ca1314274417780321abc02b85f30c022db204fc0850032136c267809f0a32352c92e409f80324d940fd86d1099e1ac41e4875f0d161b7448a90b5013e04c4752908f1cf9027e1e4875f00324d9435891c509b607ec368868b0dba24741e983031b2e1bf4210840f05aa133c2c180ab0b96125c1288acd0126038c086810903aa49740bb90ff013d0f2600c830326ca07ec36686d1099e136c2e587ed1dde3aac7478f130eca319c62f87b322990c0e00c81fb0d5e125c3f782510e61099e3af87511e1d07ee00c84cf20f1) (ReplayFast.packedGroup 6 0x94c6af812d016e1a043398017005209447928f2b1e5a35646ab8d490e3a1c8c3b887751e763cdc6a9869116de081c31591db1e663cd449c856f0a45358608e8017003e02926afc0b7023a005c00f80f9014a3d0253ac0c5080e20d605b8d53106a27c205fcd5307ae357c05b932b260e0f5c0ea80bf018a09441cb929314ea35840968f2a94eb28cc3cc8a749ac3094c12b862b23b608ac0f784070795357e05b93070ce61a1499587a90d02094c12b82511f9a0ab47f787230c56476c1158407025a0f2c0f78f3c9ab71184220903a89031184240903a9aa7278c060899e92f725cc060897a875b0d341d64d4f87b243a20ccc3d903312c0e06280c3170d2b565818ad50e0a2b626a6c641098644426a5cb6126610f9e1a983e7071d34de30b88aa9a6304348e4410b88de042c1204c8d8882189494d8c8d2025346e3248cbda03a4a7c4f74c8da62e2c9c6d34c6781821cac1fe4c29a65e30a45684c5b898647b262ad05b19552e2e5c582369897171c32e45638c3205ac2b142b1833a0ac2614c8e910bd306e3a1873d0d0d305e1dc8e769817201c4088c4897774b2462344c1806a04c42604849a23221246e249678112259a5bcc6472139026e050809b00592dc638d871d059641b25b6d151223d2ce601e84a6855300dc1544b27815601341e44ae5a03a2b7e203822a957b39e4551c813101e311a54ec7c11ab529fe37b872294df00fc36e919b122e05a48b740598d3a156402c43a780b60e9a534c69d1122432c02c47878f0e15b43d44a4f9ee2049c79f48458266211410e4a4b8bb21bbc3f04a3d8f8242020abc7ed08e6055a256c4ad01ce1452279c5450c5a16521dac64709e61cf429642818da20bfc1da828087930f2480f42618792098251bc3c91f0105ce1e48172852b0f2414a4a2187924672507c3c91775281e1e48c0a8f3b0f243ce41c187920702501c3c91a6d27ee1e4914284fb0f2413e473f87921cfa4fbc3c916711cc61e4873090370f2440d49f38792473a4eac3c913a9045e1e4811682230f24088491187922442371c3c90dc527be1e48d8892130f2448443c787920f1a4f0c3c91ad527761e492e4934f0f2470b41bd879206f24cac3c920bd255e1e49348929f0f24830494787924b724a0c3c91be50b661e482d892770f24871468787921a1a016c3c9005924d635c805f0d2200d449a91a7127602441ed920b24ed24ee3489146926b1ae434891ac92630b2c879491980be4a0c0a548418c862102482c127218123e602991d0918701f411e83c520cd23063b58131270508ce1199272914704dc115489780d63e4a448c03500ba024243dc14f03de011c2a147e783ce24ea176cdcf21964daa0a5c05f26010196176806502951f1663588b68f5b054c0ab840720251e2e21d80c7128d1e060548df086ab0f2406883548ef30f2406c91368ecf0f24858802d019a062a196c37d06591d963b2876718ae16dc62a47678b7216d462e4765964e2cac2d98b288ea3346c3a840038ed2000c8604753802a44923a8cd1d1a4616d45a8474f82164cea3a5c8e911ad1d1e3d5896c87cb11841f247019fa63fcc1768f708dff119499042cf81be0b3a1f2c3e524491b5622f8ad08da71bbc3f446cf88823da2363c40f09110f261e486c68d7f15140b286be8d8f1c9450146bf8bc622b228cc3f125ed11ee746920888430a9c18443c988420f244048a0e884311ec28c84208cff140427f8f548a33176428c447b8a32176423d45198cba146423d458b88824aaa241c4410905146632e842194061084239858a884310841e486c688430f2435f905b079247bc21086cf0a32115c33f46cf901e265228cc6310c8e4c643d5846706260f243f686cf10be227441385190da616dc0ce859712da178436a880f14791b569518877134e292c10790c48da7293c43b8a368d9f42845688a4e8d93066c07d8f668843177421046c7901e204c53746c588ce4c4a35fc80f13b91a5e69492d4862311c4188468388e60c4a33fc45b1441126e0b4930a86c711b41f687c106c6067a24cc45b25450f2624c849b0c8e0f2233cc85b1dc119c6323874b0a5519a600c90308ccb1e942eb8e248cb3256c0444563a4564b3c2b14605a5d2465a300c7991f1517061a092b48b53066c7b943118e720c422d0c47326711676315931a8b1f0d4c2368ae48b1b10f41f8930f0916104419d8dfe8abb119497d451987e6253a210c55d0a321974501842108ce162e40790e1140d108632e842108f5160e21e83f32475157632e88131405146e23691028a331084537865d101e29a2289c46524d513161a08638892f1a5c9ad44858c8e4c6223dc67f0cf219c4341847b1526201c54e447b901e20245514423887a4d3a210c6ef1d3d107621e848887931cdc29343b7808a3b4a1dac3b707690e8648b892112621c2c334879a86fb05a40b18b78865b30a45b8816516410cae02d8127011d0c0e02e8302861b1a4436e4303806a076c04842e388824bba133c63f0cb109862208d8883f7140413041d18d2a11ea0bbc6531f5105760ae8fa70b1e3f920aec58d0b163eca08dc8c126ed027e3488dec812b1b0c0988de880b3010c253402b80ae00646bf92648033006402c84dd00324d9401586d304cd00ae04f802b012a1b6400c907b2389027e0bb802b80b2006435784970fe2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc3ce87e480d301a4090427d87d209f2062c0c504b513ce2d984f282af192c0ab44ad8c5612b24bdc01924c91e2e30e878a91f3006447c455d887a15724bcc05f1aa920d67e4883492e7006491e42fb80320bea4afc01923a111b619f846c9273017c89a4911808e303a2c7c3e90b1d22ce00c92068d471a8c92a48a588aa409a157c437055d09ce1268272876311541d8440388aa3bda1ffc3ff0805045622a811482c301040b048779a0a417213ec46904f921ae32089f682e711140b948358da2451214ac73105290466237811887f70fec751480d887222ca1bcc01906f10a0e00c82828fa30fd481f47b188ae21da12bc25713a90bde25182f7042a084c2668355005a12d485947a982fa3ba23a4c467062519963d584848307060c6cb86648d9311447dc446d81c647321e5c25504ae1fb423384248393257c4c08a23003e00a423683cb148607244fe86c913910b3e22382ce86db28144038a0a833306641b6470794d6203c532825b0cba4b34062403b807621ac12e4193802e00a40c9435b88a20d6c71347058f56353a0c9c19305ad1b1e1ec834d1ee91a5e4ff863d93da2034505461989862db21c8c1631a950d9e4048a0a818b18f42ed8367077a03121b3c017005209442ed839081db0d9c23b861901d90e462e8818d0721031606280170052095c12885d10fba39c230cd2e30c7a005c014825704a24a8432e818d07222004203860187261f741c543918fae1f3c1c845a98a8a158a2b7c2a51b99120e31890a087ab0c5c23e43cb84221fb4239903a854f4ad415384671416096c40489fe86fb18c477042a78d8e0a9a1a1c34314361c1450a43438e121c1c53d42a786861224220843d0c72278c0148017031609444cf89e912f2058c7bf82a71ef50d0e006903b088210f400b801f0052267c4f4848b04b60fdc1f689ff031625e44f5880902c6282c18981cf13f206847b942d78ce61a143d482d713d205ac4cf42d79f161e644f4425ba56e4b8c97089790052005c0c586730d0a1ea44fa89e906fa1802077c6810ce6095412880ef0e360b5a076d2e301da4b844c08a2f0ce6005c01486850f5206441ea8a5c81db4adc9718673002e00a4342818b25c21ea412d8343134628d40b280ed079615ba1a1c34302d2058c4d74343803e00a47c5879906862a741e581c9148e16a44e741cb84a6007c014825703962d5c0e744818e1223721eac1690c01096e971825b130d0f2e00f80290c7e1a5a1b6ca6b100e29c21a1c80b15110b7e1a687b08333202c4088a9e81db096c0148017031603b44d189a91336114430b87991852202c40889b1137a4c9c4dc40ed84a6007c0148199145e2714216934d08a2213c428885b116e0d0c51581c9033603b490e8f77046a11f451f82df20b6287a1a1ca9d0add06663cc86730d0a154c3d4801f00520d0c0e48f7906da066c0cc89c886db290c1ef83f91f390d0e30c922b10a623a49978a9d06ce298453888070f8e292c535425b92fa25cc4c087990332202c4bf8a9d132d03b607683db07b22602076c97d07ba28ba062c0170052095c128838d07161e940c640bf86da42ac0f288a4810f278c05f867304aa1a1412b8251010e03146c78f4b1b1a3d4407689ed08c20f2c212899f087a27a430f836f06da3d5c86a878b1e861ea437e89f10af2145a076c0bf010e031408e825304ae11dc191825b1e9d0316043811d04a6005c12b802501da031471d83430796096c4f643cb841e356a1a1cfd5064627b42308482818b047400b802501da083c043867b0ce6095400f868504ae094406289ed06460d0c71b8fbd079612041ea84691222281c11089e906da3dfa240c01704aa007c012846b0362281c4bc83df13d10f564f3811d07a90f2e08e825304ae0f2c880846b13ce0f564fe8f6b13810d0e00b802501da03144f6825304ae096e1a18469079a1f041b340c588c24bd2043c3e904a602fc0628f4d04a23d2c08e8017003e0e5c4f4825b07da0fbc4f680a512f20c8c7908f4f010e0d2413d86ef1ea50316062811d002e009407683ed0902101c110844513da279c4f483230e92096c1f789e913da047400b801f04a202941ea8f2f1e4e0d243e8871f06cd0f564bc89ed023a094c1cb808707aa20d40f18f7d1efe09ec1a486ef1f0920d67eb8fd1069209ec3778fe687ab094c2e587d70bb20f544b191148e9327a408e8017003e09447bd83ef014a25e4795816903c627d42e98fc48adf202c51f4481823a005c01280ed07da083c062867b0ce61a1412b89ed13ce11a448887ed06cf202c50540c587da047400b8025017e0b6c18c80c501da083c14583d704aa095c1a18e331c6e27b4215844f1aa222d442d88a906ce1094236846b14163a6c4e0436784a23ef411084451efe0d9c4f440c59b1e36347a78481068502fe08e8017003e02dc05f89e3018a15bc6a9883513ce110418c83431faa0fbc0528d488adf278c3a480c5016e354c4f88a0b209e202c4f640bf93c602dc00b82550052095c12880c5018202fc53a856f135a28cc1568e2d084a261428b812d09523cac49c818d09ba25ec8fb8f7a946702dc00b82550052095c72a8425130a145c09684a91e7224e40c684dd12f63e1c0f28fe8935b38ac1568e529273005c014862b127126164d68985088a110451983df14b115be05f8d61017e) (ReplayFast.packedGroup 6 0x3fac43380031fb23b247f886af1c523d64281804b04da0d7c135829d00fe3fb43458f8d0d6e1d7c0158fdb091a3fd42ad83a11eb900ae3af86b70d1639740f286db122e245448d8921204242d4453870b22d2141437a8ff31ee23f247e9911907c60e642178848800701fc7f680951fca1adc00185870ed612ec46892028007022c26e8095011600ac7e786af00ae000c7b8807f04963fb43b58fe51fd61adc7c6820d1f6605747e081d911a224747ae8ff5091a0804594420d84da0d7c7f6876b00de0aac052919503aa3f6c370820d12350aae7f580a30cba1d92125c07f1fda022c3b580951fca3fac35b802b1f9e1abc02b824b091a09ac7fa829d0d1a1b6c48a90b51f823ecc8ca811d0ed6432416d8c1704ff423c7e9424ba0f609b204ac4d30117000c7b8807f1f1a3cfc019808b012a3f9479f8fd300be3fb4098808f105a40842b889b0812b3cfc0458fd31f1a00cc4de408b80063dc443a807f1fda1d5c92c8f8d006604c485f808b01263f947d981e120a63f6a015c0031ee201fc7f68f8d007e0aa43488fd300563cfc13f8ff10d4e025448b907324be092c8558f59053a3f6c2878a7f123e3fca04acfed012a027c7f240959fda149404a427f85523f4c7f6803f0ec2125c8398917061a1acc43a402b9fda00ac83989170d2237b4433402ba4be092c24b8f59053a3fc4287912c800701fc7f680031f9e1a440158f3f09a63f9428291391bd900ae0018fcf00fe3fb47c6803f00b60e9c940802b105e0f4c7ac8ff120e62474353850f04960a7453f80959fe61acc3ab830c8057000c7e78f8d007e125c43783d3074d000e03f8fed1f1a000c000803900663d6479f80950d5e015c72f80730056402c3348fe51fe21b447f98da326fa24aa001c6af00ae01fc7f68e5f00063cfc13f8073005619a47f286d100ce3fcc8d18991119a3d64493900b1b463fc213fc0031e7e01fc7f680959fa6463c43c88d109a60252001c07f1fda3e3409288c103c2075c7ed8fb300063f4c8c7887907a60caa001c3b920a601f413f91631fca0b6c3588002812b14147f2407f93aa02547b8806700fe3f647c681290972397c26f84db1e7e3fac019915d03c63f4c046882f105a41cc85a84bf097a19840ae807d210625cc7ed920f1f9d01fe26d807e840f486c7f9407f80fe137c79f407f9fd602547c6803303c601fc7b88085149e2754041c05b011a20b485a908f24363f4c8a58ff280ff3e347f581e3006602547b8805b010a020c7d9807f00fa3f947e98a4f229d020e7c68feb03c600cc04a8197010a3fac10384d10105081e7b8805b010a02047f2815d149e461204acf8d040e01dc037807b00f23ecc79f8fe51fa6075c01982ab1f9e02547ec84db1fd6268c44990bd1265025601985ab1fd602544e7420d914e499a103c20d09a2081c7f248939d823d6402f812d0119081e4498fcf09be3cfc72f89731fa6081c7c649038fb63f6a449c1b51fa63e342c88fd9007e137c2688f3f1fca04c485f88759f923fca286c9c51fb50aae26f8f3f006a01dc03d8fb31fca16ac106c4db1fd506d61548fd900423fb426f8f3f006a017c3508e6109a2136c7f28feb0b563ecc1068f8d00aa053c15585870a1a24cc94c839711a607548338837047a19149b585a71eb2151c48184b7036a0632155c2a91fb200847f684df1e7e00d42688fe509b63fac2d58fb3041a3e340a7805f1cbe3984155882d26d602447ac81d51336240c87f81cf08d640ea155c0211fda1344150c83b1fc908360108fed09be3cfc7f5820780be4882010c2a91fb200847ac80ab026e08347f8875f040e3cfc35c86910dba245441d8866840f00847ac82a91fb204dc055820d1fe21d7c35c869101f2397402f8035158a2c9448b8915123a41cc81083d30496097c8d3809105560a841a68455112649f444e8207075a3f940ee81f5899e3faa010c0f9055239740108f3f00be04b44b2891880430aa47ec804b09a613744858feb1fca21d47ed81f50b5a057432e802090eb1ae4494917b1f1a07bc7d9486789a63f92154c2a91e7e21d47f2886709a63f82433c8671ee221d47f289b110ce3dc41548f3f10ea3f9435e875b03f63d6481484d91fd926c62928ff290cf3e547f688751fca0aa426c8f3e855327a47f688671fc21a7402f813113620aa46bb8ff309ee13fc14e91831fe127a64338fe10d3a00d4174486780be21d47f289e91fda1ae44339135231e3fcc2928f7090cf408443349e990ea27562688fe4939f1f7c7ed49c58fbe3faa3ecd2290fb23fd243ac9c510ea3cfa4e2c035137b04c48ae4867806a1a444168867122a023c12e83270db921d643a8d671fd926e67c78dec90eb448c7b889b91eb2011441d813510ce22fc71a8874937307ec43ac4df1fc102ee3b580ba80db1b0c036887b10ea232c8d3939b126526c609889b082a700d41118f710156397c730825300f200b40a990bf0a463f924d8c14b21a624e248fc7570d6604c485f891f1fca01744d7d0531f6526b617685a51eb226a65938f8c934701dc03d815c9337078c0ee8f8d164e3eca4cbc54920e9261e37692368293090c12085ed15bd002e01b81490016150c4178090930b15cc2a84981806e46324bfc0150022073a206c213128e103228bd1c50a2d25f64088bc48f831f1c89941218bae15d41f787c10e5e)) (q (ReplayFast.packedGroup 6 0x3f4a010c03511a2247401980951f9d000e0198fcf00623f940158f3f006a234448e809f1fb21a44001802102723f4c48890cf1f66225c7f9403580663f3c0158f3f09ba3fac0188fe50d6e000c7e085051f663dc44888139026a3f6405d8f588067000c01992611fe900ce0188fe50d6e00ac79f84dd1fd600cc7d98fc111a224747ae913f0ed63fc48668fd880671abc0158f3f00623f9435b800300aa397c730814f00e207bc83b80a700663f4c052826b04da498c08e893b06f610941e288c31cee3dc416d8768806700ac79f8003029e07bc0198ff50d1a01c4018883f1fc900ce2bc8870806300ac2698f3e805700ac7f689d5000600ac7f680331f9e48cc7ed8e5f00aa00d47d982fb1fa6017c126814f09b63fac0f3825102b63974730849100ae3dc403b8b2707923d6405380b3006249fc40e87e7253220bc41685870b1220e48109119072e0e741cc81d3029a08fc2bb925d09ee04b406480cb086e0a2c202405780663f3c0158fed1cbe000c02a80351f660bec7e986c309b63fac9198fdb03ce015c7ec8ec11eb200c44824057a47204949438878806b000c0158fed09b63fac0198fcf24663f6c0f38085032e080c01a85ad02ba2ca201ac02b09a23fb2019c02b1fda27540158fed09b63fac03084b9006a00cc7d9815d03ba4dfa019c0571fa6094c001802b1fda136c7f58061006613dc01a808500aa053c841807d1fb600b40f38e73014e20bc4168831107241cc41e88e100d23dc45278905010603fc29f86611fb20c6c12e406984a616445938fd91eb23c8c91a4057806a00ac7f684db00ae3faa019c03500563fb426d8feb09a23f940198fd300af16ac3618fb3120a3dc403b81b48067000c0158fed09b63fac2688fe507823fd40198fdb21063ecc0ae81dd00c245fc44840338d3600d4739836f24d900ae019802b1fa6015c36c8085000613a4034857324ba3f3a019c02b1fa6015c7f28085000612ac0348fcf006648c403c807d1fb63dc45278fb30a0a42f46b7406980563f4c02b8fe50d6e00d44828f7100f2047c70f8fd8805701fc2558069000600ac9188fce805700ac1e9891d012b1ae4806407f80560f4c48e800307823fd43469276805702140158fcf02960084527402b80d200ac00140698d72000c7ed807f126a3f647e78251017e02547ac82c51ac63fd434691f500d224547d990b5164e0214527908f01263f940f381f4817f1ae4001882d07a6408448e80fd23ea3ecc7fa814f0782358c80a8df8812b017c9b5407f9fb6000c03f8f59017e3f4c35c893512f23f3c1e99261012902fe02b8fe500c24a047e7803300fa3ecc0ed88c080ff000c05f807f00af020402b40bf9fb63f4c49a8fcf04a249848058ff51fe21a343b0806926aa3ecc5938f7080ff3f947ed807f006601f47d981db03b2081c7f5407f9fca3f6c129807f1fe61adc7e780351f9202fa019c11f1fb2015c7f286b704a6000c35792311fb600cc7ac803102564302019cfe5010a1b640198fb303b613a4103c6b7000626147f8888d251d00ce0018055029e00b40ec8feb0ae607cc019925c83b3021436c85b109d1025648e91f51fe901fe35b800300fe3fac0f3908b122a247485a83d31f82454c93f8fb3012a3dc208fc11f21123fca08fc0571fca021436c84e900ff018400185731f26489c3458f590aa23fc202bce5f00ae3fcc359875500fe3f644bd8fcf006a0c3448e83d306563dc417e89a0812b2c9c7ac407f80ae133c7f586d7062a2304129800300aa079c0ee8fdb1f66053c6dd83b9005a0a1c8348111267d015e2678feb0dae000c8448fd91182079c0ee8fdb1f6636ec1dc8521050e3f2c80e40338e42429a015c6af2461000e0198fe500063f6c015807f1fda3e3426e8f3f00c20762019c4cf0055000e0018fd900fe3fb401980398d6e08347f240338056000c7ec8f8d1cbe398401c8fd309ba3cfc04a80331f9e015c35782c312f60a0c714826b1fca01e403e8f5905763dc47d98281023e075c1034095805602543ee8ff4812b3e341c19073122e01fc8068fec807300e47e780951e7e01fc7f68f8d007e00ac2678fe5004202fe4828f70812b1374015403980063f6402b86af04d6397c13683791c523d647018ff5005601fc7f68f8d0072137479f40398d1a017c01c86df04f6245448e839720420f4c13c8091011e469416d81d503ae04747b88fb3047a22e2015c0031fb201fc7f68f8d1cbe3fac0158f3f012a3f9405f8fdb041a092c7e780571c0625ec7fa8fd30d1a467a125c07f1fda000c7ec80951fca08347f5802b1e7e3e34348824b233e3f4a125c07f1fda00ac79f869100063f6404a8fe5017e3f6c1068f8d0066414c0408fb32112268402e8ff305fa293c922420d8d721acc7e98ff30102422205fc0951fca01fc7f68feb00563cfc0018fd91f1a08347e7893522f602fc7e986b3072e3fcc17f9058841b01fc7f68feb00563cfc04a8fe500063f647c68e5f12f63f4c35c851d07a6247489f86e11fe21d34163875521f63fca04acf8d00563cfc03f8fed00c202547ed81d990324e6204ac07f1fda3e347f5802b1e7e078c01980951f9e015c7018ff50d1a44ba04ac1e30ca900ae7f5802b1f9e134c7f2807f1fda1adc3488f8d22f63f6c89e807f1fda1adc02580031fb23f047d991950272022e2828f708057) (ReplayFast.packedGroup 6 0x2c79f8ec11d9219fc329853c80633f6c0048fd300163cfc26c8fe50d864a54351844300063f8473092611fea155c40f8fb3077636dc8e1887c8017002c7ed80031fc200247e9804f00663e340f1805f130200c2019c033009e002c7ed80091fa6000c7f092331f9e0aa47ec87730fb63fd402985571fe2373434f829d2085014e1548fd900063f8434e85b100be00dc72f8e611fea155c8aa89811b9a22fc46381d503ba0a741569021106e20947d98f590296097c0a7804d023a0d7c0c58191068a088411182db06020be42bd8277084a15241cb928480673fcc0198ff10de6000c7f0869500123f4c35e804f00163f6c02f8037049a123c72e805324663f3c02d8ff50aae45544c08dcd117e231c0ee9021121a209413c91a70f06097c1758c6b11360eb202dc00b1205014e0048fd3009e000c7f080331fe21a547c6805f046500ce7f9804f00163f6c0048fd300be000c7f080331f9e48cc7c6823323421a644168ff520420e0449c82691fb100ce7f9804f00123f4c02f80031fc21a741198f8d05523f643ba86bd006e0bb490f8f591ee20b2c09b80331b3e0d12027c50d001700247e980031fc200dc005887907a623446d78feb09aa00ea005c0091fa6000c7f08037001622fc46388371b5e3fac26a82a0806b000c7f084a51b9613fc2808f8d1fe20e247ac400b80123f4c02f80031fc2014c0278fe5006a3dc40058fcf09aa3fac8aa8ff524c23e341198f490cc21a5427b89071fe23f64163918280a7013c7f2800b1f9e00247e980031fc214947f989391fb23b0426a8f591fd614040e88f491fe245947c6404f80163f3c12880091fa6017c0018fe1006e24046e291191f660b6c1cb804f11a620dc9cc8091011e3e340ea811d00a6053c02d81171171016e0428a4e809f002413f400b80123f4c02f80031fc216947c6800b105e415483981a3053a00ca01dd08f1fc900d67e98ff30e02488a019c0031fc2371c27b80091fa60aa47ec805f006e0bb49bb8f591fe201348c189311fe6487c7b8400b80123f4c0018fe1006e36bc7f584d51fca00247e991f90fb1002601980091e7e000c7f0800b1f1a010472f803b006a3f6c4348fcf00b6018c03c8fc912be3fcc02790bf028e3f9455284d50409018e004803b006a016c0058033028a2a94030c5dd0409016e0058f8d00063f840048f3f007600d47ed88691f9e00cc02085911d823dc47ac805b01521404046882f20aa20e425280c90cc6058201dcf3f0262293c2c88fd8806b002479f90831f6601740018fe10066002c7c68041011a20bc82a8dbf006100ce0048f3f00163e340f081d71fb6420c7d940099cbe22cc0398fcf20fe0b6c0198f5900123dc409180351fb2433c7f984d90f023f9201acf711eb2048c0018fe10a0202a434e82a5007500260198f591cbe22cc7e785911f923f647f982a500063f84097875b0012018a019c0031fc2397c4598fcf0d3a01cc83f86cb20ca11a41cb800b1f1a011401985911f920c1409a890909b202947f284e103563fac7d9806b006900ce7b8803300c2018e26c8fe480c33ecc03180031fc2397c4598fcf0d3a1b2c832839700163e3425c803500af13847f5403582ba252a019ce5f11663f3c0058f8d21063f6c0018fe1005713848ff8fea8043433c7f9400b8d96094c0018e5f1cc2002c2c380211e7e13840399065008e13647f5907f08d205740a781ef122236dc1df802d05b2407414b85f70bda17e421280b504421d9c1c390a68043000c7f08e5f010a00dc0158fb300ba00847e7923311f249847ed80791fea076c5278699011a20bc82a84a509fe14047f8900b1eb100860158fb3001600cc0108fda8067000c7f0869d00ba00dc72e81db060629a4176882f105a20c42a28f5920aa41cc85a88e126ee129412e8ff109ee13f427c829d23063fcc3ac8033024e454c2a086510ca623cc734403380063f8401b869d04ba0a7425284f726ee3fc48c18ff3009a3dc471a80ab023a054c07a402b8d96094c0018fe11cbe053c841807d211a3f6c47c82db1f9e00ac7f284d51fd6079c0198f710b222c9c7ec8ddb1eb100ce0018fe1006e016c09382ed01223d64416804d107a462c016402b9cbe01f447c8fcf21063f6c0a780031fc200dc04282530972018417689ad1eb2293c026808f09ca20bc0f985428017000c7f0800b24663f3c02190831f6600ac79f84e11fd613647f2806b097a232c82a85af00631f6c7fa402b801648cc7e7802180063f8402190831f661f7c3ed8feb0ca63fd40ee91ba8017008479f8fdb04a6000c7f08e5f00563f9426a80810b0a3fac47c839703ce3f3c01885911fb207ec0988f5924862c9c026882d1f66080c425805d0016069a018cf3f03ce293c9218f5b106500ae0108f3f00c2397c01580790b223f2447c8fd91fe63f3c35d84c08057008479f806100063f8401b8a4f22fe023a010c25300e6011c83f82db0042053c48884d9005a04740818fe5014e3dc4033917509790086039907f05b61b2c83284691cbe22cc7e784e11fd6011c7ed825300063f847d983cf03be0d6401680a709b23f9403580211ee216440558fd903f63d62010c0031fc212f446588cd119e4154894906f1b8e03fc29a85be800700ac79f800309be3fb2001c02b1e7e00c47f2800300663f3c01a88d1123a027c7ec80210b76))) (q (q (ReplayFast.packedGroup 6 0x281202ec1990072197495b80c480b7007c19d83431ca60f2c1b64035806a1a0433d86730d0a2a644038a9280731a0433d86730d0a00e48258a6480b3007c02c833f06761a0433d86730d0a016c38d81990072188c825870680b71a043398b7080b31a043398723003e1a0433993410e3a0d044ff881313d9015e06390dd1b21014e852849c809f1a0433d867122210136070862b0c920434572404384a609447178e2b1aae052c417883120aa23846e3853f1c7e0e7c268875f1c9d01060709096807b19248b5403b82b615fa01cc813101e29aa01ac80f006900c62f985f52075009e39b91c0804b0d9c4ff401f804a007c19b89530d0219ec33986850062009c19e833713ce270410589e3051610e407d8315010e37046e189eb0806213c70e899f088200cc81d8a0b08fe3a6c1d88f6c8063007c018802512b60d9a018c03113fd007e01d802512a61a0433d8673003e00a4342803d0c7a256c4e4905b264e47bc511802714c2074c01c8a42807b204c01dc72513fd00e607d81a51ecd00de95b80ec804318940104025804a281201ac809153d00ce1078441079500c62ae825a804b00cc018801704aa007c0128811101e06644b387ed04b6110c82d8035263a0724503403584b6110c07780c5259500ce1a48031806210f4407825b12cd00c64a98807101e0224017848708ce282a017c3f304b5008631f865a8017002419b85c30042002a015c5470b861904265936880431884856400ba64a4e3a004c73b1d59001e4058b1080071df437b877e800300247f6800107a624747c8400180163f6c00480030002139c0038fd91fc23cfc01b832b270e3dc47d9802100be3f4c36b82fd2119008600480030002139c2758f3f00163f6c7f093871f66167c01b832b1ee202449b581d503c23d640e589a880170024001800109ce001c7ec8fe11e7e00dc7f680330072002c48b891d20aa0f4c857938122e6023c27b8ff11eb214dc0268a4e8017002400180071fb200cc7f090a91fd9001e0008f3f00063f8401b800b123a0f4c1d38f71122e41540038fd304a600247f6868f09ce04c48b98525011e024c7ac8ff300ba247c7d98fdb164e013a005c0091fda1dac00486e11fd9001e0018fe100023cfc01b80091fda1a3c174400180023fc40058fd9000e3f4c1548fcf009209440048fed0d72000c7f0876b1f8e00ac7ca8f591fca3dc409a80ab04de0b3403a912d220a14440b9400180123fb40038fd30d72002c7ec80031fc21a3c3b086dd26aa245c48a8f7120aa20ec7f28f9b000224dc4d8400780163f640048fed00063f8472f8073000e1ac435b8fe509ae3fac3b5803100423fc427f84211f9e19a43568ff511c61a4a010c0091fda002c7ec80070d6e3f943b584d71fd61acc7f980031fc21bdc370891720aa41cc8b98f5920163f3c0218dc7034616bc27b829d1d9e3fd2003c00b1fb200247f6876b000e000c7f080091fda1a3c36e9215122a13dc85a84ff1f8e3fc47ac802109ae3f942828f71205244b41668fce8043000c7f080091fda001c34786dd1f8e3d6490a84ff1fe213e448b9055094e18542a9907309ee01cc0058fd91cbe3fac27189550aaa372c36b8ff51f1a00d47e781a304be21ec814829d05460a7c1af8fb31ee224b430181290042028c0fb8ab11fb60d84118402183460a743528045119205442c289a108d23224391400780063f8401e80431eb23f3c8058ff109fe000c7f080091fda1a3c0058fd9007a3d640218fcf20163fc43b086dd122a42d448b905500823e349308ff5000e123c25085570f263fac37984d71fe63f947e4808a8017000c7f080091fda1a3c0058ff10ebe13fc01086dd242a3f1c48b8915005e01040218f5920aa40847c68fcf02760b142508d6323023fd4488837f0aae3ecc7ed8feb01fa07e48b88fd2804300247f686b90d6600847e9400b9d923f3c0298ff3219e3f4c00580091fda1ae40018fe10086015c7fa89551fd6135c01d40578ee21bdc0018fe10d4a410c38d829d09ee0c22029c0031fc23b247e7804300123fb434786b300a6485436e84f7122e245482a9073216a24940d1829d1f8e3d64022813b20522c040788f71004a454c0328fe51fa6135c36b906522e23fac843846912aa372c16d8ff51f1a1cb435281f710f61bc43438789079d014e00487551fd901360018fe100123fb4347803926e224c49268fcf009a29bc7c6404f83c23e3201cc05f00ba26bc7e94033801200e47f6403180063f84022804700923d647c68fcf0ab215ba015c0091fda000c7f0868f1371002e0018fe1001240247f6400980123f4c0188fcf05523f640058f3f00563e3401981f700063f8426c8fe5211e232c08d90551fe2371c6e784f71eb204ec7cc403380563e340188fcf00163cfc0048fd300063f847ed80331fd613647f2892900da3eca019c00b09c23cfa015c0311f9e002c79f80031fc200cc0158fda806700247e980311f9e002c79f80031fc21f7c7f58059117e42d426c803a8063002c79f805700163cfc26c8fe5252a09440048fd300063f842d880331f1a48cc93080311fea161c2d686990aae24cc038814f1222232c4a3905500a500ce019800b1e7e13647f280091fa6000c7f0848d009d014e59c8f58809f4e5c7fa40339fb607942d880331fb2122c32e8d5c8067000c7f085590082) (ReplayFast.packedGroup 6 0x163409588131432077c53c412b891e124c50981df14b5046e31a820b00ce18440ab811b088206940b0812b256628b20b0c44107d62922033c725150a04ac51c406580a21c94315806715e24bc4070902b0b3a3a4c0b68161037a275c0328a851472082c09541bd837a078a0b0c22b080e07bc1208ae5035e058403e41ef820e07ba0fad33b00f607be080802c837b18b40abc20b102606f2033c05102ae07bc03341f3902625820f7cd9b1026045e407811714d9078e40989ca80cf055c0f181ef13a23a4c409806714bd07be0ab81e30c5a430c74988130393123c24881ef039204aa0f7ca31138e019e232806683c7078c0ab4153892a12440a941e3841618b43158611023606948618813037a11041f591e11492056c05a41bd94be04ac51841578e4a06f44b4406388de018c12040658c561c9431986351536275c81984ed1d26055c03241bd8e4a06f431986351536068c4eb41bd8e4a0224315812114ce202c54d81a313ae082c1278a3902562a143d480bb1432294c0a6c323004d04ae24784950926185c3cc812a82431c942478495092211046cd902b07d6404c5428a3914a6056c21a8799069a048447288ed11de20ac2ca859307460dda05ac48f092a124c306814c80a31c94028898f12ea1844392898f0c5a12542488493016a1eac73488f1037a2664455820b12ee204c0da8982837b1c94404898e816b1c944c78809101e266486d8992811b01ec2358629048240740dd85f9012602d40e5407b820e4cda028c1e3033a01444ce81a1134a11ac735405183b2078c028819d034201ec409819713962914235910680f7065c0ce848f092206f42328241229209142f691e103ce023403d8fdd0ae63f8a0f3c809151507964048970837b202440781bd13bd078e0ec862d091e124430881c90235077e384850683b7192c04f41d98e4a28020e5c03522cd068e39286588317186c53c41618bf202d2093c10702c1027e2208465013d014639281270346076c4da89d703b201440ef896880a31c940f18a790c2e07942f685f300a228e446e87091016286420f8a6680a3154c92e848f092a111402890ed031623942b0815b072608942088419019a4a7c503418b8396062a0f2c6170e4a123c24a84931b56286438488dd14721114705822b02b602dc2b0874b0a0d078e39281df12d24bc44058a6683bf185c392848f092a072c127818b147223940b4856083b3076424784911fbe3f7426b8f3283b3068c30b81cb0c66123c24a818b023623940ec41db9012068a0ecc1d70ac10746324810d23cd072e24784910393392472184cf1c790706232801723c106f684989da836b15741ca41a3824e068c4df8127133a1c944da880f12b626ea0d1ca0d03461c944eb880f1026276c84989ca834f0d0482b41a38c2e123c24a849112c61eac0d1880f102639a447888e70ac205a44ad8a6d0aba28ea0d1c72512b62a540d18811072a299a0d1c725049e1e344b44199832e45220c9c33d237e4c820c5c495092618cc45641738c36046e24a84910235058608080350b39057625a802c82a7069471390950b2905369068560829710b41ef90391ba504ee37e87768237046c4788594827313d427184e90096010a093c6350416125424985b51a6e049a09bc20b092a124c2f58865046d04d68b0928c824f23c4093412f8f7e447a096c4f1007104ae95688b0824f1254248819d0b29049632292c2824710f486c41218aca17842b440f1858203c208fcdd324ae0eb208dc493092a22aa08bc4a90baa189c0be8e63005247642a58549006e035404d86e709d5044637784ea816b024c7af80b481ff020412240fd8c9213b4315806501fa105c2078245011e404a07ec20f0f5a1822077c5db04cd03b66058bba8197378c12f40c990da097a062c135252100360068d1a817f003420640bb801a0482055c00d05ed02a60068b268137003404d40a7801a306a04fc00d197902560068c8c812700343bc4091801a0d52047c00d0791023600682608117003451b4087801a0a52041c00d0f39020600681c080ff0034501407d801a27ea03cc00d04f901ce006873e80db0034435406b801a1cc2034c00d1035019e00689f280cb003408b4063801a044202fc00d0dc5017600689ee80b700341e34059801a2782029c00d13b9013e00689a6808700340de4039801a265201bc00d12ad00d6006894e806700344a34031801a2502017c00d0d0d00b6006802c805339bc2ff8e44804b08941138407002f17b4122400d802e0954128802913fe204c4f682a7087e0b4437e800d07960092014c017006e27b4017848a804f10a41ad401f882a17f437d4017803e1a043398017004e1c7419d805c804f005c3b8801f06820cfc02c86810ce61c8c285850f004e446c34b402789da00a434287ed0c8e438486d80270a4e105429185a300a5005e00f80170682018c032401780c600e400b805b087a017a00bc063007200d432387ed003e0cd402c8017236604ec09b804f095213dc08e80290d0a353424e80430a11005e0318039006a119c01980170052189c0189353087a0b5c4fa406380b219cc00b865f22350166392801f00c60d0402c80659cce1a5a031c059003e018c276934100824bac9b9805d006a17d41e5843d075e064c4078a8680c7016402e805b087a096c02fc3af101e)) (q (ReplayFast.packedGroup 6 0x2be0d28e27212a166a04dc0d501ce00b2012c0251012026c05780cd021616e42db8a8b0e922a0a085c99913121d242d9898a819b02bc0668813130503362dc81e2815f1844409880f0c9e02bc4c18a7314da16dc9938a62815f110495980cd0b62125424985b7015e045c3a489d30216293208bc4950926277c52b810b8416474c85040af83b602bc54840cd9332424c4c9409b804a2024085809b024a1e4408b84f70c22123c24990631b364cac05b811b0256251446c85070e1214d4066412b902636cc509411b8c221254249820b0c62046a092c09b09ee18442d884950926045c8318d9b02fa4cac2e28581016e204c531812b14e618b446a880f115a29b4257820b00be272a08bca8b0d8a078a085c0251012154c40981170216049453992bb101e2a82085c0251012154c40981170b62042c308812514e6364c1fb89df04024214318819714ae115c09b41258d8a055a085c791013613dc308848f092a124c0ad83c10ace38f4472864f1159026e0858813022e026c2d081250c621d244e541258b42190c308848f092a124c3a48a5f14b6272c31590c3041628c445687bf0f3223942b3815b077a404a04dc1170b622a04539862b1d26413c8f080d502da026c1fb931f0059045e09286c5152216cc545410b9b36204c08b8a5a819b418c114932b12b2270c204840701b20334085412594c616cc52f409782f619d49838093036e025c0ff40af8c8a36a42a38629041e04945c190130afa089c3d08407081e12c43c38245015e010a092c6450a8e05d40c381730bce010c01684c9024905ce32285470c52083c121901d15ca010c20b919882c339b427184ab00d503f608980fc804b00940aec80903b1048605482448157119c0d34025804a1c94055812102ba2a343a48a6682bb05745319093101e2a3a0aec74902af203c9938a6c82a71efc86d808882431c94090881315190486408872510264c9c54a40ab80ca02ac54087251536048429a897082930cf45d241218e4a2a6c308848f092a124c0a98a73060e277c1058631115e22c446c88e90242248c9a1862902b6158454541218e4a2a6c308848f092602dc06f85070e122872055c02515221c9454d8065015625c49788148815702ac3928a9b024205264098a72824311046cd89990242277c322809e82431c9454d8611092a124c10586310bd62194407837d21422a845148a5707da437a055ca8b02421e64520815314e61c9454d8611029202ac55041538e4a204c54d41498e4a2a6c24a849325e20fcc21189711c7228a44ef820b0c62474c1be412195161c9454d8611091e12542af88e511d2216c4a1881314e61104978897101562a8480a8a1d08721fd437e909f066e28a41be89df1b261c8446d808a81571c944078a9a80cf1ccc42040658e4a26d44098809101e01944d54051894602ac10a82131c7e04240ae4025804a01444d58725136a20244078065937e424c4dd4051804a1c9440989b4804b0144032802500ce04840f988130a6a296a090c0670e4a299c4088a9510162a6c39b87250aea256c52989d70c6a054a033c06703161c942478493268602dc090896914f2052428385370e122a5450c909301ca034c19e8a9b02c21b3c31989d714a6082c0d2817282931c946cd8a85091e125446b88e90abe1e443cc8847147104860c985350a7229f48498809150102d61fb85dd0da5019e0ad817902fa05ec03381bd0292088c09080b50a6a29da05ac1210c5a11dc05a820b039104863928a790a6e2a5409090930c662a6a033c17b02fa1c940ab896914ce202c54d81a313ae082c31a806682af05f40bd815b031618b40ab81e3091e1254248856111ca23bc73487ab102620244e5896314e505260bd817d02b61c940de814914f229dc31680b51012082c5408395139906f6392896903271b140f24149888205ec0be815b03161c9424784950a6a2a1451c85610f3223a44a180891b661ca450c86fd032500960328051004a366c83182292656102420380d9019a042c0a4818b8e4a18440c54149816e1c9424784950926052453c89d71432082c31a8709115a23542834149816e1254249862d03ee082c08dc813115a2354095410b9bce07bc03e8240804b0144032811b004a182c2ef85e50c2240ac0334025804a05b40bc815b091e125424981bd0ac2239447588ed11de23644158149016e037c08589cd03be270a085c0df019a02dc39281ef00fa477c0fb812b021629e20a4c17b02da05e40ad872503ce275c51c81f502921e6452981f10d8e38e453341e782da05e424884f3032e0524409880913961b144ef414983de05220dec725150a27440f7903303cd00963928025150a27440de934303c7204c52f41bd81b203340b081f6804b1c940128a7913ae06f406c80cd0216058453341bd8e4a123c24a9307044a28e422387991432157c85c8db282171c942478493016e036406680df00fa28640858709144e141c4419322804b06f43168495092207dc98381f911e216540cb802503c507e6247849511ce157c3cc8813146107de06c80cd03c601f469841bd891e1254248849323c24d0c2f680b701b2033406f816113862734384850711aa23bc73488090f564c644ef416180fa070208dc05100ca18d41058725091e1254249811b205605ec9838b0d0c1602dc06c88ad11aa) (ReplayFast.packedGroup 6 0x172c377909f00062ee2141d05905050dde5568d9115b10c3629a830c86ab2f2c6c88b68824b2c0c55780c715b5005600a8124863f0d5408e831e85430e14150424d87e20932091c46102450cb63f78996832b0ab40ca42518e9a0942172c2a902b1031603780c4825f11cc452411b87b20b92057c43718cd01de0ea832c8097130c2c385cb00ee0ab43a686ef23aa046c271804b0d12194c7f18fb51fce44ec25d40778c82130c2e58e6d0f7e04bc6fe91610c32153c94680af00ee1cf414f82d7005a041405241398b96130c37791d5023604e427182d71216012c353877e86db058c95341398c8a130c2e586ef0a5204e4772411b8a8e190426186ef223e39b427184af023601ac8074367901234821b0cb4b214233d216cc85105b10b0e6e982c286b7202465c4043808609121aac355196e0c9c634435586420c64642434ba36e0d2698187a3005d0c7e194831f064631b21a2d2891dc90d0e21a91168657202456742a7a4220a9c404831b95522ae45848aef09362bda153c809054d012e02584b6861b2c4c2998b0485d309ec174430b861a122a154c2a906360bea154c30b05510c6e154830d867a0c2e3a483048613203c9624305901e4af2181c21320e10c064048bc685ff202461142fd8faa1dfa17dc6410b961bbc261877d0efe39b439a805285f320245ea42f790123302176c809165d0bae0cb810a83230f84009819085d3173462d42a985520b7e326938e85bb202466e42db90123462154d3270552204c4078afc855b204c16d42a98552204c16d87bf264a1a0c6a684c30b9637f403b90f705590aa640982a885b720244078d2c85b32e7c68f8d7b16a50b5e271804b09d10b463be877b0dca014a166c7a30dd61faa165c4c31d790a5e3d38296858f0ca45e242c586520c7461042c399ce4d2c5a142bb8a8e170c9a241618b96190426186ef02c2039a156c6410b4e17bc73684ed0a4e31cc05342ab87b20b7a057c4c3251a472c05784e8837f071c0df802c855314e429a8d16854f2aa42dc8b08854b1c64388802e854713c401a42a1803249ba132c26505a50a7e37486ed005d0a5e25992c0852b15343c7428789864752141c53123d909ee0db827a83f3034c0fc428190122fc213fc4cd0b5909f639c8f0c84f706b40164279901209de4078c0884e70cf495a426f901e2fba136c809101e2c4a135c809101e2d8a00ec81310122bfa008c01d002206420a8c0472725008e011815124a104b60358776803748047378029003604b2134c05b249508fe43f8429089e0a2c1858c6a83f30394016415d8a9605720acc159062a089c31c8159062a07e40048159159208fc62141f982b22b240fc8c4284bf1194989425d886608720acc15925c6089a129c81118bd06060c0820082b33174409815883b7111c8c341c98136413a0acc22702b207240ed824b866e18e20ffc44107ee437a0edcac90112416c0ed41c99a46056482d81e482b307240ff815918b907fe5648cb31a4607fc5f5837d10c2222442e887f10a203ec22d820b04a6089c1258c8108720a2c1fe82f3102e2e6c393834b0c5607942ba8cf9069a335c0bd83f5088a44aa125cd23039205f40f241c984960974113825f039209a44038d4284d3097411381db04bf0fdc56484670d8a022412f904d037a203c3188cc5192a099e7708261a2b60ff212fc80f175d0976113825b87ee4b1a12ac5ed14a1094e5648c5d0a6a31320ffc1ff1a4509464078088849b05ec10041c983923512125c1e71a45090e26d8776847f0ca462f4025804a09ca11ec02511f908ce149808083330cf40cc42318bb213ba095c43f0255089e39281e28447185c3cc872884430a2c18c82b4842b0c64145880c841b1e7c3d1806a840f066c0fbc165254d044625485d3022107be30f8dd283c707dc0f18ac903de0224691880b12b63512006c447001907fe0f2895b03cd07de0f181f703cd07ee4098d2483ef078c0fb81ee83f30c7460e41f792b607920f9cceb03862eba09dc727027507c619e841c83df2b240f181ef1a4607c40f9905b198507ce5ae824f19d20f7c2178bff08a203ec18e847d116a216c11a83471cca02220f8cd23101635120f7c1e303dd079e40981e683df204c62141e7901e34920f2c8091026349a0f1cc5d02b2077e4078c5e83b720240e44159901205620ecc80918c107264078d46837b203c60041a38f3244320ccc717213d05668498c6080ff18942ed8656802f4a5c815930702f617bc069807d002e10440ac807e8327217442f8817113a0b7202bc70900ad062e54b90a0830f0fd48a0417da1b61cdc3db888f00a6021c0bcc6eb0eed05ce6cb92ea82bb05d472241578816067a095c33d033d049604990f4815f1a840534025804a0574506402583b2203c012406996f2261c0344025804a04ac092895b264e424c86d8a6313961eac0574025825604940ec8a6d0e922a3c31681570f5602bc4ed8199004902be0ec862d092a12440574157824a1214536412ba3de04aa09bc0830fc61bac938802e82570494522909314a9049640981d882430fd43d2866682371f0c3dc802e822f0f5c23e410b8f8e0f92012c0250c3e082424a849109264b5a073c4c309da4a2a066c62b041e13b43208d4d095a182408281090a9e00b2012c02503b1019623286450242144a012c02500c9)))) (q (q (q (ReplayFast.packedGroup 6 0x26425c859911ee21944508ad117ae0eb45ee4099a1c2101c86d87370c8e14ac80790ef00b61bac451877c811b2fac66b86311cca33e48e3818a80bb00ec025805d039a023404c80d90b6e024c7d490e10e6e436c208840702fa1f5c3e787d3236e40dc982877681b32e6c5f58cf90c62066c850885d10a23644640833f02060e147d18cb30e6e436c8788faf05c23e8204cc34106fd0236025805d039a00ec849808c812706840ce8bdc811b023482d860f21c2436c22587ab01262d9c5eb809917b9024e2db819d15a20ac47d4885d10be214444e83c1078a174c66a408d97362fac66b8cf900f718c40a1405d9cca00ea01fc1a10f660bc201dc03b030a00fc0f082de806b01ec046810100ba072c01a840901b2024c04092d083c3012c2328441034e1574959815903c2202429a8aef15b6120458441e1888211943148a2514a221dc12040cb88b630a201fc03b030a00fc4048c48807f012c0ec85b70c5e00fc21183f303c2170440480cb0a6a0e8c1ca828d0dde0c940ce845710ba2c2449f8ad310c636ca0f0c423088211846c1819f034e0c54404853515722b6c584828d15ce082c21c87090a8a21741458d3710fe13ec15a403f8096076431788090542073401f81e0819714d456d403f8b6e11041a081a70916112c16483d706f606747d48b8b1f3e1f5c3ef87dd007e00047d58fb10d6a1a341b980ca854311840d381e0851b2ae45638ae6841b1f5c7d44185830a083416f423384121afa106c30703c314d419541858076012c0c2839904ee0794140843b1b22213c42d86d515a2100422d8709070232e418a8008830b012c4048185024a056407981e1087a4acc0e683bb1e8d07860ac81e11e8e067429a83a283c307343a983ed221e3d447a181e123f63c820c2c62f068208cc0c2843d07e610742088ead213e08344a84185978e183c146818510ba21441b68b80830b0de40c2428d8b6e0d0430783ed033e109c14682a1172a1c24377909f11ba000c3918bad0ba6261a150c19d06da213c42a885b11022b44200845b0586031c38490d505420ada161c15719490a860b1836f1a950a365c38c770932055c63742338682300c64b8bb10416031c46f884f10b6055c2418cc71a12116c145901706d233b20c4c799193100ee025803b03120b7a0f8c443042211ac1f4835325b240dc1c6917704c60a8402782328313107c0a4812b08ca05640f88809170216dc29a839515de047e0d082c28133068408f403b809618bc3268809051a0e4401d82810132112c22d8cb905224ca429a8afe813320240ce820b0b6e111c3078ad110ba217c432853511ce209c00e80df067e026484f8ead06ce1bf438a854511ba25b403585eb19ba1eac2f1879f1ffa056c958403b80960b3c095833d0b6e18bc29a839515721bbc0d08e2700061df43bf885f0e6a1c54413808700760fcc3cf81890fc61d1c584403b95722bbc18d930b0c52174c041854900750e4669381e3059f0cf4167428d851a0ccc004428d8c5e20241e4860f051a09dc1408cb9033a116c24c92a719ba059437783670f4a174c0bb91930fd50a36404862f025607341468bc685870f6c1c8428d825606740c2885d10a224fc5c0833d087e183c21d82c303e20fcc208841308960a32161c2c30797174c0bb4185a142061456843c98c5e349c5d88c030256342422b819b254e058c0b286ef19da34f41f983258f4a20a218fc31f06490f1e22590e08623389c63c410386621fb42388edd0522110c18892d3020602fc0199363141d0f160e183ad08aa2e221e0cccf03862e5a1dfd09315d90ef65d78d91192908ce1198e14813318a406f8447067e0262006c46b00190eee0d0819d17c90ee6220819e83d716dc0f543b1901e341a0a0c7350ef902666c2822d02ea026401a893b25b50266084809902810e1608483b084fb0d0444c404b9026012c005827d264a0b6a13ec27d00161d24404838482af0cdc231932902ae0de213ec04b0016202413e8c528017012c123800a876302640a2400b8096416c00582ec874f204c5aa43a390122ae2005c04b20b614d400543a1902609da1ccc8091026321a07ac64d10120e62005c0f500160072153c18f1e85002e07a826d0096118c07a8337083a2264025800b054d0e7e4048aee872b202457b43798e760ce4087830e81eb03d41bc428190260a021bcc04b06f24c94156427790122e8207ac04b08c60cd482b804b066a118c3a480f51012203c13b841d19e62edc31881630386213c42d90a11a1e0fb44018c9d254a1e2c6a087910d550db66e98d9118ed050e0cd845706d903d602592a9066a118c087873b267e050c0a2804501e90e0e1a08ba4861b202455741399012203c666404b80961d241c18809061a04e41c2430d870620241ca830c873b0a2c38480ae8733094464e4395870604e609c804a871314d4557438780d61dea1c2c80f1a750b3e0d38413256a0b3a1c1c04b0e920de418243819b22031c395436988721c246c880c7109e215486a88a911020da21bdcba5178d0de6025834106f20e0402542d58b960dea146c43b254e237c0ad80b7071e0a3416a438186820bea1bfc43d23110d161048857266904e62e5837b02720d12167c44101be0b3c4899342868b130c2e591d524f60d121bdc7c706f508f6462823c86f70fb436943798986) (ReplayFast.packedGroup 6 0x49c0ba8241248204fa057c211102602bc574839f101e0efa057c0af0422204c1e9825b0c9a0f8a057c211157e02bc1088813078a2c841f481e300f619340cc82511859078e32683e4815f0f1410880af101e256c57640af902608441e2864d015e2cf48498251168102be1088813078a0fa423983130c9a01ec1e983c903c60f54057825118e902be30980af07fa1bf442988e90ec60ecc2768e6f19c90fa632681b515d20f964ad83e384a2336a1eac80f17250f4e4ad83c4879f202467943c986420c6463a40fd8c92110446d80fd26e90f1610883c0850b19244d0883505090f064048c2e81ef1e8c05380f6877b1e8c05342118422160c1de41238df2048a1dec21112b62a8a1ddc80f16a50cb61458319221a095e3c8825680cb18ac8f080650455084640988090aba312201ec2110c920cb401e43b5863202ba1d9c1650fe64cba0f8c7a503e10ec64048ca4807b043401e40b1889202c21d4c0a31a5d0cb639a84ed065a01ac01b84b326e5095e6eb89b304ad02be14580ae87471eec938439187ea175c3d287d124f21f943f583570dca1f2a1c6d0c31a664c1a1c2c0e30e2e145c236438188a211ea058c2110fda11cc07b8963206602c48a44373869a115463590048297187c0a541bd86e606f21bdc78d03290a965af832d05490dde276862720fa43ec83641bd837a2af21bac0f907fd03fe23580fe837b4e3c615895b23de31145e1820b0672307c19f8c11037a30e21aed1ef078502c6058835c86e70d041d74371876a0dbe02d90da86db1b34017403f8c6600fa1b1c317183d0d86615834d18710d5622f81a50f6625341ba423f896a145210cc851047e0862170c88b2211046e0cd811a835f06bc04e82e08637028c1d942f1821200b20d7caab1a62104c0d481af00fa00cc96d42e19a6204340d481af006604f216cc35313190a3e05185dd222505be1238c0680c30fd4051806082bf05bc0bf802c804b10ec1a6815f0f2a0dc43cb881707520a3c012429385264b6a168cc83018e2e72021c64500850b26145836885871bac38a877e851b1e642b1423380d60b4210ace9b242608520dec44f07b20d343e281bc841b1c9459541cb816601ec0f9803b04660bc410681cb0b060b620e5c233036a072c31886650315072e4078bf6816707cc4ad82f1009600ec14682c90b6e18b403d81f305c20b0c1b0885f104e05f4059407b807601ec0e582339026203c68b41cb80f600ec0e588131731072e0f9895b00f608cc02581cd0c2607cc01d82c905c218b42db82c306aa0c6c1b0885d039621444098d7b1a210d86904836083971e9442e885103964cc4870815b22ad072e0e58fa886ab0c94951810308f233d218dc81319a50b864098be68593204c689407b85920c6c326804b00f6078c2db861103e600ec360828d05b208341ed81a105c10c6e0f985830c9a012c03d81e30b6e184401d82f105860c6c146836280f701ec2ae807b03e645240cb84670c964a7c308803b00961b04694814f189a16dc619835506c70b641ed82e182060b821aac9630682122c3eb8f8316ee058c613407b83e6119c01d807b083a0d044078c50841b203c680407b809600ec0f9807b0b6e184418d81a106aa203c1064355864a424c16c432587b6040a18dc03b18660bc68f781f285c3203c5d342d9901e3382081c1031ba501ee2338ba317e6203c3188d350682107403d8cdf0aea0d8c0b18739032e4a9c22d8cba8593160c0f942c3834206745ef407b99fe2e8c5f9807b19bd0a3684981f2846739940f9420da1262e9a0f9c03b03cf2024629403b902600ea0f0c3df085211f2059d0e10e6e436c32384070f56166425c80990a4e14ac87780b31d7106f6215844f07a900ee0de803b154506f60c2803b037a06d418241bd901e061401d860f009606f433781e10c5a16dc29a830701e60ddc5568ad915aa213c42980c71eca23a411985d3160d07861838158837b061401d841f03c1061601d8185037a2a8c4078bc5101e1104233804b18be16dc0ce92f9039a191c98c820d090d078629a8acc837b061401d81bd04de203c025803b030a06f40f3819d0c6216dc8f781cd03c23ea442e85d305b106f6146866f009606f42db862d0c1e07cc161884f10a623a42998b69179647bc38481cd17c608cc0d08bfb0ba63eda161c80f06a907ce0de858303e50a862ba851b2122163a0f9d1ef03e50a3602581bd0b6e22542c181f30a662da45ed811f17c507ce316853303c2217c44e8c3b0c8e4c643d587b1185907868508ad108b631520dec467037a07840f9880f077907ce427885b23de07ca0f0c1bd02b20cec44a841d03e6456c0f041f38c6242841d841e1901e07ca0c2c03b0609040e0b18b60812710f4959405d90122eda01dc03b12b60172046c43b0e120a2c1c0405d80960174046803b0126399408185351565024e0ac85b71cca07340498fa9030a2f5c5ee83db1f4a072e3eb90da830b16dc87090db08961eac56985350ba62be2081c05d011a012c0ac80930b6e07347d4803b21c2436c22587ab0fae1f4c5698535064a2be2046d09300750176025803b00ba023408185b70c5a02ac77d809321c2436c04c844b0f5612e42cc88f710ca2b445df41038156310a06cc8f50bd2165a046c04b00760174055808d1cca02ac04985b70c5a438486d844b0f56)) (q (ReplayFast.packedGroup 6 0x30ea116c6ef1f85087622f845b1971086e1a682b31c4d080639b866b11f6175c1b886eb268e1dda02ec05d18fe48ac638405d9b220174688816b19a505c605181448037175400d406380c605c410041f58e9e0fbc0fa4211869a11541a241f588d607d2101c24704b507d60d8820312ba02741ac81f4840f01142de40a182fe028410241fb87ea0a3a073c2130a96039a0f5c2611cad01e60bd8445041e0d4c234807907cd074e1fa817b2686430c580909905b2074c2ee824c83cb0c446404185a60e430c84c8b0103a505e62fb85ed0afd05de302938e827f0d7c01f905b027d05ce4098b1a827f04fc0b980b306be00fc211810a82eb204c1b34173827e0d7c01f817308460b7a0b9c4710e721c7c78d87bd006e0a640bc826882cf0d7c211803e827f0d7c01f813f20b60ab209fc43d25f904b62768e6e824b201461e410b90120e9a03ccc8900f103d61918c12809301247cb4067809249a202ec4370c26086a01fc03f05da160c02e403f80ba10f495980af00ba072c078801d01ea09cc2c183f3087a042c2438411007e1e9431391b712a205ca01fc1cb09ee00fc4048c3c807f116c568885f104e217449f88e70b6e18445d582b1007e1eac3da87af182a282437787e30f22019a085c5830601024631384ed02120414048823f005903d62c1830481cf1fb4323852e80bb204c0738aa3003a161c07880af1636116c4048b551df603d40e68b4500ba1e940d2885d02163ec43f98fad0e2a1c3c1b7410b90a21e943088b31087236a458a821b043a36440ad80b71696042c8eb40f5969a161c326875116363bec0ba8b4481cf2a8c00e80f1015e204c0598587177e116c0ce8ad110ba214407381250e2e096407a412588b60674059864d15a22174428862d0b0e1e9407a92a711be056c05b91d7271e042e25987a51df607340bb8fb10ad61fcc7d6870d00b63ff401b87330ffe10442038d970c0103d66d482771df607341e540e7977e039c22d80b301ea03541b340f595a2217442882b10f5635ec86d83a081cf2efc22d80b3208e056c620861100d72b4442f884d10ba239c15887ab03d64cbc1eb87910dde1f8a033c4390a8a4cbc2af87f502ce1a5425287030479017658d8e271689014640983ba803b0074028800b0b820562028c00b03bd00ae1bb852c80170074015805100ba13dc262800a80bb02bc07880670552424c02e806b01ce202456d40e7855218c4770885d10a2202409288df071101ae0339093055213dc00583f10b9e0b3498180f308b618c4105828b0a6a0c340638d91086e213c42d8239046e03e40cb810b072a22a41cd83a500d60a0c7b1406789ee002c1f885190616424c1ad880916d62ae45e683190739017615484f706b6002a028c01d005613dc028800a805700ac033801d01e2014428c82a900ba05841ad8809019b2ea43188b0504ce323a02ed09300a34c3c2338304805f203c02e402b803a012c03380cd00560d04981806d00d61bac389877e8057012c07880e70a8e189c98185c31f7600ac14b849f005e1fc402840e78e920c24025845b0e9209ac9788631101e202402e820702ca343c17592a6819b007407880cd02c2012a066c7490552012c22d863104da3b8407d80f510c20a2c18c888905e61c9c07340a98152080a033c01d015e019a036c77b0efa1b9401b406790121d245e3401d815e0334096801d1026344c03383f503ca01b45cd813f02fa320209fc0c70e12435404bc7910ccd01b61fa828f02b1019e0c28b4e803b04b406680f1015e204c09f804b0b9e019c1fa930326660a04166801d012e07ec13b845b07323644427806b10b62ad4036401d8a6a00720fdc33f05f504fe409804b0b9e019c16d412d819a04b40f280d58e6e436c44787b70dde0352096c1610199035601b877680cf4c0c3df806710821cbc1a4802f0dd61f82066c0f1015e203c0fd9303025a204c15681e30c620c4c20a87ed1082128c22590a3260633f468f80cd173e081c09f8b52819b0ab40f187bf019a03545a940cd855a0c4c3f68841214633f4393844b0906218444480cd05522bf418f8c8501f644220f1c81304dd04b602583f5055a04b4420413f87ea04b61de821081ab173c33a84450c560ae40bd822d01aa026c13d827e81e303c440981e281e304fc0788241025a4afc09c412d825a2024637412d901204e41d884c515ce387442c89490876184495d86ef0f221e8c3cf87f50dfa04b21d8c35b073f20245c7435b887a2762120c58301e304fc0578813101e20245e78cb7197204841208cb119660d6c5e783c70b6603c21adc197034a163c653424187ea019c10888410e5e0d22108c5cf10e5025e2e7809682eb0694078d1c715a502b63a280ad01e104fe09f8175027e204c64f413f827e20241089093184508462c18138827f02bc09f8813166d04fe09f824110263bec5e78211194e18c40cd848308ae2174428835b17124a9c6bd815b19621e94487435b979e3bec65384571b5232c49938cb3238e0ac20f1cc9f02eb203c651880921263292057c813015e05d41ad830703c50d6e057835b15ba05d4651864d04a10d6e0ba80af0272160c0ba80af0483204c0f14211966e00ec65741e3901e32da0bac95b015e05d42ae83b082eb02bc09fc81306b502be09f878d015d04fe05783070422204c16e4127806a) (ReplayFast.packedGroup 6 0x5463783fd109e216c713805d1959006e026802f0036009402f8e5710ba066449f802f10122e1c5d68223063200e4377813a804b06640178809004a07ac0158bfc804b00ac649401b805e01040cc88090866184c104804d005e005400d8bcd1cae116c42e885f10a224fc44e825d247e02dc05e80b900d231f40d28025069e1fd2034c01500d1006e1da86fd0035013e1f7804f0fd101f60e283ed04260f42034c5d707ee04ac02ec01b0e1a01649968136809b00bc025c015065500be017801f154500be01786c1036a007c00a864d00960134172805d04a2007c01781b50d82012c00a804d05ca2cb45bf807d1875013682d804b005e258c3d586c1036a1d2400f80150c9a056402e82510c5a01342db8c3b0106115403e81a107b60eb45c2837301b2227a026cb1916662cec0268b4880bb00544078aad154e01f457a404b805e007c00a8202805f022c32682510e92005401781590d8a007c8f78c3b0c5a191c98c87ab178a062c596403986fa03ec22d82e0805f00bc00a843f23120cbc172801f007222540488096807300bc326843f2312022c00f91ef007209445bf403981161934128801505ca007c01c802b00d22fea01cc32f002a0b94045801f00d201741be885d10a248ac62c402fa0b619340458251009600543a481590116007c30891ef007200bc5b4403980722e140588b8c807300e424c81eb1665012e045864d04a2416c00a874902b2022c00f8611086a47bc0598be316d22f2c0258bd2818f0a2c1a240b380d202cc058805d171902ce63d8c9119162e12058c37d10ba116c105823718d5022e4078015003e2b3203dc20b04350136219820907fa0a2c3fd401fa126007a025c28b0421007e82d80150e6e05f476a4015802a01341824015803e131409f804d0782007c13e8653003e0d0424583d7002a131402592f1009a010417681c310a62134427885b02c6184408181ed010a05140a380f901a20374045830103360492035c80918f90056026801503b1013600a801f0e92077c849801f9546007c16f403f84120b2200fc813264e310c00ac01f002a0c12017cb1f00fa2f8a00ad05b00f601ac01f801f002a203c1e74015803e005403d802f0c2601ac1358139009a1264183827880f747bc03d806b007e007c050c80f185901ee035801f002a01ec04bc097101e32aa04bc80f010501ee03d806b003e0054048c80f16fe184c59684991789020e59d8b8d00fb16dc08f406b901e01ac00f830480f70c1c026406b809a007c00a8b7f08ce4c3c00f8c2d00d200ac62c40398c262cec65580f10b6e00e2030c5b30b5101765e98cab01e2322c65f4051881248ba026caa3003f007c2628167003e055c02e8051009a005418080410c260f0495184992059017e4048b6a80bb007c262804d05d9016e4048b3480a30c1c00f404da126007a020c809170100ae2d9802a803f193400f938e8077389c0d2820b0852009c1ec834d0325007e00f803b002a204c06a807b162a010482d8b36808304fc59e8b4b0416116c164817d166100ee06a8015003e01ec4ad817280730684192402b8a8a0a3200fc0d502fa00ec09085d700561fb43168343009a11443238737111e007c10080f90212041411c803910b6010445a86ef0a3e028c2758ead0ada0c5408b8666809b00ec09080bb0bae00ac3f686470e6e436c447801f04021eac08481050072010428f86ef014613ac2b6866707ae30948748c308083403c2938083237900ee0be88130056005437780a30bba13ac51e803b07ea0b3405084b680772dd46128c3f0b0e0d7c02e884f10b6389c0f292a519ed00ae82d817d002a00ac026815b23de0054308803b03060d0c020881316ce2f9c5e78bdd17920824063834d08aa0a2c42b821e8077005401d804107ea204c5b38be71792025c3c5404d802a00ac03091ef06860104560881316ce2f9c5e78bdd17920824063834d08aa1c2493a404190262f5a01dc81316ce2f9c5f492a5179100ae057805f06be02c200ac64d002a00ec07092f1032a010402d802a8083010400a803b25e201443268195012200fc2c3804d03c6203c3088813196e336c68f81690f32032a026d1490d8216744bf90f880770054020880f0076072c5ac403b80762cb2020c015060a1b1455180159026005404880b3007e039c97882dd070a0e6408585b70c5a161c026807d050207540ce8ad110ba010437e893f03aa082c404861119721ca4635836b06ca2e2a026c015012202cc01f80e725e20b7408581750c2205a4026828103aa01aa073c0b3002a038e0f982ec8167131416f801581aa204c00a80ab01662c8a04cc5ed0455005639b90e10132101c11480a3098e1bbc11680151e8a1dda048d05b0b160ab419c800880fb19f4203859d01c2049a02dc64701c6189c5af80e718e61c44048805b22d61d0c05382a50836439a02fc33f00be40cc8a4810702021c540d4807d0066099209ec13d02da033c178421d8a9e0ba2109d1ab0509062630b818881cf189c07341d588a20872005c5870015019622080648167075405941cb83aa072a102c0f1194100fe1af803e803b0d7c00e41f383aa07ca01dc4f70075033e067829280f7075403d419388aa064a011c2130045032634d80c88057191c276862701ce0244015406988ce0fdc2eb8068815302a41024237869a))) (q (q (ReplayFast.packedGroup 6 0x42410e802c814f110c0c380a706ae0fd49af411182220aac078417b8c6a06740fb400b801642da0bcc00b049105de005836082eb002c1b14173801606f20b7c00b041905b600582d082cf002c1a3416180160f0a0aec00b1279055e00591b082a7002c80d414d80163a0209fc00b26dd04ee0058b1c8273002c5e8413780162c3a093c00b15f5049600588148247002c654411f8016334208bc00b19f504560058d0c8223002c5fc410b80162d6a083c00b1a0504160058d1c8207002c691410180162fd207bc00b17c103c60058bd881df002c5f640e780162ada071c00b16a103860058d1481bb002c59f40d98016338a068c00b19b103360058cf08197002c5a340bd80162c5a05cc00b190502de0058b2a816b002c62e40b380163042058c00b173902be0058b90815b002c62b40a180162df204dc00b189d025e0058c628123002c65a408b801634aa044c00b180d021e0058d388107002c588407f8016332a039c00b193500ee02d8811001601fc9718083010e2ecc6a18cef180a00ec8f78d0a8077002c31a8451034a0aac01d8d4f254e34fc66487ab02b6175c238924b100201cc0bc4087801601fc97181bd1d61020e3c6807fa5c6445203cc00b242d001e0058079002a05644088b0f264e001a03cc07f002a01e40ac407f801600540ac8153271d01f6005937a80f701ec005882080f7002c57d8ad7062e2b8a03cc6250b91016600580fb22f9005600a80591de6018600a824700c2016498390c321322c041fa801500f205ec2c38185040e4d5a030c00b00b24c74127800b00b24c7457d80070016016498e801515f618140304059a572002c00a805900f607fc66c905b242d01ee005805901122baa02cc015262a002c00a805b00b2202c03d807d00fe416c0b7407fa0b6002c686814d193501f6005807b011205dc00a407b8016016c405801520b62c4202cc00b002a016c405881100b2022402ed2e9271d01660058b0f25d22c4200ad2b90016016400a820515c6005e005824e802b016400b800b0d8a007400a824f00f500760058c2a802f007402e83f52186005c03f89e50106095c03e40838016430c68a832d190501fe1fa8017206611cc14d80f707190176005801d00b2336490b800b0cb22baa00ec00b00ba016403f80830016016402e807f049e016402e807f07ea05ec2c3801d030a3bb200ec00b15f6204400e8b0e80ff002c5758bd919b210bc1e1804e80bb4be4005805900ba01fc041c24f13c901fe222817b07de0d4c4b5820f1e064c1c86180ac80bb002c66c880b23de33c202cc05d00b21894077407d863a202c0058d39136e326a02cc05900ba097c034c95b271d0166034805880f7002c15f405da56e0174036c00b178501ae005902e80d3002c026806190222c3a02ed2b900160174034917d00ba0184034804d001647bc86d8705195101a602e911500ba018421a804f08ee0d7c005835c80c34ae40058061000e0172030c00b00ba01fc571881100c22c3a031c20b086a0d341598e9680c3002c10591ef21b62bcc3d581a507b20dcc0be8ad680bb4adc005805b088218e436292b3062a00945e180410096002c07d805d1871017e0058c3880bb116c1058435034a0d343d98e9704762174430885f102e222444e82e70229016e0058c4480b3002c044800b15f62c3c362875c809f0c742278e8d1cad013600580888097002c60f404180162b2a01bc00b075d00960058c64803f175c1f781b10302018a00ed0e10822436c1fa888f0f6e098c043401b82fa416c00d400b80162a8c00f800b05bd006e39b90db111e44743db80368017002c18285830016006c050400ba126006c0268423015e0c04026813f0016005695f835a8017005419e812b009a006c21e813f07e2437c00590931d5a02d495d879f23d50056025801b009a10f409f83f121be03c41be801d0016424c1c8804110be209c05a87ab002a01ac0d2896d1012324a00ac04d002a012c09f9093003610f41f890df01e2010495d87a30bba1bbc05a804f004a1fc402c87770c0e048a020c04b0036013421e8015027e0fc486f80f1001600741179093053a07ac0e980408097424c025404da126006c1e0402f87be22ec41592e703c1006e00d802f0609006e01782df005e0134071801b066e118c39d8489113201b420586771ae10136125801a80571bbc08884a90ba60574271807501364294151924e8037006c015403986ea4cea015c02f05bd006e026801b005e14d40f34025802a20241be885d10a247f4066401b805e006c01282fe8037405400d4025803603f40178015004a05640158809182900ae404828b009a0c64218802f178e082c22d837d01f62174635834d187a11841f687c705dd0096404802f182a00bc21a828b004a2f1c61e845b00f5009697c801b80b6006c00a802b02b20b940268039101210cc0178c1500fa0092015c02b00b700bc020402b807201340cc8809005600bc60a802f076a1bf40968baa804b08241fe828b109e208c61e401b809a005400d802505ca00e40178041005e016c427885b06fa0c0202dc613005e4cd40e1805a804b009401cc02f05fd00960178041005e184c012849905d9009601783008037005400d816102b1006e017801b073e00bc00d8199004a0bdc030879125750096017801b05f20fdc02688090bae) (ReplayFast.packedGroup 6 0x56c09780250f660dcc1fb90ba8023004c022862b23c202dc1a080450016006c1af833700560644008815102b60cf422080130c56003c049805508fe413c46d81c921f201b407d8f251b863d9c011830303ba1c3429d8f6f04864042049c0450016006c007834107b601b4056805f08b6185c3cc8c2905aa056202ac06d01f63db2015c0450056004a022c01b086a003c19e80a1016602dc02a82090c3e0a2c70e884f10a6208c474805f008a02b43cc8c9905aa02d2022c31501420cf405980c10c3e003c14580450dfa04b40094077a03248040c740558142058c05b401b8682037c00e4013867a006c04d80130e4a003c05980550ba61bbc18a89b70f221fac4ad83ed027e027c14580cb01410156392800f00260cf404d801b142e0d0407983150aba01544db87912576023c1534055867a02ca009d0930036026c19e8013001e0284059806d004a18749ac93348027015419e801b068203cc9708f41067a026c00d8a17068203cc19b801307c2035462592e302de06347a1807703ae024c0e68f4681ab0d0419e809b0036285c0798f2080ab0cf404d801b142e0cdc1a0808501aa0154971928880ab0cf400d809b142e021402a80d5862a003c05080b301aa01b202ac65d00aa135c868401ba56e003c04d833d003602cc84982150049006e95b801a81371c9404d40d5886e03ec09988451086177c33c408d80b603bc05b4019806e03b406a808d062a00dc1a0801901ae03ac07680bd006e256c0b7805b02a603be05a838100d903b601b8341271d03ae01b834102e60ce4150938e81d31e141b640e7988e2b0c1908c1881cb0354080402f885200ba031c45700c5001e23b8006819708241b440af81ee013c065409d813a02ba05ed327017903760ba80b2817b312c01b40a7809a0102046c019062a05cc0fd8037067202cc025809b011a028201bc097006e1d3455e4037814e1d3405e837f006d02f6053874d009a01042c18172812b025405b40af81960f6406e409580b60f7c00e408f80f202f406e816b021501e60bc808f015d013e0278059a0b64452027c477029a013c1ef8429023a11440f08381116a056442d932700f201fc02c880480f304741ef84290702056422881e1116a216c07d811b1d3608d408a81970f8e37f2027c477002e02541028079085e03ec00b8451023a013c23e8159116a4c9c42d8805019901e600b83dd023e399403c4075814a01d427140df802e010206cc16d01c1035e2178439017102c605880d1085a02ba058c429086602c205dc07f017601ca069c0ef01a202c46458104817f115c10588a9051209c205dc2090852030410c40a982c603047bf90191e9d029e403802481470fb419a848a813f005c00e409d87ba0f7c08f40998132024422e808a8133114c227807e812b081418e80d0811f059406c4089863202ca041c80b00fd01f603e80b880d710cc104828b018222a4427904880cb0b0c1194061860e1d341bd4019867e018400c833b153a03b2016d25d07261a9c016401980c200640b7806b00ca0cfc198833b062a4b342e385d1011e020c5ba8bbf18820224621408387ba020a047cb73186a30dc5de80898d9205ea041c083085a25f41c0825281072dec5b2842f070101ae3c6833f067606542ec80658cba018619f833b1579006600c865d0bb6006202ac5f123c5011e050801b801601b2007c04b066e00dc00d800e808b10dc97982b480370cdc1f980368017025400d8041070611945558ff90036002c04a8307029204dc40387490105006e00d809508820134977804a8037025400d8ba5067a013200dc01b012a02ca021c047008a4d0a00dc55d06320a2c00580650c8a027c04a809b015a068c00e400b860e056400a92f908b234140058055088203f4324887700860892005d2f9060e056400a84650882002c4bf80e501320912005c30702b2005497c809508b2341402084410036053c021800b0131006e00d934280ab4be41838159002a1194220897f11b6477c12a8244808711949ba808f0489006e08e80d308ca03940218159002a47840e085ed01024a7c0e7801b057a2e9200dc4650882083c00d9375048a055404784250be6478200dc465088217b42fd830323c1002e23292af03f10006095811d001603ac06b80e90162000400d81590f8e170c0df91a8803704ac08e80e3002e034400580eb016207bc427885b01d2035c00d808b0daa03bc2358081220d002e09588bd0002405405840018256005c06880e303de214c474884f10b6058c10b811d020a063c0c481590f921f1c99e800b0116000474d87f901221cec7c44033825602ec04581270f82040c0308033204602c421d80ef100a2174428876d11be46d4070403381f24cec07780fb01220a4423483331615002e077813b00d603c440580890c0a0e1409c800b01ce0c740a54031816e0674036402d80aa12da00cc0df013a04f4018803b088604f40d780a301be00b40678145028e043c08480db015200cc0af80bf144207f41c7838b03560064160842508ea191c3e780a70ff904f619f80df15790276016831b036600b406781b7037209ec0d6809d027a05cc0bf9356827b033c13d809d01b6051a06fc33b091600b6016818107ea0fdc01d803183b600c406f8447027a0892016c02d03030fd40b9402d814605140a380db019e)) (q (ReplayFast.packedGroup 6 0x4c00392b50011001e00586f700020104009800704e60fcc20e87230cda1aa41a5400780020104262816f00161dbc37b80050006004c00387230d4a122c1eb85cb0fc21eac036805f0166012c00e820b03360dca003c001008213140b782cf000d002e0008041098a05bc005800700020104009877f0dd6069c208848b05fa1f6c14a8386801700042e080408013000402092f1098a02dc003c0a1000601b402f8025001a0072002c00100820de4000804101460172001c00100820c1c011938e8003013400080030dfe0014001824700a900160268001001e18e40024003809a0004007863900da013400180a1000205bc003811d001e10fc244844b013e07bc427885b15a20bec11340078006028400b816f013e10cc0268001001e001402a846303de213c44c800900da017c0bb80be800b000c0b78017013e02840268001001e047405480b280070134000800f0c72000408e8003000e010c00240078006013400082e3001e004479782fb00a90016052806f00e2172c7724003809a000408e800f001622640088167039a3ca47d18043014a01bc015400180b64e3c0268e65009a256c00b8161017a047400080a1000e01a2000c04d023a02f40ac8003085e000400b816108fa22d442d801b000a389c45b885123720392002c04d023a02f40ac80f7015e18d472580f9040100060008451089e11340028ae125d203da000c15d0002055a008c11d0e4a0044005801f023a005401083b90399008601081311f450086392811d003e00540ac800b0061007e2e5811d0e4a029c042828680230044053400d8c6e050a002c139024600068f7804900020014123800d00fa0c5c041400d848e00340028001005e007c0208035014201f4405807f00ae021a00fc005003e05bc1238099004202840a5809e801b01148d5800100fa00340208099000a007c06f80291aa222dc03d880b00b2009a014c80b009d0036022803d005d00160008045005e154c1cb8021001a034406f8247013200f405c80910516028430f820901ae036407092490e12213c42a90d5115222043c182b70d3603243cd800506a224ba006c001008a00bc00f80e3014207bc42a8881001a091c01e809101420d7c06b80b90082030411086fd005100360508001017203841238099007e0242000c045005e0e8c00080410026003402986e50281003600080410026003406d82d3021a019a006c001008200340678080801b00040e880408003000400f804502de00bc235864905ea003404c80a100c6027c122933107be065c4298851109a22dc0f4813103c1000601781f1003e011423580e300020384324800d204a028403181130186091407f81bb0dde174c25883b709d648647a1401f803e00bc2eb81f5008a4454019401f803e00bc2eb81f501be0aec00a80b1014201041f78039018201f201cc099008e06c4235861f11be213c44280611016024405c8039018d018646f8851116e2154440861f01320334045807f00e611f41fd80c6803f007c017405981760332027c16f07be0332022c09700c2029a017c03700ca006c0078898804f0084050401b80b644544ad8019017a056400d802f002a01048f7804501be0284758831520b6013c08880270039013e08f810701ee048c508922a808b037c022402f9d620c5400d802f00b5006e2338011083a11dc3fb874d2312110431c808f031e1bbc00d8f84805f256c00c80df017a0564020816f009e2f0407886170f3232640b4802f11d9006600c817d0026436c870807525be104420387d50f9a254200cc0190077004c02c40199cca00ec055801912b602f4034c1cd02ce0fe47d2403b817a256c01d816f23de059c0e68068807702f4262803a80eb004c9164069831e01e47b94021804200dc005806880c7018c050406b81ba016a032c96f0081018e0b1809e8053174c03b802880b33ab40b885250751012601b802d8022226200cc09d0032038a011c95b006d006e370812511fe246a00cc09d022e0f6c068400987b6017a001c093062a000c0a9806b0112018a001c0030126047418a863b0bb2002400d82910232008c3a08019098639b414f827505ae49ec8638ee48033024c08e80188047047404983150006002400d8291023217641878023218e00b400cc159039a0062016c5d90c76130c04d81348047024c08e91270596056400cd0ad00b2188400c8e7b02dd000e049811d062a05340118abb0c761764377800325c23fec84f806507f21e7c2218357005a13ac024807481371ee42618275053e1d048074093a5c6011a035c11d008e01aa001c6ef1d5a08c43f482c3000603a2044c3ab025203147b6406b81be0fe2031c1311e6101661638bbe80ab02240254047a622053402c805a802b00540ac404581a6045a015c1291ecd008e08e82c501cd006e00d83270652303200dc0f5188d0066620832918b1004e392801880230d0400880410cba0d0400885d90081004600793410025003e00883f7001e0cf4011806d01f602cc1458011062a006c23083eb262610240508bb52069006e007833d0036008c03680fb08b6082c059828b06be017c0bb806318d602d442e80bd1d360092011c00f067a02cc1458011003610d41af8341062a08bc6c99023008e056402f81770412187c0608455104601ac63582af109e02b4443889b043e) (q (ReplayFast.packedGroup 2 0x2f4150812102a6035c04640098012001c9c74009800e000406b800500d6010405e803b000e000c04a808c800f424c000804100263ab43938007005a00241eb83f3000601b402f802502ee0d5405a400980024bdc0204007800a00040208013000e11840cf83ed0f8e102402883cd038e40f2003c0010082) (ReplayFast.packedGroup 1 0x30cba0002001c5d9000300dc000800702fa4e3a000c007271e0024003800500d6000402080030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30186 : (runProg 6 (evenMask 217) (s30186,get4 s30186 0) p30186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h40 h62 h64 h80 h84 h100 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3260 u128 128),Z7515,(R u1 Z3 1)⟩,⟨(R Z614 u80 80),(R (R Z4295 u20 20) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1474 29),Z5299,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6200,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u84 84),Z4619,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1643,Z5458,Z1643,Z1643⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3737,Z328,Z328⟩,⟨Z1183,Z4870,Z1183,Z1183⟩,⟨(R u40 Z1937 40),Z5676,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2742 62),Z6636,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,⟨Z1348,(R (R Z5087 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2186,Z6024,Z2186,Z2186⟩,⟨(R u49 Z2895 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z714,Z4376,Z714,Z714⟩,⟨(R u93 Z1497 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6260,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3579,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1102,Z4719,Z1102,Z1102⟩,⟨(R Z1733 u36 36),Z5516,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2551 113),Z6456,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z356,Z3811,Z356,Z356⟩,⟨Z1211,(R (R Z4939 u20 20) u84 84),Z1211,Z1211⟩,⟨(R u103 Z2020 103),Z5737,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2784 u126 126),(R (R Z6716 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨Z2225,Z6064,Z2225,Z2225⟩,⟨(R u124 Z2986 124),(R (R Z7294 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4467,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z261,Z3633,Z261,Z261⟩,⟨Z1127,(R (R Z4787 u20 20) u84 84),Z1127,Z1127⟩,⟨(R Z1789 u36 36),Z5571,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2590 49),Z6506,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z402 u104 104),Z3875,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1247,Z4987,Z1247,Z1247⟩,⟨(R u40 (R (R Z2055 u36 36) u39 39) 40),Z5849,(R u40 (R (R Z2055 u36 36) u39 39) 40),(R u40 (R (R Z2055 u36 36) u39 39) 40)⟩,⟨(R u103 Z2829 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z555,(R (R Z4190 u20 20) u84 84),Z555,Z555⟩,⟨Z1401,(R (R Z5201 u20 20) u84 84),Z1401,Z1401⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6110 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u124 Z3032 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z4530,Z926,Z926⟩,⟨(R u93 Z1580 93),(R (R Z5407 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z288,Z3691,Z288,Z288⟩,⟨Z1155,Z4817,Z1155,Z1155⟩,⟨(R u100 Z1864 100),Z5621,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z6558,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z466,Z4007,Z466,Z466⟩,⟨Z1309,Z5050,Z1309,Z1309⟩,⟨Z2158,Z5984,Z2158,Z2158⟩,⟨Z2853,Z6953,Z2853,Z2853⟩⟩,⟨⟨Z579,(R (R Z4253 u20 20) u84 84),Z579,Z579⟩,⟨(R (R Z1437 u20 20) u60 60),Z5253,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7451 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u62 Z3267 62) 64),Z7546,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4309 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5309,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6216,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z152,Z3540,Z152,Z152⟩,⟨Z1042,Z4670,Z1042,Z1042⟩,⟨(R (R Z1656 u80 80) u128 128),Z5474,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2522,Z6422,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z333 103),Z3756,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1193,Z4888,Z1193,Z1193⟩,⟨Z1957,Z5697,Z1957,Z1957⟩,⟨(R u62 Z2754 62),Z6648,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z504,Z4095,Z504,Z504⟩,⟨Z1353,Z5104,Z1353,Z1353⟩,⟨Z2191,Z6038,Z2191,Z2191⟩,⟨(R u113 Z2928 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z4419,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6286,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z4750,Z1111,Z1111⟩,⟨(R u100 Z1749 100),Z5527,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2555 113),Z6470,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u40 Z363 40),Z3823,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1221,(R (R Z4946 u20 20) u84 84),Z1221,Z1221⟩,⟨(R (R u103 Z2025 103) u104 104),Z5743,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2802,(R (R Z6764 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z539,Z4146,Z539,Z539⟩,⟨Z1381,Z5164,Z1381,Z1381⟩,⟨Z2237,Z6076,Z2237,Z2237⟩,⟨(R Z2997 u126 126),(R (R Z7300 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3408,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,Z4487,Z776,Z776⟩,⟨(R Z1552 u126 126),(R (R Z5372 u20 20) u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6321 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z269,Z3642,Z269,Z269⟩,⟨Z1135,(R (R Z4793 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u100 Z1800 100),Z5577,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2604 113),Z6518,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R Z1253 u84 84),Z4998,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2115 109),Z5865,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2833 103),Z6918,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z559,Z4210,Z559,Z559⟩,⟨Z1406,Z5211,Z1406,Z1406⟩,⟨Z2275,Z6120,Z2275,Z2275⟩,⟨Z3044,(R (R Z7406 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4536,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),Z5420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2499 49),Z6362,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨Z1165,Z4827,Z1165,Z1165⟩,⟨(R (R u100 Z1869 100) u104 104),Z5638,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6574,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z475,Z4031,Z475,Z475⟩,⟨Z1316,Z5069,Z1316,Z1316⟩,⟨Z2162,Z5992,Z2162,Z2162⟩,⟨(R u64 Z2858 64),(R (R Z7068 u16 16) u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4262 u20 20) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1443 124),Z5261,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2308 45),Z6170,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7469 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u62 Z3279 62) 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6228,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3547,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u93 Z1070 93),Z4691,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5490,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6432,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1198,Z4897,Z1198,Z1198⟩,⟨Z1970,Z5718,Z1970,Z1970⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,⟨Z1357,Z5122,Z1357,Z1357⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z741,Z4427,Z741,Z741⟩,⟨(R u29 Z1505 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,(R (R Z4768 u20 20) u84 84),Z1117,Z1117⟩,⟨(R u100 Z1753 100),Z5535,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2575,Z6478,Z2575,Z2575⟩⟩,⟨⟨(R u40 Z372 40),Z3843,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1230,Z4955,Z1230,Z1230⟩,⟨(R u103 Z2029 103),Z5798,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2816 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z544,Z4166,Z544,Z544⟩,⟨Z1385,Z5182,Z1385,Z1385⟩,⟨Z2242,Z6084,Z2242,Z2242⟩,⟨Z3017,(R (R Z7304 u16 16) u80 80),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5386 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 (R u40 Z2443 40) 64),(R (R Z6328 u16 16) u80 80),(R u64 (R u40 Z2443 40) 64),(R u64 (R u40 Z2443 40) 64)⟩⟩,⟨⟨Z277,Z3649,Z277,Z277⟩,⟨Z1143,Z4799,Z1143,Z1143⟩,⟨(R u100 Z1847 100),Z5593,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2614 113),Z6536,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3890,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1278,Z5007,Z1278,Z1278⟩,⟨Z2133,Z5962,Z2133,Z2133⟩,⟨(R u40 Z2843 40),(R (R Z6935 u16 16) u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z563,Z4227,Z563,Z563⟩,⟨Z1410,Z5230,Z1410,Z1410⟩,⟨(R u124 Z2280 124),Z6132,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3082 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z4550,Z936,Z936⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z6378,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3718,Z296,Z296⟩,⟨Z1170,Z4840,Z1170,Z1170⟩,⟨(R u109 Z1906 109),Z5646,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6584,Z2681,Z2681⟩⟩,⟨⟨Z489,Z4047,Z489,Z489⟩,⟨Z1323,(R (R Z5075 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2176,Z6006,Z2176,Z2176⟩,⟨Z2870,(R (R Z7080 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z594,(R (R Z4278 u20 20) u84 84),Z594,Z594⟩,⟨Z1451,Z5267,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6178,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7481 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z4351,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6244,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3572,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u93 Z1083 93),Z4706,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6440,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3795,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1204,Z4917,Z1204,Z1204⟩,⟨(R Z1974 u104 104),Z5724,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,Z6690,Z2779,Z2779⟩⟩,⟨⟨Z515,Z4119,Z515,Z515⟩,⟨Z1362,Z5139,Z1362,Z1362⟩,⟨Z2214,Z6056,Z2214,Z2214⟩,⟨(R u62 Z2965 62),Z7212,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),Z4451,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5358 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z249,Z3616,Z249,Z249⟩,⟨Z1121,Z4783,Z1121,Z1121⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6494,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z385,Z3866,Z385,Z385⟩,⟨Z1237,Z4974,Z1237,Z1237⟩,⟨(R u40 Z2050 40),Z5810,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2822,(R (R Z6788 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z548,Z4174,Z548,Z548⟩,⟨Z1394,(R (R Z5193 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2255,Z6092,Z2255,Z2255⟩,⟨(R u124 Z3028 124),Z7383,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨Z883,Z4518,Z883,Z883⟩,⟨(R u29 Z1566 29),(R (R Z5399 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6336 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z284,Z3675,Z284,Z284⟩,⟨Z1147,Z4809,Z1147,Z1147⟩,⟨(R u100 Z1854 100),Z5603,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2628,Z6550,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3991,Z455,Z455⟩,⟨(R u93 Z1292 93),Z5025,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R (R Z5972 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u64 (R u40 Z2848 40) 64),(R (R Z6944 u16 16) u80 80),(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩,⟨⟨Z569,Z4236,Z569,Z569⟩,⟨Z1414,Z5242,Z1414,Z1414⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6144,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3092 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u20 20),Z4603,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u64 Z1613 64),Z5443,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1178,Z4852,Z1178,Z1178⟩,⟨(R u40 Z1925 40),Z5657,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z496,(R (R Z4058 u20 20) u84 84),Z496,Z496⟩,⟨Z1335,(R (R Z5081 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2182,Z6016,Z2182,Z2182⟩,⟨(R Z2889 u104 104),Z7185,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z606,(R (R Z4290 u20 20) u84 84),Z606,Z606⟩,⟨(R Z1460 u84 84),Z5293,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),Z6190,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),Z7491,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3261 u128 128),Z7516,(R u1 Z4 1)⟩,⟨(R Z616 u80 80),(R (R Z4296 u20 20) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),Z5302,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6206,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z139,Z3533,Z139,Z139⟩,⟨(R Z985 u84 84),Z4651,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1653 u80 80),Z5459,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3738,Z329,Z329⟩,⟨Z1184,Z4872,Z1184,Z1184⟩,⟨(R u40 Z1940 40),Z5688,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u62 Z2743 62),Z6638,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z501,Z4079,Z501,Z501⟩,⟨Z1349,Z5097,Z1349,Z1349⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨(R u49 Z2902 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z715,Z4378,Z715,Z715⟩,⟨(R u93 Z1498 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6276,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3581,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1106,Z4720,Z1106,Z1106⟩,⟨(R Z1734 u36 36),Z5517,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2552 113),Z6458,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3813,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1215,(R (R Z4941 u20 20) u84 84),Z1215,Z1215⟩,⟨(R u103 Z2021 103),Z5738,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2785 u126 126),Z6729,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z524,Z4138,Z524,Z524⟩,⟨Z1370,Z5159,Z1370,Z1370⟩,⟨Z2229,Z6066,Z2229,Z2229⟩,⟨(R u124 Z2987 124),(R (R Z7295 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z4470,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z262,Z3635,Z262,Z262⟩,⟨Z1132,(R (R Z4788 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5572,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u49 Z2591 49),Z6508,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3876,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R Z1248 u84 84),Z4990,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z5853,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u103 Z2830 103),(R (R Z6902 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z556,Z4195,Z556,Z556⟩,⟨Z1402,(R (R Z5203 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u124 Z2271 124),(R (R Z6112 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3033 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,Z4531,Z927,Z927⟩,⟨(R u93 Z1581 93),(R (R Z5408 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6350,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z289,Z3694,Z289,Z289⟩,⟨Z1158,Z4821,Z1158,Z1158⟩,⟨(R (R u100 Z1865 100) u104 104),Z5633,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),Z6560,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z471,Z4013,Z471,Z471⟩,⟨Z1310,Z5053,Z1310,Z1310⟩,⟨Z2159,Z5986,Z2159,Z2159⟩,⟨(R u64 (R u40 Z2854 40) 64),Z6960,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩⟩,⟨⟨Z580,(R (R Z4254 u20 20) u84 84),Z580,Z580⟩,⟨(R (R Z1439 u20 20) u60 60),Z5254,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z6156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7454 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u62 Z3268 62) 64),Z7553,(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4310 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6218,Z2329,Z2329⟩⟩,⟨⟨(R Z162 u20 20),Z3542,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1044 29),Z4671,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5476,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),Z6424,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨Z1195,Z4890,Z1195,Z1195⟩,⟨Z1967,Z5698,Z1967,Z1967⟩,⟨Z2757,Z6656,Z2757,Z2757⟩⟩,⟨⟨Z506,Z4099,Z506,Z506⟩,⟨Z1354,Z5110,Z1354,Z1354⟩,⟨Z2197,Z6040,Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4422,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1113,(R (R Z4752 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u100 Z1750 100),Z5528,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2556 113),Z6472,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z3824,Z365,Z365⟩,⟨(R Z1224 u20 20),(R (R Z4947 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5746,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2805,(R (R Z6779 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,⟨Z1382,Z5173,Z1382,Z1382⟩,⟨Z2238,Z6078,Z2238,Z2238⟩,⟨Z2999,(R (R Z7301 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3422,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4488,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5383 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z270,Z3644,Z270,Z270⟩,⟨Z1137,(R (R Z4794 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u103 Z1808 103),Z5580,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),Z6520,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5954,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,(R (R Z6932 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z560,Z4211,Z560,Z560⟩,⟨Z1407,Z5218,Z1407,Z1407⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6122,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3051,(R (R Z7407 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),Z4538,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),Z5426,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6366,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z293,Z3712,Z293,Z293⟩,⟨Z1166,Z4833,Z1166,Z1166⟩,⟨(R (R u100 Z1870 100) u104 104),Z5639,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u124 Z2665 124),Z6576,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,⟨Z1317,Z5072,Z1317,Z1317⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨(R u40 Z2859 40),(R (R Z7070 u16 16) u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4266 u20 20) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1445,Z5262,Z1445,Z1445⟩,⟨(R (R u45 Z2312 45) u61 61),Z6172,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7472 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u62 Z3280 62) 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4327,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3553,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u93 Z1076 93),Z4694,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5493,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6434,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3774,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1199,Z4900,Z1199,Z1199⟩,⟨(R Z1971 u104 104),Z5719,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,Z6668,Z2772,Z2772⟩⟩,⟨⟨Z510,Z4107,Z510,Z510⟩,⟨Z1358,Z5123,Z1358,Z1358⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨(R u62 Z2952 62),Z7208,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z742,Z4434,Z742,Z742⟩,⟨(R u29 Z1506 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R (R Z6301 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1118,Z4773,Z1118,Z1118⟩,⟨Z1755,Z5536,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6480,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3847,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1231,Z4962,Z1231,Z1231⟩,⟨(R u40 Z2044 40),Z5802,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2818,(R (R Z6783 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z545,Z4170,Z545,Z545⟩,⟨Z1386,Z5183,Z1386,Z1386⟩,⟨Z2243,Z6086,Z2243,Z2243⟩,⟨Z3018,(R (R Z7305 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4495,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5389 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 (R u40 Z2452 40) 64),(R (R Z6330 u16 16) u80 80),(R u64 (R u40 Z2452 40) 64),(R u64 (R u40 Z2452 40) 64)⟩⟩,⟨⟨Z281,Z3651,Z281,Z281⟩,⟨Z1144,Z4802,Z1144,Z1144⟩,⟨(R u100 Z1848 100),Z5599,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2615 113),Z6542,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3986 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5008,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨Z2844,(R (R Z6940 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z564,Z4231,Z564,Z564⟩,⟨Z1411,Z5231,Z1411,Z1411⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6134,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u124 Z3086 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z953,Z4551,Z953,Z953⟩,⟨(R u93 Z1595 93),Z5436,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z297,Z3719,Z297,Z297⟩,⟨Z1172,Z4844,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5649,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),Z6586,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,⟨Z1327,(R (R Z5076 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨Z2873,(R (R Z7173 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z595,(R (R Z4280 u20 20) u84 84),Z595,Z595⟩,⟨(R u124 Z1452 124),Z5279,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6182,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7484 u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4354,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6246,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u100 Z176 100),Z3574,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1091,Z4707,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5502,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6442,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,Z3797,Z347,Z347⟩,⟨Z1205,Z4926,Z1205,Z1205⟩,⟨Z1975,Z5732,Z1975,Z1975⟩,⟨(R Z2781 u126 126),Z6694,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z518,Z4122,Z518,Z518⟩,⟨Z1363,Z5142,Z1363,Z1363⟩,⟨Z2215,Z6058,Z2215,Z2215⟩,⟨(R Z2970 u60 60),Z7213,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z750,Z4455,Z750,Z750⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5359 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z255,Z3619,Z255,Z255⟩,⟨Z1122,(R (R Z4784 u20 20) u84 84),Z1122,Z1122⟩,⟨(R (R Z1786 u36 36) u39 39),Z5553,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2587 49),Z6496,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,⟨Z1241,Z4975,Z1241,Z1241⟩,⟨(R u40 (R (R Z2051 u36 36) u39 39) 40),Z5813,(R u40 (R (R Z2051 u36 36) u39 39) 40),(R u40 (R (R Z2051 u36 36) u39 39) 40)⟩,⟨(R u103 Z2823 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z550,Z4175,Z550,Z550⟩,⟨Z1395,(R (R Z5194 u20 20) u84 84),Z1395,Z1395⟩,⟨(R (R Z2263 u36 36) u60 60),Z6094,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3029 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z901,Z4519,Z901,Z901⟩,⟨(R u29 Z1567 29),(R (R Z5402 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z6340 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z285,Z3677,Z285,Z285⟩,⟨Z1148,Z4812,Z1148,Z1148⟩,⟨(R u100 Z1858 100),Z5604,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6552,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,⟨(R u93 Z1293 93),Z5037,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z5974,Z2152,Z2152⟩,⟨(R u40 Z2850 40),Z6948,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z573,Z4239,Z573,Z573⟩,⟨Z1416,Z5243,Z1416,Z1416⟩,⟨(R u124 Z2287 124),Z6146,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3093 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u20 20),Z4606,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1624 64),Z5450,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2514 113),Z6402,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z308,Z3729,Z308,Z308⟩,⟨Z1179,Z4854,Z1179,Z1179⟩,⟨(R u40 Z1928 40),Z5658,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2731,Z6594,Z2731,Z2731⟩⟩,⟨⟨Z497,Z4062,Z497,Z497⟩,⟨Z1341,(R (R Z5082 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2183,Z6018,Z2183,Z2183⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7188 u16 16) u80 80),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z607,(R (R Z4292 u20 20) u84 84),Z607,Z607⟩,⟨(R u29 Z1469 29),Z5294,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6192,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3237 u61 61),Z7494,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3263,Z7524,(R u1 Z5 1)⟩,⟨(R Z617 u80 80),(R (R Z4298 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5303,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6208,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z141,Z3536,Z141,Z141⟩,⟨(R Z986 u84 84),Z4655,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1654 u128 128),Z5460,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2519 113),Z6414,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3739,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1186,Z4875,Z1186,Z1186⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨(R u62 Z2748 62),Z6640,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,⟨Z1350,Z5098,Z1350,Z1350⟩,⟨Z2188,Z6034,Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z4402,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6278,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3582,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1107,(R (R Z4735 u20 20) u84 84),Z1107,Z1107⟩,⟨(R Z1735 u36 36),Z5520,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2553 113),Z6460,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z3818,Z359,Z359⟩,⟨Z1216,(R (R Z4943 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u103 Z2022 103),Z5739,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2786 u126 126),(R (R Z6733 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,⟨Z1374,Z5160,Z1374,Z1374⟩,⟨Z2232,Z6068,Z2232,Z2232⟩,⟨(R u124 Z2988 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z4471,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z263,Z3639,Z263,Z263⟩,⟨Z1133,(R (R Z4790 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5573,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2602 113),Z6512,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3877,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1250 u84 84),Z4991,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 Z2084 45),Z5856,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6903,Z2831,Z2831⟩⟩,⟨⟨Z557,Z4202,Z557,Z557⟩,⟨Z1403,(R (R Z5204 u20 20) u84 84),Z1403,Z1403⟩,⟨Z2272,Z6114,Z2272,Z2272⟩,⟨(R u124 Z3034 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z928,Z4534,Z928,Z928⟩,⟨(R u93 Z1582 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z6354,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z290,Z3707,Z290,Z290⟩,⟨Z1160,Z4822,Z1160,Z1160⟩,⟨(R (R u100 Z1866 100) u104 104),Z5634,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u124 Z2659 124),Z6562,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,⟨Z1311,(R (R Z5057 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2160,Z5988,Z2160,Z2160⟩,⟨(R u40 Z2856 40),Z7017,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z581,(R (R Z4256 u20 20) u84 84),Z581,Z581⟩,⟨Z1440,Z5257,Z1440,Z1440⟩,⟨(R u45 Z2301 45),Z6160,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7459 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3274 64),Z7558,(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4311 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6220,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z163 u36 36),Z3545,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u29 Z1056 29),Z4675,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5477,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3765,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1196,Z4893,Z1196,Z1196⟩,⟨Z1968,Z5701,Z1968,Z1968⟩,⟨Z2763,Z6658,Z2763,Z2763⟩⟩,⟨⟨Z507,Z4102,Z507,Z507⟩,⟨Z1355,Z5111,Z1355,Z1355⟩,⟨Z2198,(R (R Z6042 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,Z4423,Z722,Z722⟩,⟨(R u29 Z1503 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,Z4764,Z1114,Z1114⟩,⟨(R u100 Z1751 100),Z5531,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2557 113),Z6474,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3830,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1227 u20 20),(R (R Z4948 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5749,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6780 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,⟨Z1383,Z5177,Z1383,Z1383⟩,⟨Z2239,Z6080,Z2239,Z2239⟩,⟨Z3012,(R (R Z7302 u16 16) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4491,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5384 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z6324 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z275,Z3645,Z275,Z275⟩,⟨Z1140,(R (R Z4795 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u103 Z1809 103),Z5583,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,⟨(R u29 Z1255 29),Z5005,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R (R Z6933 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z561,Z4219,Z561,Z561⟩,⟨Z1408,Z5221,Z1408,Z1408⟩,⟨(R u100 Z2277 100),Z6126,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 Z3080 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4539,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1592 93),Z5427,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6368,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z294,Z3715,Z294,Z294⟩,⟨Z1167,Z4834,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5642,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6578,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,⟨Z1321,(R (R Z5073 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2170,Z5996,Z2170,Z2170⟩,⟨(R u64 (R u40 Z2860 40) 64),(R (R Z7071 u16 16) u80 80),(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4270 u20 20) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1446 124),Z5263,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7477 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R Z3289 u60 60) 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4334,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6238,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3566,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u93 Z1077 93),Z4695,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6436,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3793,Z343,Z343⟩,⟨Z1201,Z4910,Z1201,Z1201⟩,⟨(R Z1972 u104 104),Z5720,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2773,Z6676,Z2773,Z2773⟩⟩,⟨⟨Z511,Z4108,Z511,Z511⟩,⟨Z1359,Z5126,Z1359,Z1359⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨(R u62 Z2953 62),Z7209,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z745 u16 16),Z4442,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5356 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2395 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨Z1119,Z4775,Z1119,Z1119⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6484,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨Z1235,Z4965,Z1235,Z1235⟩,⟨(R u40 Z2045 40),Z5803,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u103 Z2819 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z546,Z4171,Z546,Z546⟩,⟨Z1388,Z5186,Z1388,Z1388⟩,⟨Z2246,Z6088,Z2246,Z2246⟩,⟨Z3019,Z7310,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4499,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5397 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6332 u16 16) u80 80),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z282,Z3671,Z282,Z282⟩,⟨Z1145,Z4804,Z1145,Z1145⟩,⟨(R u100 Z1852 100),Z5601,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3988 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5011,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2138,Z5966,Z2138,Z2138⟩,⟨(R u40 Z2846 40),(R (R Z6941 u16 16) u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨Z1412,Z5234,Z1412,Z1412⟩,⟨(R u100 Z2283 100),Z6136,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u124 Z3087 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z954,Z4594,Z954,Z954⟩,⟨Z1604,Z5439,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z6386,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z3722,Z298,Z298⟩,⟨Z1173,Z4845,Z1173,Z1173⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5654,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2688 49),Z6588,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,⟨Z1328,(R (R Z5077 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2179,Z6012,Z2179,Z2179⟩,⟨Z2879,Z7174,Z2879,Z2879⟩⟩,⟨⟨Z599,(R (R Z4286 u20 20) u84 84),Z599,Z599⟩,⟨(R u124 Z1455 124),Z5280,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z6184,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7486 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4367,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6254,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z178,Z3575,Z178,Z178⟩,⟨Z1095,Z4708,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5505,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6452,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z353,Z3799,Z353,Z353⟩,⟨Z1209,Z4932,Z1209,Z1209⟩,⟨(R Z1976 u104 104),Z5733,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2782 u126 126),Z6696,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z519,Z4123,Z519,Z519⟩,⟨Z1365,Z5143,Z1365,Z1365⟩,⟨Z2223,Z6060,Z2223,Z2223⟩,⟨(R u124 Z2975 124),Z7245,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z767,Z4456,Z767,Z767⟩,⟨(R u93 Z1527 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z258,Z3620,Z258,Z258⟩,⟨Z1124,(R (R Z4785 u20 20) u84 84),Z1124,Z1124⟩,⟨(R (R Z1787 u36 36) u39 39),Z5555,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2588 49),Z6498,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3873,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1242,Z4980,Z1242,Z1242⟩,⟨(R u40 (R (R Z2052 u36 36) u39 39) 40),Z5842,(R u40 (R (R Z2052 u36 36) u39 39) 40),(R u40 (R (R Z2052 u36 36) u39 39) 40)⟩,⟨(R u103 Z2827 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z551,Z4186,Z551,Z551⟩,⟨Z1396,(R (R Z5196 u20 20) u84 84),Z1396,Z1396⟩,⟨(R (R Z2266 u36 36) u60 60),Z6096,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 Z3030 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z906 u20 20),Z4526,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5403 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R Z6341 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z286,Z3689,Z286,Z286⟩,⟨Z1149,Z4813,Z1149,Z1149⟩,⟨(R u100 Z1859 100),Z5607,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6554,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z460,Z3996,Z460,Z460⟩,⟨Z1304,Z5042,Z1304,Z1304⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨(R u64 Z2851 64),Z6949,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z574,Z4240,Z574,Z574⟩,⟨Z1419,Z5247,Z1419,Z1419⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6148,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u124 Z3094 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,Z4607,Z980,Z980⟩,⟨(R Z1627 u16 16),Z5453,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),Z6404,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3733,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1180,Z4855,Z1180,Z1180⟩,⟨(R u40 Z1935 40),Z5659,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2734,Z6596,Z2734,Z2734⟩⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,⟨Z1344,(R (R Z5083 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2184,Z6020,Z2184,Z2184⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7189 u16 16) u80 80),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4293 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z5297,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6194,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3258 u128 128),Z7503,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R u62 Z3266 62) 64),Z7525,(R u1 Z6 1)⟩,⟨Z618,(R (R Z4300 u20 20) u84 84),Z618,Z618⟩,⟨(R u93 Z1484 93),Z5306,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z146,Z3538,Z146,Z146⟩,⟨Z988,Z4658,Z988,Z988⟩,⟨(R (R Z1655 u80 80) u128 128),Z5463,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z3741,Z331,Z331⟩,⟨Z1190,Z4885,Z1190,Z1190⟩,⟨Z1949,Z5694,Z1949,Z1949⟩,⟨(R u62 Z2749 62),Z6644,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z503,Z4094,Z503,Z503⟩,⟨Z1352,Z5101,Z1352,Z1352⟩,⟨Z2189,Z6036,Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4403,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,(R (R Z5343 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6282,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z194,Z3585,Z194,Z194⟩,⟨Z1108,Z4747,Z1108,Z1108⟩,⟨(R Z1736 u36 36),Z5521,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2554 113),Z6468,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3821,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1217,(R (R Z4945 u20 20) u84 84),Z1217,Z1217⟩,⟨(R (R u103 Z2024 103) u104 104),Z5742,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2787,(R (R Z6749 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z536,Z4144,Z536,Z536⟩,⟨Z1380,Z5161,Z1380,Z1380⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨Z2992,(R (R Z7298 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z4486,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z267,Z3641,Z267,Z267⟩,⟨Z1134,(R (R Z4792 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5576,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2603 113),Z6516,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3878,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1251,Z4997,Z1251,Z1251⟩,⟨(R u109 Z2110 109),Z5859,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2832 103),(R (R Z6917 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z558,Z4203,Z558,Z558⟩,⟨Z1404,(R (R Z5207 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u124 Z2274 124),Z6118,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3035 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4535,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5414 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2498 49),Z6358,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z291,Z3708,Z291,Z291⟩,⟨Z1161,Z4825,Z1161,Z1161⟩,⟨(R (R u100 Z1867 100) u104 104),Z5637,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2660 100),Z6564,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z474,Z4030,Z474,Z474⟩,⟨Z1315,Z5062,Z1315,Z1315⟩,⟨Z2161,Z5990,Z2161,Z2161⟩,⟨(R u64 (R u40 Z2857 40) 64),(R (R Z7053 u16 16) u80 80),(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩,⟨⟨Z585,(R (R Z4258 u20 20) u84 84),Z585,Z585⟩,⟨Z1442,Z5259,Z1442,Z1442⟩,⟨(R u45 Z2306 45),Z6162,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3102 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u62 Z3278 62) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4312 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6224,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3546,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u29 Z1057 29),Z4679,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5480,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6428,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3767,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1197,Z4894,Z1197,Z1197⟩,⟨Z1969,Z5704,Z1969,Z1969⟩,⟨Z2764,Z6660,Z2764,Z2764⟩⟩,⟨⟨Z508,Z4103,Z508,Z508⟩,⟨Z1356,Z5114,Z1356,Z1356⟩,⟨Z2199,(R (R Z6044 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2942,Z7202,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨Z724,Z4426,Z724,Z724⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5351 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2385 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1116,Z4767,Z1116,Z1116⟩,⟨(R u100 Z1752 100),Z5533,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2558 113),Z6476,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u40 Z369 40),Z3842,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1229,(R (R Z4951 u20 20) u84 84),Z1229,Z1229⟩,⟨(R (R u103 Z2028 103) u104 104),Z5797,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2815,(R (R Z6781 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z543,Z4162,Z543,Z543⟩,⟨Z1384,Z5179,Z1384,Z1384⟩,⟨Z2240,Z6082,Z2240,Z2240⟩,⟨Z3015,(R (R Z7303 u16 16) u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5385 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2441 64),(R (R Z6326 u16 16) u80 80),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z276,Z3647,Z276,Z276⟩,⟨Z1142,(R (R Z4798 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u100 Z1846 100),Z5587,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2613 113),Z6534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),Z5006,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z6934 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z562,Z4226,Z562,Z562⟩,⟨Z1409,Z5224,Z1409,Z1409⟩,⟨(R u124 Z2278 124),Z6130,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3081 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,Z4540,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5430,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6374,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z295,Z3716,Z295,Z295⟩,⟨Z1169,Z4837,Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5643,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6580,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z488,Z4036,Z488,Z488⟩,⟨Z1322,(R (R Z5074 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2171,Z6002,Z2171,Z2171⟩,⟨Z2867,(R (R Z7075 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z593,(R (R Z4277 u20 20) u84 84),Z593,Z593⟩,⟨(R u124 Z1449 124),Z5264,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7480 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z671,Z4336,Z671,Z671⟩,⟨(R u93 Z1492 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6242,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z172,Z3570,Z172,Z172⟩,⟨(R u93 Z1082 93),Z4696,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6438,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3794,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1203,Z4916,Z1203,Z1203⟩,⟨(R Z1973 u104 104),Z5721,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,⟨Z1360,Z5127,Z1360,Z1360⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨(R u62 Z2964 62),Z7210,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),Z4448,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5357 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨Z1120,Z4779,Z1120,Z1120⟩,⟨Z1763,Z5538,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6488,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z382,Z3861,Z382,Z382⟩,⟨Z1236,Z4968,Z1236,Z1236⟩,⟨(R u40 Z2046 40),Z5807,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u103 Z2821 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z547,Z4172,Z547,Z547⟩,⟨Z1391,Z5189,Z1391,Z1391⟩,⟨Z2249,Z6090,Z2249,Z2249⟩,⟨(R u124 Z3026 124),Z7378,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4511,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5398 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6334 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z283,Z3674,Z283,Z283⟩,⟨Z1146,Z4808,Z1146,Z1146⟩,⟨(R u100 Z1853 100),Z5602,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2617 113),Z6548,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z5024,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,(R (R Z5970 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2847,(R (R Z6943 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z567,Z4235,Z567,Z567⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R u124 Z2284 124),Z6142,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3088 124),(R (R Z7427 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z957 u20 20),Z4595,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6390,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z299,Z3724,Z299,Z299⟩,⟨Z1175,Z4848,Z1175,Z1175⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6590,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z4055,Z495,Z495⟩,⟨Z1330,(R (R Z5079 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2180,Z6014,Z2180,Z2180⟩,⟨(R (R Z2887 u104 104) u128 128),Z7175,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z605,(R (R Z4288 u20 20) u84 84),Z605,Z605⟩,⟨(R u124 Z1458 124),Z5281,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6188,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z7490,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z696,Z4370,Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6258,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u100 Z180 100),Z3578,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1096,Z4718,Z1096,Z1096⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6454,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z354,Z3800,Z354,Z354⟩,⟨Z1210,Z4933,Z1210,Z1210⟩,⟨(R u103 Z2016 103),Z5734,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2783,Z6704,Z2783,Z2783⟩⟩,⟨⟨Z520,(R (R Z4126 u20 20) u84 84),Z520,Z520⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨Z2224,Z6062,Z2224,Z2224⟩,⟨(R u124 Z2976 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z768,Z4466,Z768,Z768⟩,⟨(R u93 Z1528 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z259,Z3632,Z259,Z259⟩,⟨Z1125,(R (R Z4786 u20 20) u84 84),Z1125,Z1125⟩,⟨(R (R Z1788 u36 36) u39 39),Z5568,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3874,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1243,Z4986,Z1243,Z1243⟩,⟨(R u40 (R (R Z2053 u36 36) u39 39) 40),Z5843,(R u40 (R (R Z2053 u36 36) u39 39) 40),(R u40 (R (R Z2053 u36 36) u39 39) 40)⟩,⟨Z2828,(R (R Z6791 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z554,Z4187,Z554,Z554⟩,⟨Z1400,(R (R Z5197 u20 20) u84 84),Z1400,Z1400⟩,⟨(R (R Z2267 u36 36) u60 60),Z6106,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3031 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z907 u20 20),Z4527,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z5404 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R Z6342 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z287,Z3690,Z287,Z287⟩,⟨Z1154,Z4815,Z1154,Z1154⟩,⟨(R u100 Z1860 100),Z5619,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6556,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z465,Z4006,Z465,Z465⟩,⟨Z1307,Z5047,Z1307,Z1307⟩,⟨Z2157,Z5980,Z2157,Z2157⟩,⟨(R u40 Z2852 40),Z6952,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z575,Z4251,Z575,Z575⟩,⟨Z1425,Z5249,Z1425,Z1425⟩,⟨(R u45 Z2297 45),Z6152,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3098 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z983 u84 84),Z4608,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1637,Z5457,Z1637,Z1637⟩,⟨(R u113 Z2516 113),Z6408,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3735,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1181,Z4858,Z1181,Z1181⟩,⟨(R u40 Z1936 40),Z5674,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 Z2736 62),Z6632,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,⟨Z1347,(R (R Z5084 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2185,Z6022,Z2185,Z2185⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7190 u16 16) u80 80),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4294 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6198,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3259 u128 128),Z7512,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30186 ok30186)
