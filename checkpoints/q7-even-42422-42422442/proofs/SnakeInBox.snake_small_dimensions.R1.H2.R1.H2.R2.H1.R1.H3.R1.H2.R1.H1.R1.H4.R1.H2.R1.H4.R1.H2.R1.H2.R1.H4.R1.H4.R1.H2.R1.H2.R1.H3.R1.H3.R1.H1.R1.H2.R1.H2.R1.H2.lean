import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32465 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457297) (lf 6789194527430081380360) (lf 286739)) (node (lf 59926672416781) (lf 963864884029186092) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 698134917183275016) (lf 7315693605) (lf 7315693605))) (node (node (lf 109960357789828) (lf 3227975) (lf 6789149494732342476814) (lf 109960357789828)) (node (lf 62126769446959) (lf 954873077803057219) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249124504285601103884) (lf 8265060165114212745244) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127639757) (lf 1130511268139532302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004465171) (lf 86865915133968) (lf 8707745998485074772004) (lf 29139004465171)) (node (lf 30239992635415) (lf 638992) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 9371810775139363586092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 972868789379727398) (lf 16309182643) (lf 16309182643))) (node (node (lf 123158188507292) (lf 16107724912) (lf 8560181070686570725444) (lf 123158188507292)) (node (lf 9224227824150015983770) (lf 95667980976156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 8265105214304626065460) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 1130534361642156102) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7969885227341442498568) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 918841538044854318) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 123158724870216) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 891797947497889800) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3391829) (lf 8560262105793049591822) (lf 42333143965709)) (node (lf 131953275027628) (lf 1144026463994478659) (lf 131953275027628) (lf 131953275027628)) (node (lf 12322920488879339913230) (lf 8264916051025648255006) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298226494919463764140) (lf 1130512368053829652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 5235040272) (lf 7969876236634862157862) (lf 47832447049751)) (node (lf 135801968320663) (lf 783720896249823248) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 8265105209906579554348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 891809493645049904) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810742502000967812) (lf 918820090991370268) (lf 9076897081329353392216) (lf 810742502000967812)) (node (lf 12685058205) (lf 105563719991326) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 8265060184905422045248) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678910) (lf 1130537662458789992) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 6789149493632830849036) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 98961281540148) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 17046683726) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 698139315498287116) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707908) (lf 3473761) (lf 8707908119275567382548) (lf 918828892453707908)) (node (lf 31339638579221) (lf 1144030862041055299) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 8855301933377975222302) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 1044920335768289302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253979) (lf 10469531676) (lf 8560172052492199690288) (lf 253979)) (node (lf 466997) (lf 1135002771930857488) (lf 466997) (lf 466997)) (node (lf 123159866687700) (lf 7896071250339426730030) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805189939383) (lf 891813891691561016) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3288653861) (lf 774708756708950046) (lf 3288653861) (lf 3288653861)) (node (lf 12953575607) (lf 117659287601196) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9372026958916594040896) (lf 1843297) (lf 1843297)) (node (lf 1024065) (lf 7969624018563054534664) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 8560172032700990390284) (lf 13355786375)) (node (lf 131403384938639) (lf 954868679756505152) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638143177) (lf 6346391615862070296604) (lf 15638143177) (lf 15638143177)) (node (lf 16040943819) (lf 1044920335097200652) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3219847) (lf 6789149506826970382372) (lf 9346855575561)) (node (lf 134702859493557) (lf 1135039055815114819) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771141) (lf 7084333445201925619756) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194349) (lf 1130531060825522212) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551816850382935736334) (lf 13087801408) (lf 9076870037741356564528) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 918844280247222288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 7896161322331974303790) (lf 1827019) (lf 1827019)) (node (lf 958569) (lf 1130522266879852612) (lf 958569) (lf 958569))) (node (node (lf 3825606665) (lf 1134996726899245086) (lf 3825606665) (lf 3825606665)) (node (lf 106115557171377) (lf 100067638165556) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 9371954907919625748556) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 7969669054559328321544) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 8560081958509419560968) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 1008913530458210348) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125908377215173) (lf 112163071557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1130484879457419272) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3457353) (lf 7231916388498450808846) (lf 1006739467)) (node (lf 35737416605713) (lf 112155421147203) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 1008892084881047580) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 1044920335231418382) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525670547) (lf 95668450738192) (lf 8707908128071660404772) (lf 117108525670547)) (node (lf 101717107957927) (lf 16107044880) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 8855337969871575646252) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679253) (lf 1062940781927301158) (lf 7852679253) (lf 7852679253))) (node (node (lf 303139) (lf 17046986878) (lf 9076770969544670511172) (lf 303139)) (node (lf 4362575901) (lf 112160655638556) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 8265006136212335362102) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 1130531064315183192) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 8707836055084459556872) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 954858784151855150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035937878814244998) (lf 13690847308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 1044920334828765192) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 3359063) (lf 8781695092272004923406) (lf 95118293049483)) (node (lf 1466419) (lf 131948912164931) (lf 1466419) (lf 1466419)) (node (lf 16175079629) (lf 7895990176750040891422) (lf 16175079629) (lf 16175079629)) (node (lf 62129856700463) (lf 1130531059751780372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171532435) (lf 117653516083216) (lf 8560262118987189125158) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 900814488306286608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 9298167914032467279916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 1130522265537675312) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8412526040113556504708) (lf 954848888547205148) (lf 9076870070726705397868) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 117658348077086) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 1008911876090347584) (lf 6376054863) (lf 6376054863)) (node (lf 1040509) (lf 1130534364192292972) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1105927) (lf 3391797) (lf 6789194529629104635916) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 1144013269854871604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 138552693194836) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 1130493675819008012) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789811215) (lf 3162467) (lf 6789140491931134230550) (lf 43432789811215)) (node (lf 64324987297813) (lf 1135024762163740739) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 963857187447881758) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374702) (lf 1098963531296833558) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1269899) (lf 11544059948) (lf 8560262124484747264048) (lf 1269899)) (node (lf 105565532897460) (lf 98961281417232) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 900815588220796974) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 1044936279022436408) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825606695) (lf 819741998096760862) (lf 3825606695) (lf 3825606695)) (node (lf 12819292335) (lf 139649520484396) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 7896161336625625464904) (lf 1843423) (lf 1843423)) (node (lf 925793) (lf 6124958618387998687240) (lf 925793) (lf 925793)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 8707908114877520871436) (lf 11208417415)) (node (lf 8781505959783715651726) (lf 1080969474624847936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262138234951729288) (lf 774704903049543708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 1071941932861472780) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035244958226898321416) (lf 3473789) (lf 6789194542823244169252) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 1144046259834699888) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 7895990184446622285868) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194289) (lf 1130534359360454692) (lf 16175194289) (lf 16175194289))) (node (node (lf 86441664369572064459407374) (lf 639043) (lf 9002902921859335503928) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 1135019264605519888) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 8855446057362144362542) (lf 2056403) (lf 2056403)) (node (lf 7852597305) (lf 1130533261996294212) (lf 7852597305) (lf 7852597305))) (node (node (lf 1400875) (lf 1144001175226966046) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 117659824472116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 1144031961552699470) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 8560117987306438590472) (lf 1204359)) (node (lf 97318390292645) (lf 1135001675037114412) (lf 97318390292645) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 123158187999296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 747682759421771784) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3457357) (lf 8781442890692871716878) (lf 11476787339)) (node (lf 7583834161) (lf 963882476215304259) (lf 7583834161) (lf 7583834161)) (node (lf 15906480269) (lf 8265096193911231774748) (lf 15906480269) (lf 15906480269)) (node (lf 132507057627309) (lf 1071941932995690510) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136348821) (lf 105564055535632) (lf 7969786164642314584102) (lf 117110136348821)) (node (lf 135802505339063) (lf 864776894657298448) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 8265060173910305767468) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 1098969578946330662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368227) (lf 711654507528044572) (lf 8560262136579375169606) (lf 1368227)) (node (lf 4094009373) (lf 123155772080156) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 8855401025763917086774) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054572732) (lf 1130534362850115672) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 9076842994153359736840) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 1008913530592428078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 131955086458956) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1071941932593037320) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 3359067) (lf 6789140490831622602772) (lf 112710479093893)) (node (lf 12282405043) (lf 139646433083459) (lf 12282405043) (lf 12282405043)) (node (lf 16107962572) (lf 9371729702649489375262) (lf 16107962572) (lf 16107962572)) (node (lf 69826438094895) (lf 738675561106538518) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145159) (lf 131954482479120) (lf 9076843010646034153510) (lf 118209782145159)) (node (lf 35737953558581) (lf 1080958476085461008) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 9372080991117006307372) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 1130533260654116912) (lf 8523800631) (lf 8523800631))) (node (node (lf 100617059360903) (lf 1080953531236483100) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 139648580960286) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 8855392024062220468288) (lf 6375989279) (lf 6375989279)) (node (lf 1040497) (lf 1130538762238869612) (lf 1040497) (lf 1040497)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 9002803818478277361676) (lf 4764803079)) (node (lf 131403519221931) (lf 1135007172595253302) (lf 131403519221931) (lf 131403519221931)) (node (lf 13490512009) (lf 138552827412566) (lf 13490512009) (lf 13490512009)) (node (lf 1080992019110461640) (lf 792710508485935116) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911371) (lf 3309933) (lf 7305739397988488773654) (lf 96217938911371)) (node (lf 101716973740197) (lf 1080987068958376032) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1144001175227056158) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 792723704772952100) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606868) (lf 13087653934) (lf 9076770958549554233392) (lf 10478164998020038606868)) (node (lf 12886417588) (lf 100060793061392) (lf 12886417588) (lf 12886417588)) (node (lf 1007711) (lf 9371846805035894243374) (lf 1007711) (lf 1007711)) (node (lf 7986913369) (lf 1071957876786708536) (lf 7986913369) (lf 7986913369))) (node (node (lf 7046897703) (lf 86866653634590) (lf 7046897703) (lf 7046897703)) (node (lf 17114325167) (lf 112161863598126) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 9298167929425630068808) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8559928836122088685576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3547567) (lf 6493929531958414721038) (lf 1122313)) (node (lf 3288719405) (lf 1135012667535679552) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 8264952078723155656732) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 738675560569667598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225005488064790536) (lf 3408255) (lf 8560081973902582349860) (lf 1225005488064790536)) (node (lf 9002839869819446395028) (lf 10469212176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 7527082324569524437036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145137) (lf 1130500274633703462) (lf 16175145137) (lf 16175145137))) (node (node (lf 14966579343) (lf 14228676692) (lf 9076770962947600744504) (lf 14966579343)) (node (lf 1564827) (lf 1080980466318344208) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 7822284277342989189172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 729145) (lf 1130538759554515012) (lf 729145) (lf 729145))) (node (node (lf 11611234443) (lf 864785697394393132) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 139650057355316) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 9298167936022699835476) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 8707601867903835865096) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 7969876220142187741192) (lf 1335435)) (node (lf 103915728511141) (lf 1144021519279570988) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 828747552714588168) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3408207) (lf 8707691943194918322190) (lf 1155085)) (node (lf 132503030849709) (lf 1080976073842098252) (lf 132503030849709) (lf 132503030849709)) (node (lf 12322920488879339946054) (lf 9371954881531346681884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 747682760227078164) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087519248530) (lf 109964249595920) (lf 8560118003799113007142) (lf 954862087519248530)) (node (lf 100617327796375) (lf 1080949679992307728) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 963864884029276204) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461493) (lf 828759098861748272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557138469) (lf 819740898585133084) (lf 8707908156658962727000) (lf 3557138469)) (node (lf 12953559213) (lf 94568603549726) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 9371954895824997842998) (lf 14832738461) (lf 14832738461)) (node (lf 8523800687) (lf 1130533264412213352) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 6493992581253686394892) (lf 11074084997)) (node (lf 61026184060967) (lf 1135002774548742190) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 14362001486) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1107970729612066824) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 3539291) (lf 7969876226739257507860) (lf 918820095354028164)) (node (lf 16308953267) (lf 1008922871206674499) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 8264961087021922041886) (lf 7718215763) (lf 7718215763)) (node (lf 140203907735783) (lf 1130504671606538262) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870385950048390) (lf 139648916504592) (lf 8781478938181588418608) (lf 963870385950048390)) (node (lf 4362543159) (lf 954858784151683088) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 819750794927980590) (lf 5973385289) (lf 5973385289)) (node (lf 135805995245751) (lf 1107982275759226928) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1035927981531652258) (lf 1134992876326379548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 8855446067257749012544) (lf 15101321375) (lf 15101321375)) (node (lf 8523751489) (lf 1130538762373087342) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 8707691942095406694412) (lf 4765048839)) (node (lf 105015240155279) (lf 918839888039215168) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012101) (lf 139653010145376) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 891797947766325260) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667109314694) (lf 3252619) (lf 7969876227838769135638) (lf 95667109314694)) (node (lf 134702322573477) (lf 1144037461594194016) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 9371954882630858309662) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 882795697320525860) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861581) (lf 12214362166) (lf 9076843016143592292400) (lf 12684861581)) (node (lf 516147) (lf 1008911876090232848) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1008901980485697582) (lf 1810635) (lf 1810635)) (node (lf 974905) (lf 891820488761327684) (lf 974905) (lf 974905))) (node (node (lf 7046832165) (lf 963857187447791646) (lf 7046832165) (lf 7046832165)) (node (lf 11806208975238779568176) (lf 123156980039726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 1135019264605536332) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 8559955857719852957704) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4899086345) (lf 3293509) (lf 6493992582353198022670) (lf 4899086345)) (node (lf 4362477615) (lf 1144021520621748288) (lf 4362477615) (lf 4362477615)) (node (lf 12249124504285601153092) (lf 8265006121918684200988) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 792718756098211854) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 548880) (lf 9076590807967389319204) (lf 12013723795)) (node (lf 31339772796967) (lf 12080021520) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 8264961094718503436332) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 882796796832153638) (lf 16443662547) (lf 16443662547))) (node (node (lf 15101075615) (lf 15033172035) (lf 9076843020541638803512) (lf 15101075615)) (node (lf 2056371) (lf 1144046255204073488) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 963869282075787316) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 1044943973456347206) (lf 1040507) (lf 1040507))) (node (node (lf 8633859947400709554314) (lf 918841537910636588) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 12214452278) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9298240000213807661152) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 7969741112153366380552) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 7231916385199915925512) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1008900880973791267) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115941660810297348) (lf 138550679928886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1130480481410842632) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3260743) (lf 7969741115451901263886) (lf 109960357789828)) (node (lf 62125695688721) (lf 1080973874818842696) (lf 62125695688721) (lf 62125695688721)) (node (lf 13758980293) (lf 8855355975473992138780) (lf 13758980293) (lf 13758980293)) (node (lf 139104127639725) (lf 891797947900542990) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 94568939094032) (lf 7969885242734605287460) (lf 46732801187861)) (node (lf 65424633159703) (lf 14227767312) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 7527172396562072010796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 1130522264866586662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123158188507292) (lf 16912769148) (lf 8560262135479863541828) (lf 123158188507292)) (node (lf 1548349) (lf 98966515908636) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 8855446060660679245876) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 1130537660177088582) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8560181037701221892104) (lf 1089541)) (node (lf 103915460010125) (lf 95668451000366) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044231) (lf 131954818023496) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 1130512367248523272) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3424597) (lf 8781623034677966864398) (lf 42334217707533)) (node (lf 1080969475564880044) (lf 1144026468625399884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644899552838074382) (lf 7084333437505344225310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 972862741596012564) (lf 1957999) (lf 1957999))) (node (node (lf 10256632915856606773254) (lf 13086867472) (lf 8560172046994641551398) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 810742494416699408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 8855401020266358947884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 1130512369932877872) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1026919682631049378) (lf 918841536836894748) (lf 8781713156148537688168) (lf 1026919682631049378)) (node (lf 16980091061) (lf 112160789856286) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 9298077853035035983936) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443547838) (lf 1108013062084804712) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 7969741114352389636108) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 1008913530995081268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745161) (lf 117661971955796) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 1130484879725854732) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171471) (lf 3490145) (lf 9076861015148939018260) (lf 1171471)) (node (lf 29140480991253) (lf 1008923970718318659) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 8855337962174994251806) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 1130531059885998102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1286299) (lf 10940039198) (lf 7969885249331675054128) (lf 1286299)) (node (lf 532537) (lf 864790088797028368) (lf 532537) (lf 532537)) (node (lf 123159866687688) (lf 8265006131814288850990) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365782) (lf 1130512370469748792) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3825524773) (lf 878296495940796446) (lf 3825524773) (lf 3825524773)) (node (lf 12953575599) (lf 123156845821996) (lf 12953575599) (lf 12953575599)) (node (lf 6510338137) (lf 9372081002112122585152) (lf 6510338137) (lf 6510338137)) (node (lf 8389533793) (lf 8559919828922833928200) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 8707745985290935238668) (lf 10134610055)) (node (lf 7010555477762724118670) (lf 963875879145463872) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564270217) (lf 7526983236581629083676) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 1130531059214909452) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 3375485) (lf 7969741127546529169444) (lf 26939175854093)) (node (lf 101716973625493) (lf 1135039060579942512) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 7527055302971760164908) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 1062939682415673380) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960965571011592206) (lf 13422362691) (lf 8560172056890246201400) (lf 10551960965571011592206)) (node (lf 1564861) (lf 1080973869248479248) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 8265096203806836424750) (lf 2056415) (lf 2056415)) (node (lf 958553) (lf 1044942876092203076) (lf 958553) (lf 958553))) (node (node (lf 7046897713) (lf 1134993975838007326) (lf 7046897713) (lf 7046897713)) (node (lf 12953559225) (lf 105565196386356) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1135023662652096590) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 8559964864919107715080) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 8781442887394336833544) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 1080958479508570156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377247941) (lf 12885540928) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 698140414741495816) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3375437) (lf 7969786151448175050766) (lf 9597722763)) (node (lf 62126769446957) (lf 112163272900684) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832738501) (lf 1080949679992717340) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 1130531059349127182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283283) (lf 95662008287248) (lf 9076843009546522525732) (lf 117110136283283)) (node (lf 101717107957911) (lf 16912449552) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 9371846803936382615596) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389566549) (lf 1130533259983028262) (lf 8389566549) (lf 8389566549))) (node (node (lf 319523) (lf 17046683715) (lf 8707908145663846449220) (lf 319523)) (node (lf 4094074925) (lf 10469621788) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 7896107283534492270646) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527037) (lf 1062968269717995608) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8707908112678497615880) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 954870335063883822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 116561923440716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1130531058946473992) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 3408215) (lf 9003056021156922195982) (lf 112710479093899)) (node (lf 3691421747) (lf 131954482479182) (lf 3691421747) (lf 3691421747)) (node (lf 16175079625) (lf 8264925058224903012382) (lf 16175079625) (lf 16175079625)) (node (lf 61030076637231) (lf 1062934734143586324) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118209782145171) (lf 123156241842192) (lf 8707836071577133973542) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 918828887084204048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 9371954890327439704108) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1044931880975925296) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 963856087936163868) (lf 9076897092324469669996) (lf 1368103)) (node (lf 1564735) (lf 123155906297886) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1080969471202017344) (lf 8523604055) (lf 8523604055)) (node (lf 8523849841) (lf 1099008061853302892) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 7231916387398939181068) (lf 1006706695)) (node (lf 91277957943849737030778894) (lf 100060793167926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 110514274869385) (lf 139652204838996) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 747682759690207244) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863553039) (lf 3195235) (lf 8560027923010472411158) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 1144031961552699459) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1008893184392675358) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788341934) (lf 1130537656955863062) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1286173) (lf 13087637548) (lf 8707836077074692112432) (lf 1286173)) (node (lf 105565532897460) (lf 954862082686615568) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 7896107279136445759534) (lf 761931) (lf 761931)) (node (lf 1144050110474928310) (lf 1130531062167699512) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3288653833) (lf 864777994370547742) (lf 3288653833) (lf 3288653833)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 8855392028460266979400) (lf 15101305049) (lf 15101305049)) (node (lf 925761) (lf 6493893499862860808200) (lf 925761) (lf 925761)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 8781695091172493295628) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 1080969471201927232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 8264916049926136627228) (lf 1663051) (lf 1663051)) (node (lf 59930564993069) (lf 1130534357749841932) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 7231916400593078714404) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 1144052854756982908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 8264925065921484406828) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177961) (lf 1107975678689460260) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546511) (lf 1597518) (lf 9076689898154307928120) (lf 10671546511)) (node (lf 2056381) (lf 116553870327824) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9298167915131978907694) (lf 1728667) (lf 1728667)) (node (lf 7852466233) (lf 1071964473856475204) (lf 7852466233) (lf 7852466233))) (node (node (lf 3154485291) (lf 1144021518340046878) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1135030259721961550) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 6789140484234552836104) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 8707691939896383438856) (lf 1335431)) (node (lf 130304007577771) (lf 1135014320024813612) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412634141899923931268) (lf 131954281152576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1130494775062216712) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3490125) (lf 9076590795872761413646) (lf 13624270987)) (node (lf 7583703057) (lf 1008918473160097859) (lf 7583703057) (lf 7583703057)) (node (lf 130305886822541) (lf 8855401011470265925660) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 1130534357884059662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 105557613084688) (lf 8560081975002093977638) (lf 117110136283269)) (node (lf 101717107859607) (lf 900805692213133328) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 8855355984270085161004) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 1130537658029604902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 774708756574732316) (lf 8707836089169320017990) (lf 1400995)) (node (lf 8389107757) (lf 131951865233436) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 9371909859828724056118) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 1130537661385048152) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 8781713103371979554824) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 1080959579020197934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 138552156323916) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1130534357481406472) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3391835) (lf 6494001592850987663380) (lf 112711552835717)) (node (lf 12148170899) (lf 139651063988302) (lf 12148170899) (lf 12148170899)) (node (lf 16107962568) (lf 7084360459103108497438) (lf 16107962568) (lf 16107962568)) (node (lf 110621361578709332567834670) (lf 747682760361295894) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 819742003734659206) (lf 138549404860432) (lf 9076861025044543668262) (lf 819742003734659206)) (node (lf 3825655861) (lf 1135001672419213328) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 8264952088618760306734) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 1071953478740197424) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005875364007) (lf 1080949679992627228) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 95669054717996) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 9298113881832055013440) (lf 8523603999) (lf 8523603999)) (node (lf 1040481) (lf 1099009161364930670) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 9076590794773249785868) (lf 1543626759)) (node (lf 105015240155303) (lf 1135007169977540662) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906183) (lf 139652339056726) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 1130500272888872972) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96217938911367) (lf 3244399) (lf 7969822184643240591382) (lf 96217938911367)) (node (lf 101716973740181) (lf 1135030262339436640) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 8855401012569777553438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946225) (lf 1130500274499485732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478164998020038606860) (lf 12080930868) (lf 8707908134668730171440) (lf 10478164998020038606860)) (node (lf 499763) (lf 963870381587218448) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 8265060175009817395246) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913337) (lf 1130534360702631992) (lf 7986913337) (lf 7986913337))) (node (node (lf 7046750217) (lf 107212987547678) (lf 7046750217) (lf 7046750217)) (node (lf 17114325151) (lf 11677581358) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 9298239987019668127816) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 6493920521460625080328) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140924423) (lf 3178821) (lf 6789077437138304417806) (lf 1140924423)) (node (lf 35737416622125) (lf 1135014321366990912) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 8264961085922410414108) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429613) (lf 1130493675953225742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 3473791) (lf 8707655926492527198244) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 10603446288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 7822230229749414133804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587504) (lf 828753594659684379) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140077751713934) (lf 14362001475) (lf 8707908139066776682552) (lf 8191210140077751713934)) (node (lf 2056383) (lf 1080981565829988368) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 8265006135112823734324) (lf 1810525) (lf 1810525)) (node (lf 7047159865) (lf 972886381565771846) (lf 7047159865) (lf 7047159865))) (node (node (lf 15772000427) (lf 864785690951942188) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 105565330604086) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9298239993616737894484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 9076536749378697986056) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 8560172030501967134728) (lf 1597579)) (node (lf 97318390243469) (lf 819750794189783086) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834058006599) (lf 13422411848) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 1130504670667014152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944059559947) (lf 3457359) (lf 9002839848374808018958) (lf 15944059559947)) (node (lf 132504104607919) (lf 1135019264605519939) (lf 132504104607919) (lf 132504104607919)) (node (lf 12322848423038629232654) (lf 9372080982320913285148) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167116) (lf 792718756500865044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087049461892) (lf 112155286855696) (lf 8707691956389057855526) (lf 954862087049461892)) (node (lf 135801968418983) (lf 1134992876326060048) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 1008900880974069804) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 1130504673351368752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044026257412) (lf 864780749122306076) (lf 9003056061838852423768) (lf 88255274414894044026257412)) (node (lf 12953559197) (lf 95668115193886) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 8855337980866691924032) (lf 16980353181) (lf 16980353181)) (node (lf 115457101795695841518534718) (lf 1071984265065775208) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 6789140486433576091660) (lf 13221568645)) (node (lf 61026184060943) (lf 1135002771931029550) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 15033172046) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1130538755527983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3318163) (lf 8560181044298291658772) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 1080980466318344259) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933395) (lf 9297978755151535980574) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 882790749182656534) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851398) (lf 139646432993296) (lf 9002839867066505691184) (lf 963870386419851398)) (node (lf 466999) (lf 963865983540641808) (lf 466999) (lf 466999)) (node (lf 6510288969) (lf 7896026214343152943150) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323415) (lf 1130538758212337712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1035923583015338118) (lf 1135014318951071772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228243487) (lf 112161729380396) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 9298167925027583557696) (lf 17114587351) (lf 17114587351)) (node (lf 8523620417) (lf 1130538762775740532) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9002839847275296391180) (lf 9597689991)) (node (lf 131403519221903) (lf 918839882200670272) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490495625) (lf 138554572243056) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 1130512367516958732) (lf 16040960235) (lf 16040960235))) (node (node (lf 95668115988618) (lf 3424633) (lf 8707908120375079010326) (lf 95668115988618)) (node (lf 134702322573461) (lf 1144037459110920259) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 9298239963929923944478) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194609) (lf 891802896575283236) (lf 7584194609) (lf 7584194609))) (node (node (lf 14832345229) (lf 13087719478) (lf 8781713125362212110384) (lf 14832345229)) (node (lf 516139) (lf 1080969471201902608) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1080959575597367342) (lf 2056413) (lf 2056413)) (node (lf 7986815065) (lf 1130512371275055172) (lf 7986815065) (lf 7986815065))) (node (node (lf 3825508361) (lf 1008913529518686238) (lf 3825508361) (lf 3825508361)) (node (lf 106115691389105) (lf 131953073193006) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 8265096220299510841420) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 6051207670890045292552) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 6789140487533087719438) (lf 9740205138888510980100)) (node (lf 3288719377) (lf 918844288233209928) (lf 3288719377) (lf 3288719377)) (node (lf 12249052438445024641036) (lf 9298023790048298139676) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091627) (lf 828747553117241358) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 1597456) (lf 8560118002699601379364) (lf 14161436819)) (node (lf 31339772698647) (lf 12214255632) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 7896071249239915102252) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 1130511269750145062) (lf 16443662515) (lf 16443662515))) (node (node (lf 15101075613) (lf 15033983072) (lf 9076861034940148318264) (lf 15101075613)) (node (lf 1400987) (lf 1144052852273938448) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 1008905279020580916) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 1130531063107223622) (lf 2072827) (lf 2072827))) (node (node (lf 1417261) (lf 94568939372588) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 116560447045686) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9372026976508780085344) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 8560036922513145774088) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1106053) (lf 3277077) (lf 7305703361494888349704) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1008900885470511148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 139650191573046) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 698136016694919176) (lf 6778560549) (lf 6778560549))) (node (node (lf 13422895238) (lf 3293511) (lf 8560036925811680657422) (lf 13422895238)) (node (lf 3288702993) (lf 1135017070347386952) (lf 3288702993) (lf 3288702993)) (node (lf 15906480331) (lf 9298077833243826683932) (lf 15906480331) (lf 15906480331)) (node (lf 130307900154029) (lf 1130512367651176462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645083369476) (lf 94562496643088) (lf 8560262117887677497380) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 14362001424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 7822320301741961707564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157))) (node (node (lf 15033958558) (lf 16912449603) (lf 8707836088069808390212) (lf 15033958558)) (node (lf 4362575925) (lf 105563585773596) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 9298167918430513791028) (lf 6241755165) (lf 6241755165)) (node (lf 8389566573) (lf 1130538759688732742) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 872488965) (lf 3195173) (lf 8707754990291166740488) (lf 872488965)) (node (lf 130304812884133) (lf 95662746656814) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 138551887888456) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 972862740790706184) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3473749) (lf 9002983963562884136974) (lf 42334217805837)) (node (lf 131954281685166) (lf 116553870327875) (lf 131954281685166) (lf 131954281685166)) (node (lf 15101173961) (lf 7379481342685233922078) (lf 15101173961) (lf 15101173961)) (node (lf 69826572574799) (lf 1130522263658627092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256777044238822162438) (lf 116553870237712) (lf 8707745999584586399782) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 819749693805658128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 9371909854331165917228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 972874286937866288) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1026915284114751620) (lf 89620667285532) (lf 9076861061328427384936) (lf 1026915284114751620)) (node (lf 12684992669) (lf 10603839518) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 9371864829330008408128) (lf 8523620447) (lf 8523620447)) (node (lf 1148555359906676926) (lf 1130538761970434152) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 8560036924712169029644) (lf 13221666949)) (node (lf 91277957880799342247591950) (lf 1080962874132160564) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12101532535098123534404) (lf 123159530176596) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 925801) (lf 698140415009931276) (lf 925801) (lf 925801))) (node (node (lf 43431850270731) (lf 3514795) (lf 6125057705276382412822) (lf 43431850270731)) (node (lf 64324987412517) (lf 1080981565829988387) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 8265060166213724373022) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1062934734277804054) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302683) (lf 10603749406) (lf 8560181059691454447664) (lf 1302683)) (node (lf 106115288719541) (lf 900818886352863248) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866671304) (lf 8855301942174068244526) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050111280365750) (lf 972878684984377400) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 2617548809) (lf 783715955963707422) (lf 2617548809) (lf 2617548809)) (node (lf 12953575583) (lf 131952938975276) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 7822338331533634011208) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8389533761) (lf 5534662808028219293704) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8560262104693537964044) (lf 11208351879)) (node (lf 8781505959783715651750) (lf 1008911880586788928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15638012041) (lf 8264852999531353325596) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 1062934733606715404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 3391869) (lf 8560036937906308562980) (lf 26939175854089)) (node (lf 134702591025317) (lf 1144046257687216240) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 783720898397323308) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194345) (lf 1130533259848810532) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 13423370312) (lf 9002893914660080746552) (lf 10551960982613777399830)) (node (lf 1548467) (lf 954875276826345488) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 8855392014166615818286) (lf 1826971) (lf 1826971)) (node (lf 958521) (lf 1130531062973005892) (lf 958521) (lf 958521))) (node (node (lf 7046832137) (lf 1135014319085289502) (lf 7046832137) (lf 7046832137)) (node (lf 12953559217) (lf 112162266251316) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 1008923970718318670) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 8707538817509052563464) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 9002803816279254106120) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 1080958476085649452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 738675560167014408) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3391821) (lf 8560081961807954444302) (lf 11476770955)) (node (lf 62125695672337) (lf 954875276826345539) (lf 62125695672337) (lf 62125695672337)) (node (lf 15906480325) (lf 1134992876326469660) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 1062934733740933134) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626117) (lf 107214061027344) (lf 9076861023945032040484) (lf 99516339626117)) (node (lf 135802102669491) (lf 17046683664) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 918828887218683948) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 1071947981182058534) (lf 8389566517) (lf 8389566517))) (node (node (lf 352291) (lf 17047249022) (lf 9003056050843736145988) (lf 352291)) (node (lf 4094074909) (lf 116558702215196) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 963870381587415094) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 1130533263338471512) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 8781695088973470040072) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 1008901984982138926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035945575395639430) (lf 117661435084876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1062934733338279944) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3424599) (lf 8781713106670514438158) (lf 112711552835723)) (node (lf 3557187603) (lf 138546787237955) (lf 3557187603) (lf 3557187603)) (node (lf 15034056904) (lf 8855220868584682405918) (lf 15034056904) (lf 15034056904)) (node (lf 69826438291535) (lf 1130534358286712852) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118208171532423) (lf 131952334995472) (lf 8781623047872106397734) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 954857684640038928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 9298239971626505338924) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800691) (lf 1130531061630828592) (lf 8523800691) (lf 8523800691))) (node (node (lf 3691372583) (lf 1008892084880957468) (lf 3691372583) (lf 3691372583)) (node (lf 4362592311) (lf 131951999451166) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1135012667535769664) (lf 6376054815) (lf 6376054815)) (node (lf 8523849825) (lf 1130537662727225452) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1543577607) (lf 3473717) (lf 7969786150348663422988) (lf 1543577607)) (node (lf 97318524510375) (lf 1008906378532118582) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270279) (lf 123159664394326) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 792710503452598284) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43433863667727) (lf 3309923) (lf 8560036930209727168534) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 1080987066810892384) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1080950779504345118) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 747687708499165220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478020865789331144716) (lf 11678277678) (lf 8781623053369664536624) (lf 10478020865789331144716)) (node (lf 12416630964) (lf 864791188308672528) (lf 12416630964) (lf 12416630964)) (node (lf 1007709) (lf 8855337970971087274030) (lf 1007709) (lf 1007709)) (node (lf 974965) (lf 1062950677531951160) (lf 974965) (lf 974965))) (node (node (lf 7046832167) (lf 900827138461597726) (lf 7046832167) (lf 7046832167)) (node (lf 17114325175) (lf 100067235512366) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 9298113886230101524552) (lf 1843421) (lf 1843421)) (node (lf 794689) (lf 7305550239107557474312) (lf 794689) (lf 794689)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 8781713105571002810380) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1080971125838446656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 8264925057125391384604) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 1098963530625744908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225005488064806924) (lf 3359103) (lf 7305703376888051138596) (lf 1225005488064806924)) (node (lf 9002857885867424759972) (lf 1144052852273938499) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 8855220876281263800364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 1130538757407031332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12819095703) (lf 14228414548) (lf 8560262128882793775160) (lf 12819095703)) (node (lf 1564851) (lf 131948912164880) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 9371954891426951331886) (lf 2056395) (lf 2056395)) (node (lf 860249) (lf 1130534361507938372) (lf 860249) (lf 860249))) (node (node (lf 90068884478223274941366282) (lf 783720904101576748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1144037459110920270) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 9002839845076273135624) (lf 1597575)) (node (lf 130303739125925) (lf 1144008874291871788) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 138551351017536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 792718755695558664) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3539277) (lf 7969822180245194080270) (lf 13624500363)) (node (lf 62126769446929) (lf 1008918479804039244) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854107422429315212) (lf 8855446047466539712540) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 698140415546802196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810733704834072708) (lf 109955994902544) (lf 8707655927592038826022) (lf 810733704834072708)) (node (lf 135802102669479) (lf 918820090991050768) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 9298077842039919706156) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 1130538757541249062) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1466531) (lf 878296495806578716) (lf 8707908146763358076998) (lf 1466531)) (node (lf 8389107741) (lf 138548935098396) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 8855446061760190873654) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 1130538760896692312) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9076861008551869251592) (lf 9463472261)) (node (lf 1433647) (lf 1080959575597277230) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 139651667968076) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1098963530357309448) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 3440987) (lf 6789149498030877360148) (lf 112711552966797)) (node (lf 16308936883) (lf 963886874261880867) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 8264952079822667284510) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 792718756635082774) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963857191810515078) (lf 138546787147792) (lf 8560118009296671146032) (lf 963857191810515078)) (node (lf 3825655861) (lf 864786790262095888) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 7379517380278345973806) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 1130534360165761072) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005338427527) (lf 1080971123422527516) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309039) (lf 98967589650476) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 9371900858127027437632) (lf 15101321431) (lf 15101321431)) (node (lf 1040449) (lf 1130537662861443182) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 7969822179145682452492) (lf 4764852231)) (node (lf 97318524477583) (lf 1144014369366499382) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 131956428636256) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 828747552983023628) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 783713206178758790) (lf 3285391) (lf 8560117995003019984918) (lf 783713206178758790)) (node (lf 134702591025331) (lf 1135030259721961539) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 9371909846634584522782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211049) (lf 828752501791981604) (lf 7584211049) (lf 7584211049))) (node (node (lf 85837127663780156267462668) (lf 12080144436) (lf 8781695110963702595632) (lf 85837127663780156267462668)) (node (lf 499755) (lf 1080963973643681808) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 954858784151945262) (lf 1827037) (lf 1827037)) (node (lf 974953) (lf 1130537659237564472) (lf 974953) (lf 974953))) (node (node (lf 3825606693) (lf 954849988058832926) (lf 3825606693) (lf 3825606693)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 9372026963314640552008) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 7305577260705321746440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1140924421) (lf 3195205) (lf 7969669057857863204878) (lf 1140924421)) (node (lf 26941189365777) (lf 1144019869408149568) (lf 26941189365777) (lf 26941189365777)) (node (lf 1679437) (lf 9297978754052024352796) (lf 1679437) (lf 1679437)) (node (lf 59930162339885) (lf 747682759824424974) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10134659219) (lf 3506559) (lf 8781442902787499622436) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 11543085072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8264952087519248678956) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 828753601303609382) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953313437) (lf 15033172003) (lf 8781695115361749106744) (lf 12953313437)) (node (lf 1466539) (lf 1144037459110920208) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 9298023803242437673012) (lf 6510321749) (lf 6510321749)) (node (lf 13872483031964266987576) (lf 1130522267014070342) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 11745452171) (lf 900827139401121836) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9372081013107238862932) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 8707745983091911983112) (lf 1335443)) (node (lf 130304007577765) (lf 864786790463569966) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217785703672605851654) (lf 116561655005256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 882790748243132424) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582155) (lf 3539279) (lf 8707745986390446866446) (lf 24740152582155)) (node (lf 132504104607917) (lf 1135019269370642508) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322920480632667160590) (lf 7527046288075924013086) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298240007368016167084) (lf 828747553519894548) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087519248516) (lf 112163272884240) (lf 9002839861568947552294) (lf 954862087519248516)) (node (lf 135801968418967) (lf 963857187447488528) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 1135001672419491884) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705544077493) (lf 882802294390292528) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517413499013) (lf 864776894858919964) (lf 9076843038133824847960) (lf 99517413499013)) (node (lf 16980123837) (lf 98966650126366) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976408625308) (lf 7822338327135587500096) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204310388959) (lf 1130534363923857512) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 9002749775282748817420) (lf 10000375941)) (node (lf 61026049810447) (lf 1135014320159031342) (lf 61026049810447) (lf 61026049810447)) (node (lf 57730333745221) (lf 16107044942) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 698136016963354636) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 3375457) (lf 8560262109091584475156) (lf 918828892453707914)) (node (lf 1482805) (lf 1135023662652096579) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 864777995108745246) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 891797948437413910) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7896026205551422750854) (lf 139651063988240) (lf 7305793455477668479024) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 1008901980485435408) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 8264961095818015064110) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323383) (lf 882806692436803640) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1035927981061849222) (lf 1144003926019784732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341871) (lf 11543363628) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 9371954901322555981888) (lf 14967038111) (lf 14967038111)) (node (lf 1024113) (lf 6124949611188743929864) (lf 1024113) (lf 1024113)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 7305793435686459179020) (lf 10134560903)) (node (lf 131403384971431) (lf 918841539252813888) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906181) (lf 139654083887216) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 972862741059141644) (lf 15906726091) (lf 15906726091))) (node (node (lf 95668115988614) (lf 3449251) (lf 9076861016248450646038) (lf 95668115988614)) (node (lf 103916265447589) (lf 1144037463741677664) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 9372026940224896368670) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161841) (lf 972867689868099620) (lf 7584161841) (lf 7584161841))) (node (node (lf 8117414155484147122316) (lf 12886237248) (lf 9003074054247129382960) (lf 8117414155484147122316)) (node (lf 1007679) (lf 1135012667535654928) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 1135002771931119662) (lf 1810587) (lf 1810587)) (node (lf 7986815033) (lf 972885282054144068) (lf 7986815033) (lf 7986815033))) (node (node (lf 7046897701) (lf 1080950779504255006) (lf 7046897701) (lf 7046897701)) (node (lf 12953575609) (lf 138550143057966) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 8265105227498765598796) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 6124994647185017716744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9195012228) (lf 3162439) (lf 8560027918612425900046) (lf 9195012228)) (node (lf 7583703087) (lf 109962102161480) (lf 7583703087) (lf 7583703087)) (node (lf 12249124496039062568972) (lf 9371810766343270563868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873101) (lf 1130504671069667342) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 85766403489808) (lf 7305793448880598712356) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 12885426192) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 8265006130714777223212) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 891803996086911014) (lf 16577880275) (lf 16577880275))) (node (node (lf 12886196380) (lf 16107462768) (lf 9076897063737167347768) (lf 12886196380)) (node (lf 2056363) (lf 86871887822876) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 8265096207105371308084) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 1062958374113345606) (lf 2089211) (lf 2089211))) (node (node (lf 26941055082509) (lf 107213927071788) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412161093) (lf 117659958689846) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 9372081019704308629600) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 8707610875103090622472) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1138821) (lf 3293461) (lf 7969786148149640167432) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 1008900880973979692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713432342661) (lf 109964048269376) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 698139315229851656) (lf 15906709733) (lf 15906709733))) (node (node (lf 13422895236) (lf 3342663) (lf 6789194530728616263694) (lf 13422895236)) (node (lf 7583703085) (lf 1144024269602144328) (lf 7583703085) (lf 7583703085)) (node (lf 13758980237) (lf 9371864809538799108124) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091621) (lf 972862741193359374) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339626131) (lf 107213926793232) (lf 8707836070477622345764) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 15033171984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 7896107278036934131756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566579) (lf 1130531060959739942) (lf 8389566579) (lf 8389566579))) (node (node (lf 15033958556) (lf 16913031292) (lf 8781623064364780814404) (lf 15033958556)) (node (lf 4362575917) (lf 109961632350236) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 9371954894725486215220) (lf 8389369885) (lf 8389369885)) (node (lf 8389566557) (lf 1044953871208480856) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 8560262102494514708488) (lf 1409359877)) (node (lf 130303739076749) (lf 107214061289518) (lf 130303739076749) (lf 130303739076749)) (node (lf 963880284776317062) (lf 139651399532616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 1130522262853320712) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 8707908115977032499214) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 117653516173379) (lf 131954281685164) (lf 131954281685164)) (node (lf 16174915785) (lf 783713201815928862) (lf 16174915785) (lf 16174915785)) (node (lf 69826572574767) (lf 1044920335634071572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291965446) (lf 116561319460880) (lf 7969885243834116915238) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 864785690750451728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 8855446056262632734764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 972874284790382640) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026919682161262724) (lf 85767142006812) (lf 9076897090125446414440) (lf 1026919682161262724)) (node (lf 16980091053) (lf 116558836432926) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 963875879145553984) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 1071986464089030764) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 8781397853597086302220) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 1144013272338382900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490512069) (lf 131955623329876) (lf 13490512069) (lf 13490512069)) (node (lf 860233) (lf 738675560435449868) (lf 860233) (lf 860233))) (node (node (lf 25840603766799) (lf 3539297) (lf 6493992586751244533782) (lf 25840603766799)) (node (lf 31339638464533) (lf 1080981565829988419) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 9298077834343338311710) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 1071941933532561430) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 13087522846) (lf 9076689893756261417008) (lf 1269907)) (node (lf 105565532897460) (lf 918833285130780688) (lf 105565532897460) (lf 105565532897460)) (node (lf 778333) (lf 9298023799943902789678) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 1130522266074546232) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7046750245) (lf 783713201077731358) (lf 7046750245) (lf 7046750245)) (node (lf 17114341567) (lf 138550008840236) (lf 17114341567) (lf 17114341567)) (node (lf 15101321433) (lf 9371864833728054919240) (lf 15101321433) (lf 15101321433)) (node (lf 8389402689) (lf 6051171642093026263048) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 9076770938758344933388) (lf 13355835527)) (node (lf 8781442908838841073806) (lf 1008911876090257472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906121) (lf 7527046286976412385308) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1130533258238197772) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 3416479) (lf 8707610890496253411364) (lf 26939175837705)) (node (lf 134702591025301) (lf 1144046255204073539) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 7822203208151649861676) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074417) (lf 1071946881670430756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 13690830915) (lf 7969885253729721565240) (lf 10551960982613777399822)) (node (lf 1548459) (lf 1080976068271767568) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8855401021365870575662) (lf 1728715) (lf 1728715)) (node (lf 7852597337) (lf 1062957274601717828) (lf 7852597337) (lf 7852597337))) (node (node (lf 7046897673) (lf 1144003926154002462) (lf 7046897673) (lf 7046897673)) (node (lf 12953526449) (lf 12080234548) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 1080981565829988430) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 6125057697579801018376) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 9076590792574226530312) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 1080971124496269356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172896167502018) (lf 117660629778496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1130493675550572552) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3440973) (lf 8707655914397899292686) (lf 13624254603)) (node (lf 4362477585) (lf 954875284275494988) (lf 4362477585) (lf 4362477585)) (node (lf 13758931085) (lf 1144000075715428380) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091565) (lf 1130533258372415502) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670533) (lf 100060054863888) (lf 6789194543922755797030) (lf 117108525670533)) (node (lf 105015777091751) (lf 774704900767711248) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 7822338316140471222316) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 1130534359494672422) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351843) (lf 734173611149213724) (lf 9076861041537218084932) (lf 1351843)) (node (lf 8389107765) (lf 117658213859356) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1008906378532208694) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703804) (lf 1071975468972752984) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 9003056017858387312648) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 1008901980485607470) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1130533257969762312) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3539287) (lf 9076861011850404134926) (lf 95118293049477)) (node (lf 7717953587) (lf 138551552344142) (lf 7717953587) (lf 7717953587)) (node (lf 16107798728) (lf 9297942726354516951070) (lf 16107798728) (lf 16107798728)) (node (lf 61029808201775) (lf 1130537656821645332) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 118209782210711) (lf 131948912074768) (lf 8707908129171172032550) (lf 118209782210711)) (node (lf 1515577) (lf 963864884028997648) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 9372026947921477763116) (lf 5973401685) (lf 5973401685)) (node (lf 8523800663) (lf 1062946279485440048) (lf 8523800663) (lf 8523800663))) (node (node (lf 88859811120685952352403462) (lf 1008913529384468508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 138549069316126) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 1144019866924728384) (lf 8523604047) (lf 8523604047)) (node (lf 8523849793) (lf 1108015261108060268) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 8560081960708442816524) (lf 2617319431)) (node (lf 97318524510351) (lf 1080963973643788342) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012103) (lf 131955757547606) (lf 15638012103) (lf 15638012103)) (node (lf 131957033582820) (lf 792718755963994124) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81605370723237347941498886) (lf 3342691) (lf 9002803823975835500566) (lf 81605370723237347941498886)) (node (lf 93091568025198314593222676) (lf 1080987063388209219) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1134993975838097438) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 1130494776941264932) (lf 1974385) (lf 1974385))) (node (node (lf 10478164980977407000588) (lf 11677491246) (lf 9002983982254581809200) (lf 10478164980977407000588)) (node (lf 12886417590) (lf 918834384642424848) (lf 12886417590) (lf 12886417590)) (node (lf 778315) (lf 9298059828740921819182) (lf 778315) (lf 778315)) (node (lf 7986913385) (lf 1130533261190987832) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825524745) (lf 89620801503262) (lf 3825524745) (lf 3825524745)) (node (lf 12819226783) (lf 105564793733166) (lf 12819226783) (lf 12819226783)) (node (lf 1843417) (lf 8855446071655795523656) (lf 1843417) (lf 1843417)) (node (lf 7584096321) (lf 7969633025762309292040) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 9076861010750892507148) (lf 7305658333200028598407)) (node (lf 1450033) (lf 1135012670153392192) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 7822230220953321111580) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 698140415144149006) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225005488064806920) (lf 3383707) (lf 7969786163542802956324) (lf 1225005488064806920)) (node (lf 9002857885867424759956) (lf 1144052856904466556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 9371729710346070769708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177905) (lf 792724804284579878) (lf 16175177905) (lf 16175177905))) (node (node (lf 12819095695) (lf 14227767363) (lf 9002983986652628320312) (lf 12819095695)) (node (lf 1564843) (lf 138546787237904) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 8264961099116549947444) (lf 1663131) (lf 1663131)) (node (lf 860217) (lf 1130537660042870852) (lf 860217) (lf 860217))) (node (node (lf 11745468587) (lf 878297596391964716) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 138550545711156) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9371909876321398472788) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 8560027915313891016712) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 7305793433487435923464) (lf 1204363)) (node (lf 130303739125901) (lf 1144008871808360492) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 139650862661696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1130500272620437512) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 8560117990604973473806) (lf 7453250302387237781643)) (node (lf 106114751783085) (lf 1080976068271767619) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 9298167905236374257692) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307497500845) (lf 738675560972320788) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954848892909928580) (lf 109962102112272) (lf 9002803832771928522790) (lf 954848892909928580)) (node (lf 135802102669463) (lf 85767141687312) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9371864818334892130348) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 828759092217905179) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351717) (lf 783715955829489692) (lf 9076861042636729712710) (lf 1351717)) (node (lf 12953559221) (lf 139648446742556) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 9298167919530025418806) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 1062977065811017832) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 7969633027961332547596) (lf 10000343173)) (node (lf 26941189316623) (lf 1080971124630487086) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745223) (lf 14227767374) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 3473755) (lf 8560117993903508357140) (lf 774704907278172292)) (node (lf 12282388627) (lf 963886874261880899) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 7896026205547059920926) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 828747553654112278) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419851410) (lf 138551552344080) (lf 8707691961886615994416) (lf 963870386419851410)) (node (lf 4362543159) (lf 900815587817930768) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 7527091332868290822190) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421687) (lf 1130537658700693552) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819750800901554310) (lf 1134996726765027356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309023) (lf 100067101294636) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 9371909865326282195008) (lf 17114603743) (lf 17114603743)) (node (lf 8523751521) (lf 1108016360619688046) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 8560117989505461846028) (lf 4764917767)) (node (lf 131403519221927) (lf 900825483422752832) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564270277) (lf 138553498501216) (lf 14564270277) (lf 14564270277)) (node (lf 131957033566408) (lf 882790748511567884) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 86871016292486) (lf 3482023) (lf 9076626829067826954262) (lf 86871016292486)) (node (lf 99517816152213) (lf 1135030264486920288) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 9298167906335885885470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210993) (lf 1130504672546062372) (lf 7584210993) (lf 7584210993))) (node (node (lf 10537312397) (lf 12215148598) (lf 9003056039848619868208) (lf 10537312397)) (node (lf 1007677) (lf 954868679756480528) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 963865983540903982) (lf 1810643) (lf 1810643)) (node (lf 974937) (lf 1130538758749208632) (lf 974937) (lf 974937))) (node (node (lf 3288637449) (lf 954870333990141982) (lf 3288637449) (lf 3288637449)) (node (lf 4362543153) (lf 117659421818926) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 9372081006510169096264) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 7969660047360073564168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899020805) (lf 3227973) (lf 6125057700878335901710) (lf 4899020805)) (node (lf 62125695688749) (lf 1144019866924638272) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551661581) (lf 864776895597117468) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1130494775464869902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 1335312) (lf 9002803831672416895012) (lf 12013707411)) (node (lf 1499191) (lf 11677319184) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 7527091331768779194412) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 1130504672680280102) (lf 16577896691) (lf 16577896691))) (node (node (lf 15100797085) (lf 15033720928) (lf 9003056044246666379320) (lf 15100797085)) (node (lf 1466523) (lf 1135039055815114768) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 7822320306140008218676) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 1044943975603830854) (lf 1024123) (lf 1024123))) (node (node (lf 15772016811) (lf 918828892922937388) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9372026971011221946454) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 6789149491433807593480) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597587) (lf 3473695) (lf 9076680864566774104072) (lf 1597587)) (node (lf 103915728511117) (lf 900827139535339566) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 117661166649416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1130511267736879112) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 3375445) (lf 8560181040999756775438) (lf 24740957921293)) (node (lf 105564995961004) (lf 1144026466477916236) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879339945998) (lf 7895981169550786134046) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855504637150434525356) (lf 1130504671472320532) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 10939383824) (lf 7305793449980110340134) (lf 1237015)) (node (lf 135802505322663) (lf 1134993975837704208) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 9298113870836938735660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 1130511270421233712) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 125906229502117) (lf 918823944650850332) (lf 9076861052532334362712) (lf 125906229502117)) (node (lf 12685058221) (lf 100066161770526) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7896125303430559924288) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 1099005862830047336) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 6494001588452941152268) (lf 11074117765)) (node (lf 61026049777679) (lf 1144009973803499566) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 16912449614) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1130481581190922252) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 3408225) (lf 9002983966861419020308) (lf 7527046286980775231620)) (node (lf 31339638579237) (lf 1135023667417153620) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 7896071241543333707806) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 1130522263792844822) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 237595) (lf 10940022812) (lf 7969876242132420296752) (lf 237595)) (node (lf 4362543157) (lf 1080959575597105168) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764553) (lf 864786791201767470) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 1130511270958104632) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322024707295297670) (lf 1144000075715338268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 116559775957036) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 9298239982621621616704) (lf 17114587295) (lf 17114587295)) (node (lf 1024097) (lf 6493884492663606050824) (lf 1024097) (lf 1024097)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 7969876222341210996748) (lf 11208302727)) (node (lf 131403384971407) (lf 105558351306816) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 139654889193596) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1130522263121756172) (lf 15906726059) (lf 15906726059))) (node (node (lf 783713206178758790) (lf 3187075) (lf 6494001601647080685604) (lf 783713206178758790)) (node (lf 103916265447573) (lf 1135039058432458864) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 9372080983420424912926) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107241) (lf 1044925283906158628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 12885450816) (lf 9076861030542101807152) (lf 1302559)) (node (lf 417835) (lf 1144019866924613648) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1144009971320078382) (lf 1827027) (lf 1827027)) (node (lf 7986683961) (lf 972885279906660420) (lf 7986683961) (lf 7986683961))) (node (node (lf 7046733833) (lf 1080971123556745246) (lf 7046733833) (lf 7046733833)) (node (lf 12953575601) (lf 139649654702126) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 9371909871923351961676) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 7231799291609604079624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 6494001589552452780046) (lf 109960357789828)) (node (lf 35737416622097) (lf 109964249645128) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249124504285601153036) (lf 7822320292945868685340) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873069) (lf 882790748645785614) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 89620801110032) (lf 7969876235535350530084) (lf 1220629)) (node (lf 65424767508503) (lf 13690830864) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 8855301941074556616748) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1130512369261789222) (lf 16577880243) (lf 16577880243))) (node (node (lf 15033680028) (lf 16107044931) (lf 7969885260326791331908) (lf 15033680028)) (node (lf 2056347) (lf 94568469331996) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 9298113875234985246772) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 1130533262130511942) (lf 2056435) (lf 2056435))) (node (node (lf 59926672416805) (lf 954870334929666092) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926090784102505085681668) (lf 123157516910646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 9372081028500401651824) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 9076545756577952743432) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p32465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbdc1a7530781e60492982c15702f94c0e0b580d6a603095492b52ff8bca179c01044938926104a977c60b25dd4bf628a8570a5f7144c09c52f982ae00f405c52f7849e084c04881f8a5c3014497052898df60e0218fc31b063e0e02465c8e1119617523c5c69b0d3e1e2c94452f58fda01ea979c6310892182c329487590ea01ea978c65b0d3d4bbe224864ca5db0c540de52eb8cb61b1a974c6df0c5a1b1a973c80f10354a5e0fb838090eb4a5c43a52e58056149a971c63324c14b861f6862909f2107a96fc42f01094b762f486cc8a4f0fac30184cb08051496292855f0a4d488e0369222a5b712f429152d9899a100a365c3f30d954b5e1f3817ca5ab13ec60f432b8c5213fc20f432986520db419552d38c12194a3fdc8d90ff54b460048005026523560028134884b0fd4212480b91aa202a214c46701090bd6033842885e30bd41b282f0a3f301b48fc52cf8a1e1092966c4590c161932965c55b0aaa0f343d1413b806a01f400780ba826f04ec0088136a593063c01f81a08e530d0c5f147238e52176c39152c791d220e646b88389b671c343878db2a58b07ac12344dd89ba15c2045c08b016d4b0e37b8720a5830c441868380a1430f24191509ba142426a855c0f50269426e84a90970ece426a850d0a10ee61da485250a1a1421dac85552bf8ede428295ec0a319014aee07a811aa573044417752b7811602ea95ad1d707021bfc15d474b8dee1c923a3c7470bc61d2a0dfc63d037d12061e18480a56703640f8808b0461215e46e8856a5631ccc3978c04a55f08ac11981f101714ab63a2874306421482955c08b01714aa60a48143017112fe25f8702a54f022c06b52a5832607c401052a3802617ca8d0c62b083b0fb420e517da2fa1da43b39170a2fb45f43b991a0a5430fb402c841ea53f0d2c85b529d85620e023a9c7530ea245b294dc1910c7217ca94cc3690ae14a5e47087ec90fb21f446f87eaa4ab004492a529583de098a451c8dd11454a4e2f9877f0dfa15c246dc62d0c9d1f8e3f188da88030fac200529191be21f2947c05d00fd4a365828afb02422bca37cc77f0df14a2e36381ef07014a2610983808df31be42b8528783de024406a52858e361e42941c0f5022d1e96236857708f503062df83d30f4902f605e800701814a063be85bb0e7e1e8a93fc7a1062a09aa93ec141077603340b3527b8e2e1c442f947938efa0f1c2db87a30c6a0e742c687930cb649aa93cc5b724ed12060f7829704d111f623e854b090149de3be83c70f4949d628291f5a3ea2072938d2710f5237ea939cc5518ae49c63d58c58a4df315462b87c5182149b62cb8792a4d71dec3c887930dee183c2f9411d85361bca08cc11900120472043c18f0072185c17281a6810b021c00280848faf011420847d580061f5c3ea52698cc211ca216c06b07ea147431d842ca4cf0f443d352658c1a1942930c19124c1498e1fa923ca4c30c4c0de525f879a1e8292ec1910c7e06ea403c4e50a811f7e3ef8806a4b71ba406e44e7832206f226dc4db09ce15c292cc5c10305495e0c886330375495600b80d6a4a70ae41c0525187ea113c318842aa49f0ac4192524d832206ea3d3c77d0f4d490e12a9242884f0fd4213524b87e6063c0238020a49312f42b84e939d263a442b852478c32011c2094879917621e2922c6f1054906de0c881b6904b2384412524382d6036a288c6f70e91109e288844d084d4906227923f8c6248ca91ec511089a10aa91dc0f70701025e0a48096a473094c1268380a46f024c06b523587ea109a919c3f5085148c631b922f8c7e0992911c3f5244548b62d385b11a3534c63df8d30a42f0f0c1f44819a42e2062915c49b24531f9440f52278efa1e92912c77d037e18e431e87a6a44718fc21452218c7a06f290fc0f90265487607a8132a4372e840bb8b84a433052c0c34897912e485e47788bca42b17a4390521383de09a2908c59109dd483e1fa842ca41b05e40bd8b7ca4170fd431f842ca413064431f81bea40f0e641f45205897a13ca8f8d1f11761480e43b87f791b21fda428c8ef112d201646a88048fd31fa442852018b1a47fe1d191fd8ef61e4a8fdc8e110e947e631f81bca3ef22f4454c8ef1151226e40788be8fcb1f9444d483791ce20da8fac7e3115947ce5d88c1723e305d45cb51ef8732474a8f6c84b11ba20423d0c77d0f4147ae0a2814901ad47a63229154a3cf19140cc90f0a3cb196c34e51e38c6a1b0a8f0c4850ae1477e0f782648caf18bc32646558caa175c32b51dd8bc617a436151db8bae176436151d98c6a1d128ebc193032a0e028eac54b1006127c3f4889ca3a707bc11751d188e215c28e7c77b074e1a643ca51cd875a20aa8e5c0c30fca200407651c990d2203e473880e909321a44738848a38f0fdc1fc8570922f246448b8020a38b14bc25b84d6a3870e4c2c391b0a38302cc0ce8230a37f0b448dd51bd856246ee0f7839f070146e609f858702a134d6152822e91930ebc1d68d3490570aac18346cb8c2a1052364c8df1055037636485e10d95036e06d800f01b921be3f4886e908b1fa442247d38fa623242ea48f391e6210646b8840907b23bc41e51b7897a13c2472c8e711c946d643391b391de2062410c8c5104123b647788ec8fcf1f9c40a51b1827e027c0a991af81da46b640788e70ffd) (ReplayFast.packedGroup 6 0x4434043876723554c260798089005a0fb49a5933e97fb118c0424127810a049c231919e824f00dc093935921b9049e01b934d2266049c8cb806100fe11549cd91a4824f00dc9a691330c562ff4042842f267e221c41883e726a242bc0298127261206bc11a84ab0549049e01b934d226618ac5fe8085085e4cfc443883107ce4d448578185024e4c2402981af047e1ba48d44bfd8a56047c20c852509f644cc8bd832905f62ff2093c52b023e10642928037269a44cc31584fb26a242bc0298fb11f5e4c4c0428011085e4cfc4418887101620c4093917b07ce0a940c382a7046a0f3c0f783a502ae06bc0b9826d04620e0417b85bf23ba0b8c15d535180b601f49a89133010a00e488681c708ca46929a8c05b04aa4d429d0c03b08be02029cfc01702354e7612d80d8a737071c886803900f920161308804a67f015c99f43218c7a0c84288408d8cbe02329ccc4750d354e5e1e083e8a63720e4419405580aa4c8c11d931aa72b07dc2f944eb89d6105a9c9c663011b02340fc53918a66313a901c5ff011200bc10080a7240610029c7c62d0c0e1b7c327538d8dce236a9c5c609262d4e261e68380a70f052c9c2c5c102fd4e0e2c6878c824f0bec5828127035d4e0602e90aaa6ff0b9c276537d8b1213ba9bdc60308054dd627e90f8a6db0d8c19653698076182c20953298c5e194a956c03b26d94a1615980fc9a73355c0908d3896e718bc9944b5596aa04845b948e191c243ec87081cd21d117462e88400a4ff017c46f46cb89d61b2a912c0612469486e3a48743079647362df8172a36311c404b47d18fa221ca477c533183d239e308841291c3238487881c921c923860e881e321bd237e12b88058c724932001c805000510ae31f842a91bb18c4215478b8c1e1e2a46cc63d2559235e02d9232919f0f3493f48cd872246c2462c43925a9230e0c8922491770fcc9ba46d380b601f233cc6d30cf10cae1f6832a8ea71d3c3a948b98ef64a123c9c79324f122de906921a82a304fc0a84161828205820b3c14102cd1e263bb8788833706240cd4153827e054a0aac13f02a9053609f814c829f04fc0a743ff87d60ffa459c331239905a60a0816882cb05040b241638282058a0d7c18b035d107e1f6841e8f371de43cd4871887a4da242cc87110b1208e4388822902f21c440b480390e2200a449c8c51185219646288928fc321943f047f190ca1fc23eec8bb0fb9221645d88849123235c448488991ae2222400c8d71001212e46e884a90bf239c42f47db91ce1f6a446c8e711192186477886090a723bc42941ed91b207b23fac8e10fe91f4646f87d08bab233c2ea48b1919a17522a9c8b90aa5218e45b855290c322c42a9485f9166154a1b0c86306c1217642f8360906721841b047db90ba0d820f6c83303d9000e3ed80028fb31f6400147d18fa2000a3eec7dd00051f863f08002a6f318dc212532380aa4c8a9bbc05d261d4b8621c92e085eb0fd417a44bf8efe12fa8d0c059234149a61fb9268a4db1dec936527d8b6249f23ebc3f30fad109e0358426a4c301a4930526380d6498a932c63324c903f60a380fc8e071dfc38141f9832607e23cfc77d0f3d1e8e3be87a2837306440dc447387ee11ca0aec14302b906a60c781a8834f063c0d341a3831e068a0d2c18f034910461f98410882f0fcc20b46658f0219923c8c77b0f211e3e3bd878e8f1b1dec3c6442b87ea10aa15dc195057506860c781a082e705140b947958ef61e52209c3f30825103e1f9840ea44301a4910451d8c761472971c06925c54bde0c992f6a60301949805281879a4a02060c77d018148260369208a48f0fcc92351cf8b2e473a9bac48f08254dce1ba836f06494dc625e851e84670c5c288422d845a0d9c119536f82be035a96cc43d25b14db6030807ea6d70184919536980624b629b3c06126cb18dc919536382be0612249c61109254d8615291bb054d46f61e491bc902b20541b088c510c54d7e02f92ec90632194418535d879e06129adc30907014d6602e807ca6af00ec03e535580b601fa9a9c05b26a301f400380d8a69f18d432d85f2a69b017c03e408380be020a910c191064248829a5c7d510fd06f60c883150c7a06e20ddc191037a06ec1849238a5db064497652cf8c764b3a9a4c8bf1143239c45052d987d617ec96c51c9a3920f6299fc3ed267d13a631e83150a21137627484dca68f1344201c3eb08054bde32f92f6a68b0e8c1c0534384ae06fa9a0c63525d506fe0348191064206fa8fcc19123f14cfe27d841e916b13842a248ad8a02154c45688dd116947e618991f8a67b019c90752ed8c7a4bb291ec3f50c7e48f299dc21707014bf628d92fc8a3b0fd4035851d08554ce62c884f0a66f18b499ac6e70ca14cce1ea817c91a723644694679840217fc23b8678a66310bc329485b91de216c1b0532f87ce0a9a977c63125dd4cb6266803102094cae1288380a6531bdc3a15327892e4c6c99153258c0e196c36f869ea647189424b841c824f031c0935321832247e298fc4e50a894c761cc8228882b0fcc20a531b819e1fec44053198bb21b1a98bc62f0c9d4c561ba8262a62700dc03e53118c9e17cc0fb86b704d14c3e01a807ca61b00d403f480991be2022249c3f30082124a985c2e709ca1c9216fc317069d0b4e16f82d3070119e632c8678a613)) (q (ReplayFast.packedGroup 6 0x216a162c2c504194fc69f5847aa7df040c0aa4845908a22729f6c47f27d72244409536b8c764daa9f4c4730ae14f9e02288e6a7cb308c29c8c46a7c7010c0d053e18fca126a9efc60d03454f760359234a7b7028c063827527b3059c9ebc0ed2777200440f538d96022bdc0668af2a6f718349dd53458e4a1c7c1589344a34b03dc15d515fa6de0e02899c3d30b7e1e8a886c5b70f4540d603393649f6313449bd41278c32115c45d40299f6200a40939035100a44cc0e2915f221920160328804a2bf00a4093903503a6072c8d2915f0c1a4e329eac6e50ca14f4e30b81a2a7a3186402381a4a79b00fc0d250af8c5a19427d8c127206a3ec489990af03a64692286c6190a194f261f385cf030945ee37292cca15f3ec48998127206a42bc0e2910ca15f00a430690af271a457a857cfb12266049c0e590349f63049c81a80291f62457c8bd90af234a075c886860d11b5189e0218626a78f0e049e2c6fb05754f0e92691bd09cd42be09390351f62457c8bd90af01ca1b7458453ad8082104220bc619008e105a9a3c08f24d145ee7d8915f005245ec37291a4a2f7049c0f290349f6300a431c8127206a3ec47d78257249a06e40078005268e1b9c8d281e703be45ec886830f06124f141c0821126df198c0fc53478052095c31c93190052095c31c924d000a06e409390351f623ebc9a391a503ce077c8bd910d061e0c249d6534791b600a2981c5e90bb21c92928c04305d24ee2922c2e5034d143602384148a1314342848570a357120c2b851a98b9e467e1f38186a32f111c45d518f85c6045286ec0632605430e305845911751b2e02286ca9177010445d506f88fe20be44888628c4f18341f0c2e3034d0f6e035923e861718c49e342238de2087e22c8650837711bc33241238c621942014d1a9024e40d47d88faf005200141ed91a5279a048c837803f221a07140eb81db2266457c8bd863303760f8410f93c282470f6c8d28023000a049c81a812322be072c0f081d701ce44cc8bd910d0c664b8c021860d09ce437486182f7009a03cc03d87eb1012049427a9251232e13ec8cf84610ca5048e1ed91a5004600140038127206a4d1c89981c50c4e073c886917b008e463c09193472266183492091970c4e049c81a804f0de209648cf822300f642bc3f687eb23f61b2429391ab05ca03640d18235052e06bc17b834884b3118432a4123824e40d40e2910d0086430c30681cf22f6013c0028009000e3ec47d780e1215e0f9c3789245054e08d412c81ef033a08641c0864f0bc60aec17b830b035e437441780f310164dbc09153c7889e0bd29dec63108a6194a9a3c127206a4c0492b90af046a012c04480e1264e49048cb43db804600140038127206a074c0f281df2266457c8868047008600fc8c790c320de11041ed9197024e40d411190af04aa03621edc5fb024e40d422081df221a07948af81e722f6074c8998fb11f5e4ef431f90af0376012c070821905ba01ec0d187ed0c2e47ec9a391aa805346a409390351f623ebc014906f07b64f2488693cd234a074c0f381e5087644cc8bd915f278e465a9e6d3c9221a18342178127206a4f348af81cb22664f3e3198652a79b10bc9e5c6f10ca94f260939035085e077c0e281d7234a44cc8af86332792465c036923ea793049c81a8435231e4efe37892cc87b7049c81a8fb11f5e0f6c8cb93bf234a074c0f381e503be44cc8bd915f221a4f1e036863f03764f1610c82dd03414efe0939035277e44340e2913300da49029dfc631024e40d47d88faf0c1a113c32886f122be072c899806d274d4ef60338127206a074c0f2913322be095492e43db824e40d47d88faf044642bc1ed91a503a6079c0f281df226645ec8af910d00ca09540db924d06120c3c2eb93ad834e069416e882584220e021edc127206a3ec47d7882522be4c0489981c5039e44348bd860d034e069410c821105a20e0412c83db2489209609390351f623ebc0e581d72266443403293a68447009407093bc805346a409390351f623ebc111910d03be07140eb81db00524694899915f22f64c0431990af277e07ec10f81bb00da465c9d6932310fe209437883e7054a06c432783490bea0af40cd53ad824e40d4217843527594ef602593bca77f049c81a8223221a075c8af81df234a076c9df917aa7871bc415353c18b82061a9dfc6f1265d088e0939035278245ec111913303a6072c9df53c1824e40d40f081e7277f457c8d2821b2765088e8d48127206a3ec47d7822322be07948d293a700da01948cb90af092e039458042238446086c0d292c90bae176416881bb2472003c0dc81f9061e0e029ded32310fb21f403d422385ba088a093cbfd024d4eee01c81a4a773185c0d353b78aaa148a9dac39f23a54ece30681a4a763133420153af80724d62111c22303414eb68c7860b1175049e0938084a75300e403f534b807208b2093d19f08ca4694093915f03c607649a553a78c6618349cdc4e7249a069c8de81a4a6af18640d3535186de08ba093d2df024e2ff48cf4127a73644cc02f9357231e049c86193a920de00b49a890af24fe46a49d39197264621fc8fd84cd25b2100c8d285f50c6611949d5c6f10ca14ea69cd913300be4c3a9d3c45101094e6e9cd91a5274b119404253a3843606929cdcbfd233e07440e3934ba2f6) (ReplayFast.packedGroup 6 0x480a998c36906f608bc2b2856b1daa4b8c9768eb11dd61b9412c8edd0a464b4627e8bc09ed72014316800d028e0524925860d2536395473d8f3d08ee4cc49014e5586ee15ac9768f6a91a30ddc2b58e471cc23954306863325da4b4243cc8d110f21002968c5f31ed7068c3814cf389a20b246794d179a2e011c01d8e0c9a2f387401c8ed899c711dc59549ef86f60dc44f78a19a3d609a24fdc31325a127be4f789fb14323834a3b81e5249a18cc76f4a1993f627bca3b81d703b249343198e2893f727bc4fd8e4703b2070473092571c9527ee2ae856f043e00ec24a836906f608bc4f78a1927aa00ec68b8ed908ee338c11c89fb1d99345e01d81d90382345c23b8f6324ae3be268bcce304f62caa50ccee703b2070450c4d0d88ee2eea4f7c21f06d20dec117856f028e15740a4924b007212544f78f6b1cd238c423b820101ce2caa50ccf0d24ae3e6a4f7c55d0ade05240a3924b092a087c01c836906f608bc4f78e010396392c926863303ca39824f7c149028a08044f7847719c627ec06f8e9293f7338c2b28371249a18f43d38d170d6234324f7ce1d03963be49268633138707947b149a38a1e0c9a10fc36906f608bc4ca821f06d20dec11781470aca0dc42ae8149134627ec9ea89c304ca0644010922723fa28643d48a1293874f540a4814513de270c7d3823b01aa3a324e1c9ef0292051406f814702923a4c0c8802107e6270a9ead3d528e239924fdc9a3043e0da41bd822f0ade051c1b8855d029212541f980210322099451e8e9313de4f544fd8e64a7ab07f41008ee29d273a4c11d82371e193a4e2b785650aba15ac73a82391d2528f60a4814501bd268e10f836906f608bc2b7814706e215740a481451e5e393c7998ed1147a080c24a83f3004206441328eef13de08fc483c0df1cf1087e1b4837b045e15bc0a3855d0292241c7978e4f13463b4451e849507e600840c88eef0bce177c0e38f2b0dca087a51eced10406051c0a4947508ee3c741f980210322177c777841308b628860e28e149347393c797836906f608bc2b78147028615740a4818f2496008424a8f1d08ee27e44d1809f123927ee7258e3d1c8e08dc0ff89ee932b051c0a493d4920f26541b4837b045e241c0a3814913f607fc1008e47031e00841008149028e07fc723924b0aba15bc24a8e4b06f60dc48f582631c7a28f411b8677144128f6725837b06d20dc42ae82631c7a08dc8fe8a3ca7ab06940c785dd004127ee1b4837b045e241c4ca93d50aba15bc24a91eb13f551d60a3814913ee27e401049fb86f6051c1b88149028a098c4f789c3004227ec4e0947513ed270e0a289fd13f2270ca3ac0cd1cfe11dc71e53d586d20dec1178907028e0524925947527a951dea3b81c103ae3842a3bcecd03963832a3ac45928e751cc0ec81cd1d9951ce76f81c11e094f561b4837b045e05240a383f30042241ca3985e70bbe07640e093d51e0951ce0a4814724963b348f58149028e0fcc010924b06e25194738823713dd26561b4837b045e241c0a381491e122654010818f28e526561b4837b045e241c784899528e7070477149958bba0692483c56f028e15740a4819100420fcc2ee8495120e39944ca81a51dc526560a181fd28e9241e2ae856f07e61254a3981ff13f2241c4ca81d91cc126560ff9476920f050c0ff89950142241aa3bc6e50db6283a483c1ff120d51ce2ee814328e60804a3ac9f9132a02844835473834a391a4f7c147029227bc4f68020a8e307fc72348b98b260e8c45c41a385ca068aa37c0a502a51a2633e86890be551b61fc83f50a4151762bb80a502a64faca2e546b8c22183c276486b90ae21aaa34c78128cf19842b85465832606441315463825204b401054618a4a14a425e8544a8ab12f429f84ee85d30ba4a2a545f83ea09a2a2ec57708fd516e343867b0be5516638987190be5515e2f185d70e49231e2bd94529007200c46340f1850a01e407846cb8c2a1b2c20a80b181620572107c5670ac2148a104c20f06aa0822a29c391013e054a978c6e125e150861d48790a68f4d1c2b851098b365082873c38704e6514a7f8cff12212074c87354558c2e06a2135c5bb0f45099e135836f04cd514e0f5820aa8a312dc430544f8d7a512aa26c5b728970f4491354499122207a6e6c70d0e1e3732a23c58d23f951163d987bf1bad510e31e81b8a883131407e543f873a47f2a1ec065036d50ee42582caa87316ec93b54378c260692422c247108a127a8f3c28723cd50d60d8834ca8671bfc8d25431819a05a2a16d42d048d50be30981a2a85b2084421542b86be0b2aa14c83d048d509e30b86130f2950960f582770415508e33b85830f1150861d491fc88ff11b423f541f8c1e4bc2a0ec5b70f4d1f763ee88b0a8371a2c33f85f2a2eb19148ba54198c821bca8bac2f7035a0cec88c941322e950362c683a70b6e0f348fe87a3244e1a0ca065415874e50523f4c7e9114d05a61db85ad02421ccc0b48307282f215c40e54158b1a4ff2a09c6390371504635e83d104ca503e0328268a81b18d4935540b838a444aa04c817114d501e11494058c26069aa01c4bd0a4150060d68304a7ff11b424f53fd8d1e47f29fdd229093d20ce15581ad1066210412153f98c7610929fbc2f306ea08aa9fac36f0455153e2a7847e89b313642b853f38556))) (q (q (ReplayFast.packedGroup 6 0x13cc2688ce7050e3592968c6070dd648f470882391c320da41b883e90dae0f5c6a2523d8c66193a901c6eb0c0e193c319947690fb087c370887d0c0e236a4cac995087210d47ae49959eb210fc7b9487d843e21f47368407132a38a2174c04305d13956a2c8790932b196c0e581d703c23c1476f8f49032218e430989951caa270e00685f290fb087c3708e6d080e0dec0a38369029208a4309924b240648f49688e611ec60094073887d1f0e072c0f093111e0a3d247d18639100a139c9308e8905ee3b0402584fd00f61fb43f591fb1012149c9838f9f24a23a9a43ec87d0c72072c782487d93863ddc02880e7004a4c447d181cb03c23c147a4926110fa3b02988c1cb03c23c149768f48a5ff1b8497552f18f4618b436152d18c5a087c370836906f608a4309864ea47b39b410f86e106d20dec114861311b638a2917c1c91c31480e0a48147249610bc9b2917b215e38a28bdc42f22f610d48578f76a2f710bc8578f629e730dec1b88149028a037c91782f49cdb101c0f28e6c92e318444b84f1d84e62ca2788c0e501ce38f2736c76d1c83338c71240558112038c24b80549a0707647064971891a4bc24b6c051083d24fe32d929a880f101c1b4814306e205141f4817c88930fcc1fa8468880f340c2248f2b028e0514203813502660c4c18b8eef1c8215ac29585650a3e0fd40a381490042063c0e38ed0880f340c203893f0a56051c2ae856b02923c7472b8e9b09de13344b8896d0041395e0a381430aba15ac08b937f022924fe2038e4f06f6051c1b4814302920fcc92580210452252449f809f11ed101e68184491e56393c2038eef1c83071c0e98ed100723852203c4071e4218fc29585650ad64bb4686c523241d101e0118eb50a563cac0a185650ad61064310843709f64cfc02b852110fe221c8fd87f11a1a38544628b8f00f611a42038d17814230b2686c03b006e3c744388e9a90fb21f4195404d80a2013c0268f211dde47e475a4d0399c63c92483c61108ae237624684128893112422e821f11af181c233c6eb0c9d11760a3814925fd112610f8e4f0892119c4138e151e3a3c9421f86eb0c0e117432748d1847e3bba22ec37b06e218b431986311e663bbc1328f21009e117451e8e79011208fc9934827843e1bac12c44678892087c4138f2508ce1bac32a48279e3a00dc74d855d0ad614ac26684ef0a56181c2b2856b0dd6119432886310c5e3c8479c851f086213e46e446018dd61942224c21f0c0e011c01d80451da238542248e9a88bb05240a280e1120d11262b2856b03b6071478c8eef25da4b8c31984e71e723ad417b804d08ba3c9429184fd260e202c44192e11e42112446e445d88ba194a10fc37b06d208bc10f86011e5e393c4138f1d008e00ec7688e1511a2077c0e28f2b1dde182c22e93ce91a300ec70a8f25008e3b4410185650ad6077c0ed81c51e563c6477792ed25c63ce429192d11d69209e3008e4f1e5e087c2b7855d0ad60fec2ff8477092a23441018ed100863a6c4138f2509de133461548278072385401188d7085e110421a88271e55235e200887b0fe2050c5c4809f00f60144027804d1e423bbc91e8eb491a315742b783fb092a18047278f2f06d20dec1178d0c904f48fc7904601843e0da41bd822f0c0239944138f6711a238b401c93d51dc6235c681846503b23e5a681c9ef1efa038c5948cf388622cae6718f8a91af18044688e2d11ae11449b248d78c02087c4688e2d0072235c77149efa3d63a3246bc37b06e207040ec8f091f2e18cc926845511ae09a2468c60106d20dec117821f001a002c46881e51f2d270e226936491a3075c771860d0ade0dec1b881cb03c23c247a68633249a39542f98665100a4c42413c04700763b8c0eb8e2c8c03087c1b4837b045e15bc2ae89ef11a2270c300803b092a209c6798d1708ca07647b148278aba00ec2b7849513860804686803b1a2e07647b186e5095d18061b4837b045e087c4f788d11386180423b8d171c3a3dac720460191a227bc10f836906f608bc4e18ce316564d947108e250402008c6818d171c3a01147038601104e1fdc72391eb1c09391e04480e3014d340e2b7855d07f610c424a8d029657087c4f788d106d20dec11789c30ade157472383fb08ee12545954e479a2e387422c8e4183b238a2595c21f13de23441b4837b045e270c10091eb1c0a038c59546018c02065c100819b28ee076416486391c524b4c71a4ce3828605146714cf384023432671c5cf02fd270e700803b007200dc9ea8e4703b23984671862d08ca1b944e14ce39c82391c72b83690aba0ddc2b58e6d05e613cc67949c38c121932468c9c313de47ac0f28e610c5a398410f800b001a0da41bd822f06e2072c0eb81e11c96391c468924d0c1a51c24e1c9ef043e0da41bd822f1e22270c67181e523d63a22671c1e519c63d8c0238e7f83ae3b7a671c0e7086a480a4e1c9c303ca3dda4e1c0e70ade157431b9233085e111c24a89c323d608046718e7e9387039c90189c29e23075c7884f6b8c5a45ea788cf6b00e251dc100821f06d20dec117856f028e15742b581492496010c306849503c24cc40d184f303963be474c8f1108ee1344687533183963bd27b5c1e113de18b40738201043e002c006836906f608bc1b88805249a4cc43068f6b28e317a4988520388ee) (ReplayFast.packedGroup 6 0x306a111c6f10ade0dec0a3836906e215740a484952496182c11182310c5a18cc6b0c26d054134ee2b7855d261a087c37893a1092a12ba68cc1470292064403680209a2f4b5c7a64d0d84b6036a683c1cb1e5d33be015862705ca3aac7d588751f61339e0ef8f968dbf051c0a486de99cb10bc03d4cb78b66059a654cf0903a63e5a5bacca916b21ed45ba4ca98f661f345af4c9f84ca036a59fc56506e2489a59ccf3303963c32597cf2b08763c82594c06d24b928a643483d890fb0f643f9c83910d917460a18467828a05f2082c1051dde079478241058396074c795402d828605140bf400380aa001470a80031c0a0194016836906f621f4016805500063814033806500c6181c7088e1506f60dc49c78e3104ca08e4082862f08cd00b602a80031c0a38540168e28820b382c7088e210aca0dc41bb856b1c720cb429484ff060634ea016c065039a3842001ce1500aa1744710806d1c22000c0e68e288007385402a85d11c4201b4035837101860dec1318e11046e00b40c58e0b1c020224024800506d22ca430387f30452000c0d3402da45e3842001c2bd0aba15ac9de862705ca389470384f11c6a133c079802d1452000c0824b299c2a01542e88e2100da0dec002836910fb08bc3f9d3b328ed1746720805510fa38440348e0b09f614ac2b2856b083214847008e1506f60da40a285d1046a08ec71887f3045e38b41008c9f019a34623f9c63925fd174602a887d1c2201a4705852b0aca15ac20c8521165217443f949718c0e19423f9c4fb1c023854418837b06d208bc7168201165d17461bd80c306e209a402a80691c02385402480050fe617440fe94371c1917464b88e1d0862382c27d852b0aca15ac20c85211a0e174499284688fe70dec061837104d21b8432d8055036a01a470584fb1c0238540248013000a00541b4855d03f608a430981a70ba2395434d45d188ea123470e802f0862391c3f987f7252221dc2e8841e965301540348e0b09f614ac2b2856b083214844188b3a90fb14ac0618e1510620154002837b06e215742b581ab046e098ca3b81cd039238a470c860d0c4e069c70382e51c6a13c42678b38906321f4594883101c603947004831965221f402a88311c0238f403281cb1c9520c6594887d00aa01240a1814501ce3814033806500c638847088e0b0c5605fc2e78e2509f632a4443883104f62cfc0d783031c7132a6708862b06f60dc40a2841f085e10dc21880db1c523874132860b16c31b948574b3f9652384443e8055000a0dec1b49477039a38a430693b30c5e119c1174b2990fa015402e806100b62cfc6718b291cb2038c7414b3f9c8a038c7374b2990fa015402d8b3f09f6015402e85650ad601842908b28967f39740718e8696530dc402a805b06f6017c131887d04f62f5a43ec05506f615941b8856b028a393c43e8e7901c2385402e805f00c2338c75a82631e423c9429084fb11bb237465480cb199123760638bd6918b3bbc75a837106ee051478c832305f632dc0638d3a90fb016c03380631c2a3ad479081430aca15ac0a2817f19c63c9429084fb118a2e3c2528d16880f184401d845b11b9015602a8b3f007221f4594840703c60764a398ed525da3bac671875b1db92cfe03e8054947b032471e487d80aa2cfc43e8a3c967f2ca4203818f032251ca51ecb291ec628f4730840700aa47ac74480e3043e1b841bd814706d215742b5814919c64c4c7c384ef1d4e13345b88927050e00845968039045128f65948055080e087c59f91eb16523e6c203837b06e209a4744823b16523e6c7308055080e0dec1b48a3d24ba49347448f7708ba125c01c82291dbe07f46724b3f9f363d8c1bd814706e215742b581491e0a099411c94730392184c01c81a71e92008404382e31f3e13cc75384d114552ca602a8407043e0dec1b4856506e2181c37584650ca218b4319862f08ba09943d38039147a08a4749837b06e209945948cef19ca33b43528ee703823c32594c287050a2cfa50cc65b25d121f60a3814907e600ec010482796c22c4c0528b288dbf063c01c8020830315941b886df244e3ecc5b98fb68247050c0a2818080ab015473681231c52101c43e837b06e2209c79c8269039649747824827880e15942b5844d039607849888f051e9218fc8fc8d0c80ab39b4091887d06f60dc47bb8a1900a9037e0f08f4880ab39b40918e2910fa3e6c73084070292051406f8f63086a015206fc407028e05249258e7e80ab015406f8e88824721f4203821f06f60da430386eb19ce08a4091864f1c6205240a3924b06f60dc431986310c5e11747088265008608e412c8e071c72388470e85650aba15ac712851f09de133427c8d608247048c20391eb10fa209c31986311ac9209e091840723d60dec43e837104d2087c3758607104e49346b2c1cb1c963c3477e80551ce9209e2278650824705240a3836906f6339c114924b043e1bac303842f104e048c4ca4ce790fa087c6b28ce723d63c4259acb3524ae2c9c13b8b5aa4af09cc1408b30966b2c8459a8b3e9e23101c788837b06e209a410f86eb259a495c7495215a42a1a72966cb21050e2cfa59ac28b1669480e36b8d4c9acb1bac303848d0d3e17849664ce7880e21f410f8e1d1c621bac303837b06e215742b59203247a3844132823925a2068c3138e351c0e)) (q (ReplayFast.packedGroup 6 0x3adc74e805319c63d12029c005006a015493f8f510c3e00ec79e802325b210f4439929110124cfc7a0925d2642482c12a82f709ea39ec02993068fbf00e40ee8ce30ee63b720cdc36906ee0bac7608ea71e923b7c73080f3058e338c7b186051d4e050c2ae856b09de3e1c99684cd0fbe2d2c6378829013e066a43ac21f10e321d47a488710ba23b7c0e1934d1e0921c610f8f4910e23cac0e48f0490eb087c43a887110f63bbc0e88f1890f7078c0e68ef490e3017c4384875843e174443a81dd038e4d3477a48759daa07449a68ecc8adf08fc24b8d39194d087e1bd83710aba15ac10f87d110ea016c02f806100ba098c7598eb51cde3af40e681c1046e3b04758938f26f6189c0438ec70ade3a5476484f3092e3aec2688d5490eb1f44438d30f00a9209e2b2856b010a1144231851e8ba300e4111421f843e00d400285d107ce01523f5c4ff1aad188e31a86c68adf117c9b486910ca9087e203811f0aca15742b5808500fa10bc231846508a2012402d805f0a42395c277821f0ade184c11181a5044e188c7b18ea71eee012c7c346238316188c0e68e791c9e3c9479093091d3515be2b5855d09de159408f85210ade1fac413804b1dba071c7c348279eee071c76d47eb9db2071c7b1456f9d4e071c74b4223843a50da10fc56b0aba13bc2b2811f0a423c0477e8ef91d32012e27d84cd188501060a28223085e01047b3804b1dc600cc302821f1c5a118c23284511f163e5c7be8621038e07747848f4d0ade3b1499f887f23f64ec475580371cad15be4fd9358843f012c7718143028a076c7a681d725ae3cba025c0411ece088c217856f000a008c01f80390086087c7168eab0fd63df4226844f1f163e5c438891710f61fc40e9807b1e12012c92e82551d191fae2b780431d5600e4716802300823d9c111842f06d2157402888271f1611847cb85fb10ea3ec42018fab098e185c53e87eb252225b4195891492db15bc11188271f1611847cb842f007238b43108a7d0fd64a444b684f5000a051c0a289ee94fb088c48b856f007238b4028802319c921d611189170ade00e47168051004610bc43a49ef826a3b1248bc56f007238b4002803f122e3992413c56f007238b40288005007e39940118223085e209c03d891781c227ba413c56f000a00fc10f822300721064020852b08d21bc43068e2d0fd64a4497093171f5d15be4139251044615bc7cb84611f16209c020856b0aba13bc3068369034e0b947a6875f122b3ebc37b91fd0e3d209e111856f1f2e1194716844f1efa01440208f67005611847c5860d085e050c0a48fab25ca21cc43d92910fe24b847d7862f00f6193c37884a7017220c22b7c2230ade38b42318f8b104e1d9c7d54827844615bc71684631f16021c3b98f4c8adf19042b78f7d07ea346465446df8c2e49122b7c22300e21904020841919c611a2020c0410446111c7be845b1c5a014422c8f970c42115c7c5842f028e15942ae856b029215bc771924b008e186436f8eab1952079c03280691e9a3a347628521248a13ec9848fab09e2133c55a46df8ade3b8c30c80470446116c71684591f2e079c0d382e31e9915be111845b1c5a1164673404180823992111c223010a38b2111c2230dbe3e5a111c56f1ece088c00281430aba15ac0a281df03ce07947718f4d1e5e18640d3924507ce105417181830b9e13c236fc56f1ece088c00290c327960dec1b48f2f045e075c9d98ee28adf088c02480050ade1b7c797882700ca017c7468e2d01ca07940eb81e11f2e3b8c7a6860d19de069a413c6df104e3cbc78481cb1c59209e78486df1e5e15bc111837b0aca0dc42b5805b00c201746718e8d04c63df47628f8b0a4208dc27d8d4a8dbf15bc11185650ad61b7c716806100ba338c7be8ec51f16148496a46df828a050c68b86df1e12079c0ed8f971dc61bc493246df8dbe1f460a2814325ad1b7e0e78f4c8adf088c00280150ade38b422084351f2e3df468c8f0914fa088c00a80051a323c243188d070c1a4eaa2b7c22300c233cc7be422384463e5c71a8f670ade10f4595456f9c0a39941118f971c6a3d9c36f91eb1d1a02242fd802f07d615742b7849506f60da40a189171c5a03844138b13122a08c4021819d1d562d1408181010806012c3e849178dbe38d47b3855d0ade381424a8e6506f60da40a1856b19c600dc01c8f8b09de3aac11884cd18fe37140528d048dbf47ac71a8f671c0a39941118f9706f6051c1b481491d1a245c21984411efa38b41fa936500421b7c1188e40922f381473281470292245c070807f1c59390674681911e120dec0a183711f4e09b411f8909132f265c04f89ec9c6b39047168e3500fd39064f78149028e0fcc71a802103223c247028e6504463e5c1bd83710186038448b843b1efa4d947d3826d047e242271ac149028e492c77182231f2e00ec0ef8e2c9c0b088c7cb8143029238d472080b704363b8c0ef8e049c8300d401f8e2d03be3b8a020c041091e4aa271acf2f04463e5c0f28e05a61a38b2700c37b06d2050c0a480b9017a00fc1154223844649047be91eb1d1a125c7d386e50ca9359621a841c9a771bc412c4a7d838a3b8a111cd3b1c5a49047be81470292088c02a8f2f21863d9c21a8a7d14fe00840eb803f1dc5088e3788d3b1c5a49047be91eb095e088c8618f67086a) (q (ReplayFast.packedGroup 6 0x8ac6aac2d10701352e2df83d30f4d34e6088815c9a33097c0b94d17873e166405a815d05c608b2683c6c10be5341616882309a071cdc2f94cf3814611fa5a2c677168933be05180ec99cf07cc0dd4ce58b5a059a654c3a5016a08ba653c6bf0375327e01f93a298ff032c1234c6f824216b40b24b55873e044405a815c96a7161ca294b4b845a08c40f782a4968b028c105486590ca20ea59dc247107a219a59cc39f0532067c597c1ef04552cae35b86bb0be52c761dd93da910f165c4434b1388ca020a55ac39128b929f613f925691df00c49d841ed8a7623ba0c6c18d03d928861c888748fd70e543f549fb887e4b924f7c0311f6125b61c994228643144c190491787ea4b3a195c057065524568be874f0eba1d6c8b7445f85b6117a22ac61508a9235e1ce944691a3166ca10442b80da10aa462c3c724ee4d3c3d148878ef61234241929923f921eea15820490eb1614a3748718b0a4724a374829821e0572413c5b7079a1e8a404c38705120f62365c5990d951fee2c094528ddb161437647f98ab605723fac6bd01811fc672f8e5d0ae11fbe93a816481df059c9dd80ee8fdb0a34466455388da15f42a947eb8b0e054a3efc69924d91f462e081848ddb02840a946b387a21af43d0461f8b621e8c3cf83ab0d464fec0b345d387a647322e8c35f075a0f6417cc2f9048115be32c86b289d716c4915816288bf03dc9e24455808a13aa20ec41d08aa07940e9907e88ab42340e59084883b3f247e581cd1fa1101e7e481c11f8d0bee83c907f038a3f2a0d1c27b077a091a024c1470292012206fc0052465033e30386310c01029e34880b880f701949534051802a4a8a026caf902062bc2024c18f007e0082013c48d248d008e02081a305f6008c08280cf0096015403682fb0046033c309804b00aa00140d281fb01be069c17282e3020a0194034804910620dec2b283710ad601340f28f771d4e39847608e89004e01ec028840704d23e6c2948fa304761faa03dc0891eee184c1b4855d092e3e6c32d86e10f221a6c23a848d014e45ec3fa92f4809b0bec0118105019e012c02a80650c2600140d281fb01be069c17282e3009220c41b4855d165e3c8473c804d1d36393c0448497004e3ccc03d865b0dc21fb43fa87912732029a067c0cf1e56077c76840cf83ca39fa011c2fb0046000c70a8e290096340a028c65b05f60ddc2b581050c72037c930804d03ca075c7bb8e891d823b7c1f6805101ca184c02580551cc20054002802501124a6c0d381a505c60b940fd8ea70e0603cc0de8235019e1fe43fd87f50faa22043f78e470ba6359403d84751ec610bc923404d85f6037c5978f211e5601340ef86211da2107402588871062393c3f8802500f5037e06f81e703ca3c6206fc0df1e550bee22a802305f6012c001805500d201ac031938f167215bc22f8f2103963bf22b7ce79039639d222fc05500c60dc4034837b04c6125c5e98e9311a1115617d804b00aa008c1bd8371028a235c31886330c5a327c037404b807e012a17dc02305f6087a203c37b06e206f4a0792ec85f718cc46b421fa8ee3bbc5108ed08347010420382fb0346008c3e882268347087c0d186a305f6087411180050dda0dec1b891eb1ac1087e3768607262d068e376856506e2068c32d92f083470bec22a860719c63c3410f8f8f1f6e073c10e8f5103461d447d944558c0e1bb491e802308aa382c7088ce31c4a1bb4303856506e20ddc2b593170a460cb471c830309fa36449c78e310f4e364c3528d8c88ab008c22a845f044e010c111445f99c61bb430381470aca15ac0a2931708be395c00281350a3e18c432744558dda115422fc4590ca911560118e0719c63894376855d0ad613bc70e84cd00463894303856506e215ac98b8e390c9e4e3c3188e310f4e388428f84f90f3237ba203c0410fa2101a0cdc6e30335101e0118ce3080e386471487731c49101e20381e70eda3d12203cf870ee23d22029c0531c5238440e88e1885f7181c376923c844f089c7068e110386386210fcf0d038a3b9a0c0c21f030238a20cdc63904ae4baa029c0530335089e11381db039e3b32113cef5038a3b5210fc21f1e0a071476f421f83a6077c766419b9e92074c77a41819c22071c706405383ce073c782404b8c26089c0d24023a74a008c02e821f028e05149bb8055026a1744413922100a5008e10f8023006e4e944384023804610a4232821f0336012c30383690aca0dc41bb856b01060204191805b00c2148422f82fb1d323c0473a8efd09f606042e8933705d63b3478682c7092e35e20c0ce750c0e0dec1b4837106ee05141318eef03aa3b340d381a505de089c382883116a62c7459d82ff047609f40c08b5485f7117c2b2856b0a42087c1bb837106460dec0e482fb038615bc1318455080e39e427d88c516a515be303837b06e205142e893371db639c4136856f1dcd117e75981c903863ad42e88eb088ab3c940e48f00880f3bf40e48f208097101c7a28e9d1d6e15942ae856b08be11542778f3d0a42012c7a044079d6e3d142b2856b010201842908f4109f6101c7a28e9d0aba15ac2778f3d099a10c46e4419b800a00d402a86ed08ca1952011c21f10ea00e4011805380a63d2476f81c31e09014e02981dd03a23b32029ced5038e3bd2011c035007200ec011819b0fbe) (ReplayFast.packedGroup 6 0x1ade2dd944a836b3e8c608885303de315c1cf82970d6e472456e8c810286378431e8639036a18cc24087a124e21bcc33392a704521fe46c64de1868a064414b81ef09ce39b400a8fb311e532060bf8add82ea214c14b86b723922b741a28c571c0a18e431992710de6199c3488c810f5237b464c8de108da0e5405093ed0dd938160a281ef24c2393c2738e6d02e600547028e970ac63c3632d8d569d2f3a5c94d4add828a07bc3be8f0d237a4f0c72780690ba51ade429829703de477c1318add02fe050c8df8b390d761adc95c805101ae006400d8fb29c0b0014007839f033e08ac114869701712b764298297028a477c62b91c90f5223cc7028adca57317bc2f88fb2a50f0ac419151c990a60a5c95c4add95ba2b647d948539f46315c966885318220d140de94130f521e8462c48539f46304496691c918ae0d14943885324eb2f645ff8bab04f606b4063927490a70d141cf817510a605145ec8b9117fe09ec1da81ad072a3bc41c087a90f7a07a462c8c5501821a8c61d8243019620fc83f880f00b61bb496b8c2f00f2129c6104853865e0e7c154837505aa0b44114809910a62ffa943d2cd068a472462b839f259e05fc0a192d917b22ffc5d5827b035a031c778907f250e0e0296cc39f032a0dd415982d1045202a4057897b00414b3e1a28175259e2ffc1cf814517b209ec0d68ef107021ea40f88c591d6205ac61d80cb20fd4b3e967832f073e0b545ff837504520264154885397b22e4413d83b5035a1fac88b880d0e9a214ca0052d784f606b47fa52d591d61e22967c145073e0b9416892cf04f62f62967cbd917fe4b3c0d68381222e08543c29114a5a308541c052cf84f63bc40d68bfe814f029c11452cd9f4630448e492b9873e0fa2959cf1b1c36078c7154f1b9c2e3c6c0f38f2ca547382c7e5cfcb1da2079c84652999fea41fc070903ea4ff3c6c77881cf1c2d49d606d907ea4bb129c9555257901e1faa412c39f104a086c3fcc2e30ff12d562ca8b54a49715042344097870215b404b52458c7a0194926522f900a174a910c0cb1875482e32788db0c5e1e82904c62f0e8947363f591ad01d147268dd829d237f315c479c7bd18a9092635885af049223cc3cd51bb9f4630428bec6a3244d45ee01a8228a15f504ca2187a09f6f06cc1324fb396721adc35d8b2b1d2f1dfc74b4fb1a09a401c070908a9f5f003c05c4f3d87a23cf27d5c3cf23752ce63458b389f4f02bc1144fa38f82315a124c6b1049134e62ca8d389f3f510c90481b700d21492124c0cb04913c263e08f089c8339046cb4f9b86ea0bca7cbc73f0f4d3e3e41c881e9f171a9ca164f7d83de0e8c34782990f2a3d9e172822a9ea30e8c7224f4da5ce38d27a2c7fb1be13d0636092669e7b1b0435f8e9698ff199c10545519ad634a40f5883d0aa2335c06086a318fd3ce6348822c9e671e842dd87489e5f359406493d69e57036c84347f390121fcc8734e8d8d1e44222a8d1b3018e3a342a881669e4b03243f64f21a5ce1bb278cd1c724d53c469738d649e1b0f4436082650c7a352a0dfc3d30b7e504c0df8d4a9bf71f2c6fd4f098f9637e2782c36f04613916346926c9bd70e243764c7f9ad634a46f581eb18fd39060d68d6a9c0b0a6435e8e051e0a39143338e409e0b0f3c14c81ef0d7a50446a592ed23bd3c0620d853522853bf61d88d649df3155c2b3849485e3065c1784e99832a3a6277ac29903de0f4435e86b31cda18f48ef4eef8f0207cc1c04e8d828246cc41e8e8d10b538d62d98e349dd734ac5a98c989cff02d473f4ee798ca031c6364ee3835a42026f2cce524fa379276fcceb16a631b2762cec519f13b7620d849a9db707a41154ed98776059a568c147056646ea086c0d315a102c608680b09da3421ca1e910e9d9b032c13a91c299cb031c1dd8ce49d93439c763c83910253b165a98c729d834abc00292b29d7b001495b4ebba26a071c8874eb7a26e1e1489d4eb582b602d49a34eb380d24932758c0d90ba53aae083810d004133ce1d092b89187160c33b8cf2837f06fc46180650ba53a9e2eb93189d3b0dd41b3837b1cb93a6e626812117552b4606880208e07346c0648ca0856b0ad43814a0985da0bbc02181a4940b281450485f2959b2b3456885f29903160c2c38c809d330acc0104e97873e46ec8eb82b50be53a5693e83bb28593a4ea14880c9d1b090418081609d0746cc0b34e7f8b32057273cc04b05e5340e39e8d029cdf03040c14e6d84ca393c1344e6588de11c40fc4e5f83ea09b272ed1d7272a0e0272cc0c901dd395e13f828919d5395601f93b29c970ebc7254e4f80ca139a725c3ad1a7939161e892129c831df406d83d103de3634a0892a69c730ad41c04e35818e059a6edc12102c11026204871d0c35324664886ed1bb538b62ed85d70e9138361c091d703e617ca6abc39f1aad382e7038d59019232aa703c0c70196332a702c39f0efa0f4435e829903de477ca08822b05a24bb48dd85650f4d37be8da83d8904b0e7c16888249b93005c09c4dc5892212c26c8c83d0485346602f81b685bf346416f4d8d83de0e7c01191bf04510b7e3be834f030e061415883cd074216fc89980c107020b7c33181731af302440fc4d65819216c40b34d1987a21df41a78187030a0ac41d085bf226603041c082df1a3135860ce822c9aaf))))) (q (q (q (ReplayFast.packedGroup 6 0x354c6b4828d013e0bc41d1824511721e3c6b186670ff6204c41c8209032e0bb41b691cc9aa70bc41d1824511721e3c72286671aa647969838391013e09d40f58c911e8b3b1c1054d53848a0bc41d187910ae61e3c3338e45117206ac6758d53013e3244409889108fe35622a8c61323c90bc65c8818717b20e5c09f824503563d146948f11072209d40f5922105520bc49888d2903d609d41da885b0ef215446fe42f18722203441a814d05e20812910c39105da0bbc0cb80ff24413d165ec8397048a0e54983809f04ea07ac5a98813107208140cb82ed05623d1298cc1eb04094886974814c9e8b04fc3bb8395260e027c0f58b53101a204c41c8205032e0bb4154885b076a2ffa178c0ff05e13a4e2de8172946306ac67e87b51a5509161228186935f2d4c7a24245872e09143bd87130e323a4c1e3817f005a030489985bf23ae18d451889af118a516493686b5096128c6749824502fe030489986350d460e5c1e383e904de1dec01691d70b7e1c64389871b035628c49108bc303d64bd441e8c3b0196188c1238663076a4d145ff522182fe030489986350ef60e5c1e3802d23ae1ad44bd945894631c64389871b072e06ac5188ceb1ac62314a2c809f0b021fec6ac926d0d6a204c6a98d69112219c423f4e939722091438d839703562f649108bc3263207ac13a8c4518b231543fd83bd0d4e3a4a98cc09f072207ac13a8e4525ea324441e8813100220e4074820518b20ef498bc1c504814c461588d96a39b0a841f4424582fe0e5c0d185bf17b23f9c93b826f0d462e440d58bc318ae027c1c881eb16a62034409883d1072081491091cd038a09120d1c1a3172147a61c9896d258e2d120d1cbd9260e47a462b81eb16a6203441e8c3b18b21ac40d1530d8f523162984c5bd025e05ca983c1ab17850be63bc82f89b330ed41de8d98a5ff1aa474a52f5906a20341c8809f1922082c333926ca2fb0eec8d9883d02ce091c2cf917c99230e443fd8c908a0b1ccc25b852f0242141264acc990f563252978cd2b0f56349a17cc2f91c694ba6763820485f3206c40f87db10820be2972c1dd22254b5640b92d49fcf0f1c1f44f4d9e9a2d4a66cc3bb077a3362788cd29013e325a76fcff71fce07747fd4d6b9ad634f46558edf1ab20edc7884e838ad2156c2774d8f9b2e3b1465c8d8f101a0eec2d88e82a5b335ac6368ceb1dbe027c968c813107208227b3c813013e37ee0f58839040906d613d828519d506ae0da92d10b36050c0d5877b073e4b943418dfb030a0f4c8eb91c89bf73d9c96c87b51bf54b9e2df91c69ecf06ac96c8db9036a2994968859b02860e7c0c292e50d063d9a972c1b522124b4296cc1b51d1a4b4296bc0cb01d94b460d58186a59f1ccc25b87ef8b5a1fba7d7d30f006a3eba95cd2b921e2502c80452b9a572074c0ef90dea5470edc0774f67a3923d9a94dc37505b208aa8e4c77b226603042df86351e31402e1e581849f9703848004fb3851e09ec6a14f678f6236f23ecc68f042f4fd41f441ab836a06ac10b829703de0e7c3ef8f670d1e12c210bc1ab07ce1f648e481ab036a1dec1cf802d23ae37840bf82172266030431a92eb1d2e0e7c3c78f671f961c4c0f989c2842f1f6406e82169bc31dec1cf859b11a23ecc8844217836a3a5c3ec8217247a37827d9c2e705aa4cec0ae4de199023ecc6f04fcb873e1f7c884878f05ca4aba10bc1ab23920e7c01681b50fbe1f641a2877b25464b347e582172016166c468927185ce0572805d00b1bc13f2e0da877b073e00b41c082d511a206d41cf87df1bc208a46409271000e00147e5929aa4e302e4955800f261e49c2966c39f05a24b42951c1b5073e06ac3ef87d922121e3c7b38de105ca07c411692af006a001495152b99fd2071c7fa52a399024a6e06c9271a4420bea3ecc1ab068a06d41cf868f1c8a3a5c884878f1ece1c4c172819303e207cc11692af006a003400285f3036e1f6431680d9083a47a69108bd88fb31f6470251c987ba06aa7b3c39f1ece1e3a0d5c39f035646ee1e1917b852e0fa27d3c39f033a3e9a8bac5e50bd61b0a7e5c39f033a45ea0d5c1b503563a5c45c839f078e0fa43bd8fcb028a05d489991d722ea0ac477791bb1a06003400f8116a2eb0f1c1cf83e9053a2f6474b920b01821a8c5ff917518a906ae0d5829d227146ee1cf838104220baa89ccc590f623152823c33b17fd37866f08d6ca01731645ff8c55185e2e4435381ad0142411a7e5c29d036a1dec1cf87df07be05fc0a1859b11a2442434182210f160b6c0ae41ab873e06ac1e283e89f67316462a86a723d139b631c86c49bdb16f4096817283570e7c1f483c1036a05fc884868f035639b46cc41ab9bda32040d6833b0356443a6f6cd6d1a7a06ac6f64e97873e1c6434a878e9cdb1ec46ca4e078372504c68c8633201644e40f39154835706d40d581b9282650f468c86331c0a32049514e058d1e1bca6f6cc810676443c0d68de18f6235a20a7c0a1029d320613d82931ad11f6632484ac836b06d43ec83c326b92b761ca86ec90a707840f281cb22311f668dd81b507ba06d41e087d90356214c0dc943d1a3218cc1e083c517b2382c13d8fca8fb306d41e08bff10a606d41e28add19022f6413d8e0720fd06360c687d8990306b45ec4add836a0f1406d485387be06d23fcc56302e5) (ReplayFast.packedGroup 6 0x9523fcc5e50c6a397c010425584aa1fe491c50cf828a1df499580c0a09f38dc3c28e2e85bf0b7c62b40ab83ea02ac8d8483f875a0f6216fc83f18ae0b7c046829b11e53c26303920a9a57328467c922d24e2346a16fc1ab1a563c241a2802d05be34ac784834504853c268278185011a433c784883f1b75433e8278242a0a7451c849849722c1413e62b8d2b23ca0f8c1ee802d20a605d447981ab17860234904832f0d661af493b85550b76413c09b839317562ffc61d8c4d249231e4064812102d234e440d90cf06be026441b8785041549d65d58bff187616c4938c0c92545492609b8bab17fe313462281210e16433a910c5e90bc21d22904c1ab23d30a145e1504f85ce0b54288815d1bfa175c317811d09221a820d1c1a3209d403682881a32019414e62b817f23ca02343fa88f2a09f1d843b1904f08524132807c2e5201e3efc829903926be1bdc81f8745038e18bc827500f8116068c002900f25da1bdc90492b8a39b14fc25e8405242141ee1428d289e131fd47845047851e0a1467e4d2ba08e34ac93750479a56411c0c287f50119411e69582429f17064c0c882649e5744dc874820320913b8e1d08d3902220aa203dc26900f60992732c0d728c933161758cc5034938e6309869c9bfb1e0494b4dbd8b2210142764db981924f5c63c4da1941201a41314d2b811a34461cb921698f30edc6b24a318efe38e2516c2850526349a504ca0904d1022e04580b7001e07d4a2f8a0984c618e427347f38b224922178ca0918d6028468842498f5e31e2048c09126dd090e41f824283474c3c01a800f016d02360d1877b074609246958143030a02341e98245a3ae36a2046c249030a068c695814303560e8c3bd824505e20ac41e583810b360e8c88488d1011a49c2178ca2d146207ac6cc8249034634ac2cd83a3048a0cbc0d5910911a2199c173815d01321fcc6de8db91c8a0bc46d08dbc9a871ed462c4a31849228c2516c249030a068c69583a3145a350c6d4c59b028644248e4865b0181350e1248d430f6a35b2695c1870493068c1d1877b048a06ac1ee802d0492166c88488d105ce0b548e6815c8493068c12288b9074606ac0da834502fe2f6412480c117861a8c6954d918b2e49b434091c89a5707ac5c88bff25ea0ed40d68d90849306ac1228bd9036a0d141244a09813e4af2124cd9918b22ffc39881ad049230ea0d1c1a318ad1c1e38387d2816316641d080b0848737f43da8dba8347068c1218175107f1f0460847879a561ebc67e4243a3ca09140c283dd068a42bc0c283e724e9068e12281ab02fe068c0c383e3068a0f9c5e18bd917fe03041e990af035606d41228a0918ae030435183b503d606b488b82430f0e20fc5c8880f28a528260da81450efa0f4c16a83812726198c0fc8007001e024403e81ad25310aa666293cd05d5091612283a102860aa43be8da90b36442450483d30182475c32d91c89caf512423f4de58f8a349a6d4cfa31bc93316175861705dd0aa662c8cc50f6a0aa46d48db98f6236e26d4c2a9035609141788d4319fa07ac1d08e451b43368466b8da89bcb0aa46084cc598b2331462b4cd7877a032c35885af08da2112662c2a90f5e304265cc39304164b1c3c442f19cae0bc46a14a09830a0aa61228175175609141d0817526220f1c70581ab07d20aa41378bd919722f0a33ec1eb25fd0aa612283a126220f1c1f4826f055244240ba8e450dc6382c93b85bb17562f646f2881f100206ac5e18cef185d0aa65ec9307055209141d0867d078e0fa4137817503d62eac62a80c714110bb61768381032e07a410348f5818e23d265cc1eb18aa282697f8c3a91eb3e2c71a467da4e60aa61228175175609141d093111fce4c1c33e81ab11ea1b8c3659277055216ec0a08c5717b21ddc1c981eb077637944edc82106c123d60a08245074205d498883c71c163f9c13793070cfa06ac62b8bd918764c943bb839303d60eec93e8e950132028c40d86a3185e1f6c93b85990552158417693d109291b2e176861314111a2647a879a8cfb09141d0817502861c145ec86cb0c1e47943be83c71fce475c13786e301b6382c93b87a10b3e1bdc98381eb1cca335c4ed91e9198a19f43448d030c7a411c7718cb89ccb07ac0a183a10efa475c307870503560eec0b3881f108209044bd92210cfa06b46818bfe91c7057402890aa8d9706ac12283a102ea050c79580991a724c443be83c7260e028c4718cc50b32057416d83811cca125425386ca91c73cac12283a102ea2f640d5809926220f1c7f3826f260e07ac70580db1a7245f447183bb03d63f9c13780990e0a315c9108c4518760e4c2cc857f0b6249f43c4815d103e080c174884120f609040e780eea62309149888bd8a64f1a8ca165311835605d45e1827526213cae0d5824517b205d4795826f23ca0f1c705932598ae2f0c5d58c3b072607ac1dd917d24fa1ff441a881f01d208144209316a62306ac5e18c59175607ac0638c3b0d623a52795c24517b20e840ba8fe707d20f04795522198ae2f0c617827503d647a28f2d30d18ad3cae66c81ab18ae2f0c62c8bff175609d40f583930282031c17c8f2aa39b02341c04d69a77603a2122c2451721358e1f48d53878a05fa178c27f04ea33f2122c1871aa60bc41d1824511721e3c3c886670b2e47926a9c1ab19d6)) (q (ReplayFast.packedGroup 6 0x481a045c34117d500d601a818680eb1e1c459403580ea02341cc83e50cd201d41f28399011a00d46388c7318d60ccc142819921d24f4ca178eb6806b2ffc03a836306ce08f41cc83e5006a0e0c19982ab01160cf4408884b17861fe60cc82490f0a0b2a045c075073247a201ac08d19ea0a1404f8cef20924b2404590e9000a00d4504900103be071489a910f0c66393a3c3c86b07b108f60c38075011a0e641f2823d0cd336146cb83330cd108f603a8399036a0f94046823d18e231b46398c6b076a06b419981eb1da2443c78b885d037e3b9a11ec075073206d4677813f07ca0e0c0bf8cc5047a34f467c8d731d8908f60da8bd9076a06b4768910f1c0e06fc11e885c82a30e342c0810302a119a66c2907b1a523c440cc9049259243a219ecb5317850cde1db8c6e860f175c39042f9819235ea03ac18700ea0f0c1f4809b011a05fc93990cf018244cc12d86ff0ba603e415d4249813e4b445a9407580ea061a0dcc04726ad01d662b808d037206d403a8d6f19f234f47628c73071e35ca03ac1b900ea09241ef82a119de479485787f901822f6437181ad22361e1488e4249836a0fa41d583c7078a0be466c913b1e2e1e1412481ad10ba3b44887823d1c0d0926675819925b106e66b1829d11e5063609085ad060e505c0b24101811a2faa03ac1b911c61c1404680751ade33e46cb8ec518e60e3c0cc8285013e204c40884e91072212c337887b1b2a0cdc04dc29b242d01d604688e327a606e438280750306411c19b809b1b0a34a46dd82ab03320e2c1d683d910920b2a04dc08d066e1c1404d8101193209241c782ab1a0e1e1a080d0e903321e1c67e87f51bc9026e046833d0fea20ca03ac705011a0f0c1f4826f053620cc155833300ea34a47888c971bf206641c582cb20763b5476b884d109e02f440088390fce082410289af029a1b640f480ff01e243ec1c090c31ba211849e280fb242101d638283c307d20a6c4198333055609bc11a808d071e325464c807518d631946448199076e3594165884b103901d61c783330556341c2c3813f071e1ddc1558a07140632846938d1b1a560edc6b28db900e601d440d809b101e23943ed91b90f120404334818c992b20cc1c78333055632549788d078332341c5a94833811a36146388d8319ea027c33784e88373061c4718d6307be33bc0dc90af0ff203043518bff036a02346628d530eee0e3c5ec83b5035a3bcc69988328ff3036c6b58e0b210206b46c741b991c606d46b183df19de02340bf8cc50372354c1c787f919f234f47628c731ae706647b34d539a523c44720819920824b2487047f997b236640d68d531de631ac0f5885c837306e40db87f90bc2003c0fc4d53827e366442e8d3383d62f0a662c08d1b0a31c46628d3290bb0e3c3bb82ab10ba0d8441988570fce50043cc8eea9a0f50ec4084cd9811a36146388d33196a33d46c38cd91e9933be0468cb6998b33d47668d7a996f2ffc1998bea85f302341998c711a6632d467a8d87027e0e4406381eb05f1238e471818699330f3c86785bf01824f1407c825b02e509261248c98867b361c3d78d72866f0cdc6b7833d1b110cde19983371ae5238e8dd8d5307d209bc14e817f11c607a493990af01821a8c62b8bff0eee02345ec83b5035a2fac1c783331de620ca648d1ed0599238e0a2808d24e61df41c093c501f2005c0088eb08ff30514a1e81b700d205cc0088563278d1ab6004801100f913a62c3839525aa1faa25dc22f045600fc9dc44b98032002c05c42eb807e00f417542dfa0923f2c84342a98d7e341a0d5c6390d8503161c3820a811b06ac0a182df07461dec04680c5030a0f3c8eb82a91b52350a154c0c5182106ae0c380c585be0e8c0d580c505520d1451684b90b3605d446882e702ba02645ff8c3b1b722eaa25cc08d07860b7c1d1877b005a475c062817f0cea13a2154c08d07860b7c1d1877b035600b427483e909760ac494090cf097237f491c817f0f224a1c19282a90e261c6439e88e2897702341e182df074613a43bd802d23ae03140d586ad0b3605d488488d10e261c6425d869f0ff20b6c248815c8ff30b7c4688719221206ac04683c307461dec8eb871309761a7c05883e904de0e0491c8cc504a2093c08392770f4216ec09b87490ff218ec037807124e923b682a876d20ad1ab61d1877b005a475c0bf86759b2212c2335c051254d0aa60ab82a88aa7003c00280ba89d3031489c44bb878617ac2f086bf1e66231225cc3c30aaa157499592768773006c00680b685e30e8c38d85930f29068e1df8cb6818b02341e182df07461dec0d5829b1c8a0fa401680c50fea1af4359817f24ee166c46885bb05ce0b54274815d0702099c0fa8ebd01ad031604683c305be0e8c14d83e9068a391445c81ab20a605d405e82f12412068c5e18b9119222034409881711da20044488c5917fe3934728873117fe0ee44ba8979188a30bc03980750b0230ec2d7855319de11fc3cd84bb0972031433a866b0d5a1f720d1cfbf18b2068c8068bff0e62403a829c2df07461dec01691d71c8a02340d5817f0b36442446886870cf61c4c17382d502ba0e040fa80bb001a0014a2c8b2b23d2316416f83a30b362344173815d011a4a9c13393210c7a2ffc61d873120a5044e20681132421397e6228539184109560a283c90626) (q (ReplayFast.packedGroup 6 0x32040e381df1ff132067f681d321c531968829027038a44a262acc55221e444c0f38ff498ab315480481d1200131560e981cf226900f63068609255e08b4115803d1f35290e306932880c7018c0329286945b09d46a0423b847608dc8964a05847e4532471c537174d1fe633b8cb88e070ed4a0046758a6e3032335c5331781191619c8afa8aa309fc1448bb2875b1684280431b801e372217cc0a50ce21fe2127c8d1283e4422126c55d11c6008a0dac59324f61e420d0c70f18c9016e15587da806b3654046805b069a016c89c83c7006a0e6c33a83e918aa06842588da9054106861e3839b07d2050c0da81a10b761e8c93b86350efa475c35f8cb51b31068665b81371b0a41cc70582f9052e1c0c0cc90c9285e4f7c96481a100720eb20dac77d01b634341279255256a1e8202dd139078e00d41cd81430efa093418d8c8100b606d40f7826187020c2413141b58cea44e462a83c7190206d4784942f04c20be48f3870284c344e41e38c551902016c0da8f09145a191484641b5806a44246cc405b806a0e6c89c83c7190219d41268c5506361df40a18dbb1e12016c0f7838106120ae4186826525961afc36082930c8a45643a691570c1e19ac6b9405ba2720f1c1268dbb1e1200d41cd8c8118aa0c6c3be814323ae50bc02d86bf0d82098412f838105720c340da88d10c1e0aa450291e7148506d65168667036a1544322874d22b1016e6dd942f145a44e41e3824d1e12320433a831b24be0c5413281f501ae016c95c4c8187ce093218dc24d22720f1c01a86751902036c70583e718aa1ef418d8f09211a1d5436a90932682424218dd10918ad093689c9281078e00d41cd867502861df41f48db90636497c12686bf0d82095c1c0832918e60adc09a80511b76183c46891be863744e401a839b078e36e43be814323ae1cf418d86bf0f3a32d48df431ba2721cf493b85551b760c6c6c384b0863744e41e3803507360fa46dc867525021cf493b85550efa050c18d91d704da0dd40fb90a11bde04d400a8de49bdf44e401a877d078e050c1cd91d7003e379693591be9b0f44e41e3803507361df40a191d71bca00546c391be9bcb00d41cd9139078e19d492a877d0286475c06b92a7000e006c0ae811b237e2344340927a9b7700d488491be86370c6c91c4db9806a0e6c89c83c707d20a8462a84b11b531f7c6cc4cb5828632d26c2ce9b17fd32d62cd8f1885f30be465a4d3d8c2e1c82648cd3d1922361269ec70d1a7936663de8c569b2f365c84b876d2129365e3b892be909f336442785f29b2b19d40c24d898daa1b448534d27802e0adc8af424587a6050c3be83a9048919d601a81751a4e00d40ba91390efa0f4c0a191d71b5249ba18ec31d0ce90eb61d68d890db2404c07090989b13404407090969a4f0ea493743ada0b21b6482b4075875a01d201ac035030d0b1e00382c6806b00d40bf4249800e001406b408b834e00442ed82ba806b00d489c83c704920e641f4808d028a44cc0608c6d061a349c7778622806b061c1f382492272022c10c821d030e02341e38035287e1e3c2aa85930c2e325e3a587a28117022c0bf484f80a2006c06a408ba27244cc0608d95030e44e40468249006a325c2c98d890232022c6cb884f17d5365e85a90b7038e42c26cad343245d270e36f861713851c9e30a8726849309240c34d91828a1df48eb8d909b1f43bc3b690f09b130f1c1ce920b0c12181c3c74249849205fa6c3c68124d519d607c8d86849309241ce814522721df41e391d70ce9361e37f82ba9b070aac0c6c3b7031909260468beb18aa315c5c882491785349e3be830d062e0e0412f85d28aa345748ab91170aa2071c87b42bf8b5e032c6934205871a16049f74155827e0afc10281549afb0e9473f4249852606643378248905316541d280af105135ee034921e9ae7057492882289adf031c0774d6b877a38d2427c84f1721354e91493fe9a7b1c2c6be4d33a7a650bc3c74d2b808608a2694c63b25251f6e0f5838b0fb532a63488ca89a4f1ac49ff4789871e1e2268dc007273d341e7908d6499f30cc46f74cf58032004c7324cef874e0e02675d1ad25ad01d6198807498cb0e34632815099b3006400980d4998b024c2394ca18d061a546814c9587a61df40a291d7192a47f264cc0170022036264bc399078e1df40a291d7287e325634191c899231c3c6f84c89876a4fca63fc68f09761e3a639c2b9064931c61e491de98df0a0c0764875850621d23efc3a70fbd31b61e28c6b869a0fa2632c1031921280e346878c935f006400580b691eb1bdc3a248f3906e31fa471c667287d22ce1ce879090f70f347cb4875877623d2435c1030e1e0b3242ec6310be50b1e00280d885830f2c9844205858e0b0498d8204857f0e2c15f484f820631123fcd4251d8e21d219ec2c30409024612f8090857f2034409885b10720d7c15f8204836b183c90a410183d645f201acc57172200d4080833d1022212c4098839071e06d45e182850332027c3fc835f040906d6046808a806b06d401a83c1073245ea199c613066521360d88262909308ac419c03f0f0f18340d3424d849a4dca334d3d71ac90cce01c81a6836b06d48df423d8c1a08b20dacc57036a0a745c8839504de0cca0dacc57172208f40da83950667040419e8bd91ae62f0a11ec0350782) (ReplayFast.packedGroup 6 0x384c13282391aa235343d58d4e84b34e94717860d0a1e096471b86550c9e11843178e270ea238ea12cc60d0efe1dec92882590c033a0c38f450f9c3e17fc30684e10f021dfc2ad877b0efa063c37886e51c2e38cc33c8e031066143c71d862f0be618049288b730ca6515438f46018ef638dc8278a8508c21d8c713450f9c3e156c3bd877d0ad21e6472a862705ca13cc7048e37209e13446fa44e1885e143c96f84e10c1a33cc9239329208218043a68e37120e39563ac8e1a9a771e043bd86eb0d35180696f842f19e6491c30084e10a1e18349949041086a34ec3a68f6e9a774b7c2178cf3248e1804270850f201a096448386f11ca9180696f842f19e6491c28784e10c1a4ca482087810efe1dec3be818f16c23e043cc8d3b0c6617cc969860115de3e0c3c28f7e9a774b7c2178cf3248e143c270900d1c46403c69d81cb1e45395621a8f1f03c23cfa694c56d0ab6414c78d849499e74b7c287842f19e6143480685cf0a8933ce96f850f1f82403472a84e100861e1c1bc862724a233cc30681a506d6173c694821b1ac6061a694d2df0a1e3f0480685cf1caa1384021878706f2189c9288cf30ada0dac1b9855b092a088c6944fc189c210bc24784e389c6195272ac4e1085e195427190c309c210bc32a84e31caa086c1b5883316aa4b7c28783730ab615a480684f305ca173c694c3e9030d138e2b6855b09c64f44375849489c70df41b586910de208ba270d04925be143c217836b06f23f047158f7b27a206e4923850d08722d548238d2909c2138c8d482eea093143c96f9049085e491c84a90b11c4610dc2e78e26a16310ec22185cf1ee941268248e230866387a84ac50f25be10bc1b583792162388c21b84331c4e425470f50b18a1e10bc1b58379088210ec2218f5b1eea42569e881b90a1a34a45aa84e109c6061c1f382ee9a53049c9e8450f885e143c6c290b08a1f143c85190951eca063c30c8eb11e0e10bc2869247037234a486790c91f41433e17290b6a19315a4382933905c642de0e78f4a9a53143c85190951eca1864217818f0ac60fd42ad87810ada0dfc694850d09c23e843a68fa48a1f425421784430a1e14343aa856307ea063c2ad87810ada0dfc30c8d291f2a13843b08fba8a1f1dfc3be8f61216e143c7b850b78eba1d3c79f89071edd42d67b490531e3d42c685186471c55425632390a3212a38ac2178d84a147063c306885ca12b10fc7c4909520f63e9448390a18e9a3e8284cc6e90d85425e83d837306f2488c1965095885e109c4d1cf4b06e60de44d19083839e3c1a4d1d321134610aa758c7810efe0fd47584ecd8a1a138c76650818efe1df431e8742a0f71dfc3be850f8c76143c3a150739f061d3c7c24127808e0df41b58126920f1dfc3bd82e51a79049e0938907045d41665fa8339180d2a1e5418a850f562a1a82bc98d0f52261a42ec7810efe0fd442e50538dde414a82ac3f51a51414e3c0877b043a38e2824c43b08823d6a823cf890876389a820ce3b1f0a10d47b8500f9c263bfc21a8efaa01b40347138f75086a3d82806d00d1c3e10e47ad500d886210fc7114ffb8ede1d547ab4ff98eb61dcc7ab4ff79e86016477b4fed8eba1d6c7a34fcb8f021dfc0c783f30c3217ca7e0cf7b1eca10d471545f98bf617e47b74fbd8a1a129420b4fb1839a3ef202fc05f27513e6e40b8adc9f2f18547734f67912a205c51042d785ae4692344c5b3077a49f435888210d1119f6066867c9e7b1df479e4f4d878e1e8a799c02b0bfe100a759c03f043606942eb8eb28a37146c9fc4f2184364f4278dc21b1ca921e631592a08cf311dc01788790cf13c6621a90fe9e2f30c45e280a517253c462c884ec842f0e6410b4f0991361712779c39d0f1d3bae2c7815c9dcf162429e91b69a0b0e7c1ba8d049dbf0e747224ed987a21e8276ac631084906ee34081ba9c0b03349fd45058b5a14126edc29d1c09053e2c2814e9b930edc6ed4ca783ee329a1bdc37b0046199c1b4822e90e30e444384a059b76372211dc23b2106428c11c908a847708ec50291109da30e440a94ecd89c20bba762c0c71db13af60078005016d3ac631f85f281cb3ec40728fcf01ce40da74dce0b1c1b406470690269bf337e481381cd1ff1039607180e51f8139fe2b3855909e11e561d187949ccb005c00480ba9c6b063c71a4e518b361e52727c1d31de1315662a8f1a9a730e8469c413d898204f2726c57b1199315695981e103ca3d2a429c85318a939061c481529c17382c8c18435232138d60c9822a9c1b10cc8104e0b887611048bf4d9d8aee15d46ce4e078cce008a6fcc1cb03ca44a26f8c60b082937be1cf929a93d71ecc4f54de5874651643ca4dc9a1de44440e2900690a7214c6e481cd03c63fda6e4c8531ff607248084dbb9b763fe40e08fec9b77075c0e590e298c302846304db993da2424139890293db0a2413f89ec9b53177c2f686a089bf15e42bd85771909136626f84d89b330e7c7064d95901e28826c3c39f27ed103e308840e98e70f3439b8c729b0b01849d44d55903205926a0c0a3013e318a65cc5330a6e310a65bc2dd1aa932063be82b1271103f60b580fc83b7076c65b8c81038e077c76f4cb783b6079c0e88ede99033fac0e990e083b7320465b81c303b63b7a65bd119038a4042640d0fb21ca073c7f74c6598ca)))) (q (q (ReplayFast.packedGroup 6 0x14499f93591d950146270887f23f623bc75781ab0ee63d52018c767000300c43b08000805f47dc2e24001805e09647d28f891eca00c40fd877f06e61df41bc80510bae184c3a187451f3213d428982f71d860c8c00080831c5500060e480011f3a00ae374874c800300ac02b860307da13843128659083e21fc441888523f6202c201812500021c244584051805e09647d281fb1f123d9401887810ada1dfc2ad818f05de010c0d282ff0c7a17cc028924d0392414c64f88df05323e6424a8e631f3a1b4423b8a9885ff3d2c78381cf17fa38aa177cf4b0e0a1e043bf836b06f2063c17781a7001a00e42f982359c5618f4841403183f600bc12c84e10efe0dcc3bd877d06f208d47b28f891e963e847d2861724a23aa438f8031098e10047cc85ff080621cc94882ff1e0e073c43c8e2b09ea0f5a17fc77b0c2e1dfc38f84e10f02063c31e82fe8803414c0e4423583f608d42fd85f703c63cfa11ac2351f260c8630b8600846b07ec11a92510c2e18840fd802f09c21dfc3bd832b1eae3cfc74f80310e3e131c20188732522100419090811d7213d402b841e8803188420c84e106e61df41bc8ff71dee107c0e984f51c360f5e3a3852706450cae0f381d106562ff4709432b8c2e13843c0877f0ef6063c0418e3b0c7a1c7c17fd0810be614fc4b242359eaa079c0e88e3701063c4a0fdc02f04b207ec48382351f423eec1938f1303a62ff471b4235805e08d412c87611f4908d60fd890704b213843b08059046a3aa202ccf650c060c9c78380590c56062c1f6855b0ef61df42b480ff09a227bc27988730d924a4417f8879234218d427a8f9d0e8e0bdc0d786b10d561c1c6fa43278efe1df431e83150e890bfe3bf877d0e861d1427a831510f23c1a11ac25909c21dfc3be83e105c64f8c2fa85d70c260d343a1831509ea2ff43b08f651c563e64783802b10f2072c43f8f2d23f6086c20084771cc507ee12c89071f261d847c441ab80720b8c356811a805f00bc12c87f6805f09640178fed1f1100be0d5802f03f61b3c12c81c90dd208d47ce41c99e963cb462a81c901063c1a11ac2591e9618a43cc82ff0a4e38ac62a81cf046a3c1a17fcf4b0e5610642b183730efa0de42b48ec30a520c9c27f82ff1b2508d612c90531f3217fc01584e1065621fc44091fb11a610042b78477046a3acc731432ba646490c74541fb84b2143a0d5c2591eca3d8479f81e703a2387c0418efa805f0f5c12c87551eca3e247ce802f03563cb43a681fb08c638ac19587f7920e1332195d0b71e0d07ee7cc84e10ef61df40fd832b1bae1edc2e78dd0865713842b6855b0efa1eac337866d1a16371c10d849483f713843bd877d1baa374c3d685cf1b9d06ae12c8f65005e3e643c0877d03f606ac78341fb84b21b6c270877b039607247158f4b08c6241c6e987851f4100be27087810ef6012c30990530d3638e47318f2d08ea07ec0178927080221dc19587f71e0e391c4028e8a924f180c7d089070eb23d2a195d0531e5a138443992910656072c76185271c551d363c0877d04ae39b2396ce2f20a6385a2fbc5fb0bee42d2293c03908c64a3a287c72b099a241c7fd43d787ae1b5428743e180860f82287c77d0f3231721ffcf4f03ce38ba041c03908c6020a1ebc2591f1213843be879907ae3e841ff8f990096414c7318f2d0dae37542318e2b01ce2de21ffc7990da20ffa1ebc7990efa241c1eb90531f321b4462e43d79e960dac1b9877d1e5a0fa436b83d71b8113363aa90a087ff1dec3be87851bfd0966287846104b2183427085270e5a180449383ff1ec23e4c2668ea50c4e07847a344cd93de21cc948832b0e990ffe396875104b21cb428784610e56149c3068601124e0784970887f23f613847b78f5507fe189c2668eae87ff00ac79983ff16e611d469d49279e521d4479b474d9d7e072c0f08f0325c63d1a396c5270a1e118412c860d0832156c2b4818f0c0213b44fd874d124e3cec01486eb247a1cb2493c78106fa1dfc2b183730ef61df42b4862f0e8a1d0c46c85f30c9e51b437586e5062e3e347d68265124d27ee20c877f0ac61df42b48f1f1ee223640e58efa8e9b199c28784610ad2156c306860109da149c12c84190f020df43bf856306e61dec3be818f0e9a18bc3a2874311b217cc327946d0dca0c5c13289fb124e3c4c0e58f3693f73ca40e58f02924f132c55f892714561dac13d8eb68e9b143c230860d0c023e543b18fba8e5b072c78a45278a1e118412c860d07da156c3bd856920a61bc446d864f247a187431785270c0213b45b98659150a1d343968f711f763e5478a84cb13f6062c6f9870710e51d362ff85fd1edd1cb632c8563083215a4317851f0c3a1df4396874d1f251cb61f684f925c237dc56288850e5a22c25b9cfad1f1a1d440144a858a1e1184306825920a61bc446d864f0c5e1b4429346018efe1dec92886008a4f13847b68f911f523ee401585ff25c221fc8fd852711de3ed49288eac926f11dc0708f6d273a3a0233cc9370cda2472287c2590a1e1bc469484ae8a1f01c428786330c5e19e493f8f3b0e9a241c79b46798c5e18cc0e581e11e2a3bdc3a689071e25143e30684e10f021dfc0c789650be509669d282590dd6414c28784610c1a193c713862f0eae38ea287ce170c1a13841be83730ef61df45b092651c66) (ReplayFast.packedGroup 6 0x100c3d78a6c88072a6400a800d003605e40bd80d713be02e44da80c9014238fa200c3f5002a006c2008aef154619b47bf8fa9092e1f147478a7902f2035a200c015001a0fcc00d86a51c663ea43dc86db0f563cd454e8a73126e05ec05c8e6a87ff0c3c2f585e50d86248c498893d0cf21a947d443f987e60fd41bf8469002a003403e43d794ba1f1454c437f83562592195c9df018e28da193c0c915550c861908a990cee283a190c66d0cde27e2187c4a512310bfe0ec81c1225108d62da852083f70f0c94a41ab83f610bc0d541fb885e17942ee83f507e607ec17b86510de20bfc11a81d7061d08d61f983f503f60bdc21785dd0bca194437882ff046a26548068015001a4e6c19084350396449a190c3f303964482187c23503f60fd41f98f1922050bfe11a81fb07ea0fcc89f843522850bf64c687b7130108d6217823503f610fc21c83f307ea0bdc4ca900d002a0034378913d0396075c88f93a721f90bde7058439088610fc8c042ef8b7615c212cc431086e406a0fdc25903f625ea12cc42f0bca1774329853b04b10b8e1cb8fe684b30fd41f98e0c84ab17ac2f285dd0bde2b3454a866d15ad08d625981fb87e60fd480681fb046a10c421c8e1d03c508e621e9022846b0fcc1fa900d046a38840f1423587e60fd4806899503c507ee1f983f5201a07ec0f1c3f707f2078a0fdc3f507e6265471241e38b9a07862e485708393020456e41ab802a003403f412785324ed2092c4c910c1020e06481a2810302849f8405f8b9601663be85b7238d015e187935a80a3175c2f0869e80731b9446d40318b6e12ca015c58d1165000600081b90c3200ac172803100a2491c45d84e300710146000802b006206e4172845900731dc43b68f4a806300ac00081b900620b947a38fcb0eb21dbc7ca862f1f1100ae00093d1006200ac30c83e10ab615a42788fbd082e35f4247848d06fa0dac8cf822e805700c4000803908b2017c000803908b2116c7e5802b0c7a01440f381d11c25014600082351f9500ae000803908b200c401580511f4100ae018802a807300c402c805700be02140f3803880bf015c3b08f5480b30004013808500623f2c30e84e1214618b4317863300b2386c7a18f4f1e8e3d4c7ab8ef707da1964970818b10fe3d542fe86f5119501661bc83730c5e18cc19280590ac615a428f8e131c76388c71382fd09f2362a02cc6330c5e073c781875f1e29015e7d08f4b00a31dac7c44031800206e41b583790062115c766403180024f44018812680731d8471b4031800206e41bf837327a220948d4402b9fda3fe47ca4001800200ac018803901063dea01cc60d2146388c2328b6100723e02018c02b00a2000427087810efe156c3bd8569031e015c7ad8f7b07d617fc30680590c4e241c75084f31f0627bc268887300be00c42f9405f8c3a18b431786331f023e1477f86590dea062c3e9405980023d0c02c80011e8601440c7877f0f0218342f980011eb607840e78f231dfe34a49808c9f1d0a396c23b80e11239016631981cf1dfd015e01590a300ae3d2c0e78f070c7e0164851818f1d62185c7d0876b1e95015e851802b120e3e8402b90a309c2113483d84271f4a3b0c84b93211e0e0c0c5fa40599f12113493189a280af1d8c7c4402b80be0204320800100b2015c7c08f4303c60744015405780ae38cc0438c5480b3049402b8e33010e385c0d58058824b241c0008e231f062ff43b38f748103017c00080811f0207940e9802b9e4600ac77f408180be020448381251f6a07240e98f0e83934c8418a874f1f71049604381ab03ca393a040c05f0102021c0f38f52810f1e043be863721310206038812480bf0204043805f0392063c0e981e71dee3ac430b8f550ece488c2268f468393386c3b4875d0ee638dc1958e26810f017c48380870ec238dc7dd81d3064e3c4a043c9070c821332040c05f0002388c04081d31dfe0c9c48390728103079c7a1405f8002015c01c84631eea017c3b98f4280bf000404387671f0500e601c86a309c20df42b1837300be4d540408eff1d0a09b402e823f1a922cdc0b980c9194906ae2b185690c7e4c8403691f9062a48cc907844d0a4504963208c5480a300040288f7f20a63c8c0928f7b0356388c0f181cd1e863bfc9af808720e506ae0928f7b20a607947914125a0a63c8c0258e5b0c261e043bf877d031e1bac0928e2301ce072c77f86330be645d44918931127a1a947c041259e4613841be8373007211945898b611dfe3e041328239240501460c790a300a23e6430990531d623cb478381cb0107015c715405180a2414c02b8e2f0f021dfc1b58379031e0ffc0e98f0b165218fc99089c304aa0c547d68029010611343a88f8c810718fc93085630ad210ac9e4852280a3063c0418eb10c26488c22880508107016477881d300ae1cb202cc1cd03ca384c02bc4511b0900c63c28abe8003096402b8f65000214ac20c803108d213842ad877b0ad20c842768fa11b9a1dac26587511aee3d2c7d282e300b23aa202bc031000214ac20c877f0ac61df42b487670eb60c8471b8fbb03a6236478940519c5e07947984031800214ac19080010a5609642ad856909da00c47b28fa100a24ebc7614051899614ac20c85630ad2047c27d8521188500c6000852b0ad2156c276803909c218842fc80311ede)) (q (ReplayFast.packedGroup 6 0x18c42643d78f3a1d0a195c04727a24ed49ab432183320822024c00d00920152187c00911a9078e3d987cd1b4906260068c73055100ce0c4860500661f7200dc8a3111d00360f1897b001a006a02cc5b70f3d006e20085f4802b0f34913400d83c625ec2fb800d0ade0c3c02c80150036035c240832b02fd0c3e02c832105fb16fc93b405f868a493a018c3c70bf5007e1e1829723bd00360f183f703c625ec00680590b9a0bf2006c4e307ae078c187801f12f617942ee83f5002a00341f982fd00fa193c01885bb2495007e271801f03c6107a00fc05f02ea050c2f58595238e167c0f1897b094e007c4a5898d12d623ec4b28947050a01e41df8e5883ab23842ff81d503b2070488c45ff9d76070c97245f9878e1e8202fc1e300bd138e27185f783c60fde1fb897a8643078c190897a8bd71dec3be90568b970df42ff450f800208a2217d0e121d2072c7f5405980b225ec0f1c5cf03c5100600f840088070e5c20144018f9a1ecc53c405980b20fde00f83218f66263212ac285033240e2077c5110f4501662fc842f0bea180412a91750bf201640778321073a0f1c6c884b08773168c2e24321877210043be85b70b9617ac2ee869d07ee0fcc8e3849500820c845718a130ce22a72271c5f90ade10be2e7897a880315bc4bd425582fe03be8ba840100bf143c4bd4059a2ea1df42f585e5002a006c02c814308020e9402f83c70d8e07bc14b825501de0fa406b8261141109562cc84b080bf45d402c84010c0501662f585e50d8e45d4006801b09c602e4310805900be10bc4bd405f84aa45d402f85f884ab138c2f585dd00b21a6c8ba85e50d8e006c00680b90c4217e42ae80410bee173c12a4059a2ea17e43128ce300b118968ba85eb0bca1b1c271801b001a02e4310860280b3163402c462183de0f443be85eb0bba00341cc8297045e08a4333869b0bf636340d346038bea25ea2fbd17501de4962271c5f70fbe17e42e784e312f517de2fc852b0bd617944da860112f615ec3df8ae3074e1b1c55585a30b8a22fc407888d0fbe07bc49889b5001a006c05c8a9901421bb423f83890cce17dc53646018b9e17e22ffc00104550be61c882f88bfb00041be836b052e08aa2fdc39d07d117e64c081e30f9225ea0fdc29703f517de14b822e8beb1f343e48a6c8adf138c4c0442f885e29b43e38ae2885f1f0c21744e38f86261a217c7cf14e506ae2e288911181007e3e6801e81df051427140398fca23042e2401f91f6007c01c89470ade00542f285dd001a06ac14e829b034a493414d829d04de10bc06485f501de0eec4a845f580e20f9c37881da885f289c4fe80c707762c740778a8b00f2129c53f41ab8ade006c00a80d7035617d4513827b018e0eec0778071085d17d600a801b01ae06ac00680c900fa2544217c5e5002a06ac92685dd001a09ec17d907f034e06b4171895a83570f1c35e86b3085e099c97683671fcd00e63e8801f91f617d44b085bf0bca17741fa8015001a0fcc00d92770fea44cc06c924d0ba64d642fb83991fce007c0d5803908d2287c53f80cb083917de2ee800d034a252c2f28015249a0a1437292b88beb16fc2ee8015001a258414e9277034a237c373807d0bdf0f9c0ed45cd818205fa2b7c5a30b4e274a2b6c0cb27fd156e40c85c485c70d141714527a4fa11b4702450f8f922602195c30f0656107a224c3bb1add0cae3ef85e50bba005400681a5054249340ba807d0c9e005400d80d5083a4ae4195890d04fa24c2195c2930655107e258830fa2121bbc46891090d1e0ea42cd841f02ba05d476f80150a1e026c293830f26261122187cedf11a2442434781750752166c20f815d12f6143c04d83e907563f9c1eb859f0a56139418787b312790c3e18785750b8a22f48d989eb02ce35940638a268a4f0f5c2cf8527263e06aa293c91913ea29ec4e68b1d143d143e46891090752166c20f815d0bba005400685ef261606ac03e896508931bac22444e38efa4b9a270c68d221113462c0870f238913361d3868f0f1d132e1d393fc89930544a0484d6898f09cc24bc1eb08ef033474a445b84fa4ae222bc593089b1a3ca1f442f8d7a09a2213c68f165d107e006801b1dbe3a3405d441787520572201c345272d007e00f8015062e4bea0c6c2ab066a1ccc0c643f98b2613ba1ebc77b0286166c8e3432385620d141e0832282c7030c0b1437f8dd20302193d3ff10a22032187c9d7151e28ac58e89fe83c70dfc255830f0b1a078c1b48e0723f9078e3bd81e2861f100c193877d035617ac2ee83d7061e078c34d867900810f5e0d583f9064e100c20085b70efa17ac2f285dd002a078c1b891eb244e1b1c1eb8a7f155e129434d8a8b0cda01021ebc5e50bba19440a285eb0bba0054006801b094a1a6c05c804100aa0f5c4f28a9d019238f405089ba87af0c84336829707ad100e19384010efa06ac00a800d00362a0c55589b5126212940f18a99017205148f580a1147a277a200c1430b1e01621ffc29723dd0c9e0d583f90bd6177419384010d350c9e2f585e50d86005400683ff03c605140a191eb0082100425792a908ca100c4988a9913be26d405083271c79100e00692a9002a47ac33c86d11cd23a440708e3087ff0ffc200c4a5150d0ffe257846507fe2aac55787ab15650ffe1ff85eb0bca1b0c2008ae315d2) (q (ReplayFast.packedGroup 6 0x29d43db8a688307119c16f80bf054e0a7c41281830fea10bc415841714b120ae14f83cf054e09bc0c881930aee1ba413680c3119a21344cd482585be0a7c05f935d10310fce0c98195073a0f7c1f94467817e25da217c9f10f76285220bc7bb153d0f8e2d38b1c85d70e3437642df8016004c03e801d07c60b7c2cd82ea85bf00741f182df082e0bae21788d485bf00741f180bf0322063c1758187030a20640b788d505f603847fa8fe903860b7a1f1c28f050a27c2175c01d017e061c00e80bf2016206205fc0130b1a02fc40c83a905d60f8ca0a882b02ba442423383c913da209498986eb11a520961ea829e88cf02fc1d483e30b1a50540bb882b02ba0bac1ea88fb03fe202c4f68cd9053e0b7e009931305bd0f8e1f182eb817e05ec4ae40bf817e257425c877b032606541ce890d07be0baa217c8e1104902fe23383a3123a0f8ca0a846706c610bc13780be885f119c1d183e3282a0f54217829f10161ed41f1941507aa12e40c789bd142a291c04f819906a240ea217c3a307aa06440058013031e01f41a8842e85bf0d3c16f44678ef60f5423391d726660f4c0ff491d867e254a48cc6e10dde099a486c193031e0e74114801c90ef05143bd8876920f1d4406393d683b30e640c8801f052e0f0c71a88bb271e07622f7c191031e17ba47dc33912ad23be11886ef0451238604f80a113ed236e3e0898291b312dc11248c18d4611da442c27307b1107e0a2841e8ecf04843b34883901a2882426c7bb137920162cb8a028e8b09cc43847218f9e1eec572469d813e0532271c84d0f962b7a20fc77d07a6475a1f1c7cb12f907fe3da8988817f00740c881931b7202fc14482650d7a20120e0c3d90f9a392a06ac59b082d02fe05f888512060a2c49640bf922229a414689f0803b02fc1e28943017e070400e80bf0782004c1e281330786006406a83c70bce17c43a28957032223dc06381ff04ea25220ffd07f21260c0c83841c18786253205fc1c1017e1df40ff82038f7e1ea456c41ff817e07043bd877d03fb2bac3d98ad2838307fc0e080bf0efa002c00c888302f602dc0fe866704060f8c3d4893887c71df41f187a9148d0f8e0c783e3013e13a420f8e4887c71df43d489bc84071dec4c141ff817e1dec0ff41c1817e0dac1f48345017e17c43be85e70e8a07043bd820315d61cc452841c18322063c79d8eed03823c52101c0bf0efa064400580130f52285403e8939050a0fda0ecc191031e07647968ed3038e3bc20ecc191031e07642718ee083ff1df450887a9142902fe00581930026065400c81ff073a20641c0802300aa199c93680be83ff07fc0c98013032a0f8c10141ff9292230434e839b072e26bc0ff42038702050c4d7805483ff177c2f8818f0e42236410188db03fe1d9481d48db8cce063c3b28f2a8407063c10182010eca43a246cc8d90406080487b48d9a07a07fc82848d58322063c81f8fbf038a40e2460c193032a23041c0469d8d3a23da462d0e3039a4412217c42f20020714887469d8046475c34e828512911a762f685df0016004c462869d1b521bac253807f11a706440c792b89197002c009807c918b06440c790f3222a0f8c0e191369183002c0098019028602dc02a48bb832606541cc8e351c0e0e0243bc3c5073a475a053c3990016064c0c78019053a029c71a487390e621dc57548b1936e26c43d589bc911f29bc53487ab14e9221614482951415220e005801d02f60452440c0c901d921fe0a5887982be05f243bc7b915bd21ce3d787c515c921363e2897c9057002c00c94151c8a02ea412c9930146267a25cc00b003202dc3ef84b8884f0a64213481982861dec1d491d6901716dca2748058f6a28523fbc3c319e90d9e33d87f7244e15542b091fd06ce19923fbc36306de47f42ac86648fbb188492f47d38e761cb2302c2690c0a098a3cec0b914111e4e12c90168ee709a47c5810c8173003c00280b88ed3048419a8733076e20aa3b3c52f259d0c9e19386ec894316a420d84a08e3f1c7c40641bb83ee06ea3b0c6f50f450b4e169834c8ebb1a8c93c475b8e761cd42b747518b4e3b123a7c09f1e8a231a26bc52d096e17149a484d68e9b16dc7a6472d8b761e7a38fd1b324f91c262db858d0f461bd491344c99c0a49f2112c5810206132210ac215044a0e02383c03512551bd631a91fd0cb61732373c06724691b2632d86370add1ab62da93708d37169c6aa85c48cf31d246408742809707940ef804b21dd197632e808f08e500360068d988cdf00346f24659801a3a620dac00d036919460068eaa8c67003465042a9801a0aa2086c00d021918ae0068f3c8c53003472e4625801a3a72310c00d1a051816006893e8c070034a0d4601801a2caa2ffc00d118917ee00694628bef0034a2d45f5801a51622f9c00d281917ae00692a48bcb003493d45dd801a1e4a2e6c00d24d515be00685f28043003401041dd800207742b78ed683bb00040ee81d11d9d15be0ee81c71ded07f600081fd1da6394c1018f3083b300040ec81cd1d9d138e0ec81c11e0d107e1648e4283fb00040fe841f1dc907f60ff81fd1ccd124e000837d06d608a424985ca883f080472444018382075c70943f780023bc476981c51c2d0fd625e853d09d90fce3bd82eb849a0e02031c00d079207bc15891bd15a205241bd82eb0042) (ReplayFast.packedGroup 6 0xadc115893f007e0082301c3b5035a09ec120460187de0fc442f45ff88da059c40d881f111a20043f2847b01d610d424d45fb86720cd45f145f78b1a17dc8fe878d06c60e8c30a874b221917de246840e8beb1a441ff45f383d609d466b45f184ea07ac46188651055002e1e3839d0b2e002a27cc4fd09f243422f7c0430f0d17b60f7826c8bcf434486b84f921a5002e00587208bcb002c3b045df80161f3a2eec00b0fb106ee00581ba8b9b002c3ee456f80161b22271c00b0eb5107e00586f4882f002c38440638016018a0c4c00b0311101e005885c87e7002c33741b5801606d216fc00b0ca10aa600588cc853f002c82a427d801618ca113c00b05510436005810c8407002c31041ff8016180a0fec00b0c01077600585fe83b3002c2fd4195801617da0c9c00b0be9064600585f2831f002c2f240d98016177205fc00b0b9902ee005856e8043002c01040a7a5121e4200ec0470dbd0066122818480271ac424b400b817607f40c98013261e00640fe801d073238d43338023032a076406c8691032617b42f385df001617c405392ab02ea1fdc42740a783ba063c0c881d703fa006400e81fb073238d43338023032a076406c80a702ea02fa0ecc1fd02f607620ebc4070396075c83b41d9803207f400e83991c6a199c011819503ba0764053841704f609f449641dd803207f400e85e70bbe06440c781ff03aa07740bd80a70c9d077600c81fd003a0e6471a8667004606540ee41ff803207f40c888cb07ee0f7416f41fd91b625720eec20303f902fe05f891f11fe033448441938032064c0c7931d0039070e7f881c3225e071481541c383be071c7fe418387461c9205bc385030501f60528ec91441006603e801903fd01f605b807d0536257200cc0b700fa064c0c886bd07a209b400980190fea035a03ec1910016004c0c7807d03860f9c1f281dd032901f605d83f30bce177c005801300f902de2f385df0016004c05b822700fb01f432785ee844f02dc0e1c0bb0385036606c87068387138c53487bd14dd02de05d88db016e0a744ae40b78bda179c2ef81910be2240c14f83e707be0f9405b814302ea475c42780bf1cee23540e18e7c81b3089c57587b715bd02de05d829f07ca107c49983df120617b42f3800b003202dc06c88b10d8a23ec8eb893914222bac56f809f0d4e39aa113c7c3044d23ee05d85df0bda002c00c80b71206179c2f88145109e24e448842278f5a2b9206cc00b053e0f941ef83e70322004c0c780d923ae077603e822681b30a7c00c80bb07ce107c49985ed0bce064400980d90d9a1bc40ee88fb1e0e08fc7454939883e1ea44c4493394721ea451f441f853e0f9448185ed0bce177c00585f10032252c0ca841f016e213c49c8997126524e614f83e5032a159493b85f10bbe17b42f3841f109e002c00c894b016e0f9c481826f0322063c49c89c1018e39d473881c31cf524e635181eb1272263c23b89a49273027c499c0bf1c79244651c8a11136e278404f80c71c79240e05d893312061f0448849039212240c0f580bb126609bc1ef83e50f5224e40ca841f0aca23fc91386a308ee247a4a6c39f1901252e0a1839b032923ee47d8f5303863c3a47bc4bd0a7a148a05dc0bb11ed25261e7842e8f3f504ca21879e8cb3067432c4947856e51024a1c61907c1111e22382f4811f023c2439268927f0a648e9493d8752394249bc009000a04e2498c17102fd24ae316860d266921de20f8876842b000410a4767876e1d9a268c10309a1249e0a28faa84b310e412c467d84ee19f2356c53d0d5919761cc91ba80bf0f0402f43f58b120fd21bec36f06f91226244865c8b970dac2e549238d0a339a48ec45126cd24360008ece91f7000477448e18002383a46ac0011ce5234e0008ed282ab0e440aa48cd8ef632d2130c3c904c117460a18eb486a70d4c2e848bb828e349a447c3a51ae521de0a291c880eb0e1403a487382863782426c001259920ae1c98b4481e3028c0784819800232da312c3a719290df61be8624837716ec93381bb0eb51f662dd875b0f451f3e2dd8761873a0f1c390c76124ed1a7e1d491cf0d3202d46be9251169512e60f78ca888cf09d44834195832606543be83c7070110be3bd8cee884f0f441c04417947228cc3d58a3e87e721cc44742df917600720c1c3b119f20cda0acc3a7084d02fe05f80cb0192271205fca23018e273a05dc0bf0ef602ec1d3815923ae048c1f988ba82b3056405d83a7017e063c0c1887707ba0f7c3ec890d006a026416f897d0f6e0a0c48389e685bf0f0c51f87b71465060e0ac80bb074e02fc0c9818f082e1a3c11891090971056605d83a7083e02fc0ac83c70309056605d83a7083e02fc16f40bb817e002c00c8183016e056440c842f0176107c0c240bb801600640c180b7103210bc05d8159017e391420bc417006910be1ef801c8307119c0c180bf0d3e10bc383469f8e421a7c41588cd079e2064426869f079e206439087f50f9e26c2466c69f08ce060c05f88cd085f10bc72248cd8bda179c36380c1082d20ae05f846724311c8605f84670e42061a412c27501963932390c0bf08ce299434f81830752091472284168d3f02fc0c28467817e21dc48683df05bf20640bf41838ef617b42ef82df03060e741ef91d70aba50fc377869e885f0ea40c344178e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225443088170b661fac4f1432591ae199c19287790b5e1d841bbc733077e23fa192c3eb07de26fc5738585282a077623c8f67142d07264c581c911ae199c4a08779027e16bc3db41c988ea0fac1f883ef0eb607244dc8aed13c604fc05087790b661f3a0e4c7ab022e26fa099c0550f2e0364940817902f604cc42e87bd13c623f41db8a528267036423a875b02662b844978117136504ce06c84750eb6202c099893513c623f41dd8a3a82670fac1f781331322072448041338266243c1db88fa8267045c4d389091331045e1f583ef039101564b381790b6a12a408b897f00aa04cc290811f07b6162c1f583ed0ef6235c44384851eb215c2099c6f5097a23344b7405582f2015428a874d128a23e43ec898a80ab1bd4099808500a904ce37a81790b6a12a42c5897f028e004491993650c7649dc291811f09d61dec8f088d680ab1fc437a92230952045c4bf805508de121424388d711ee49e41e385dd206a23341f581dd0db204cc1f386552036448c0e7916283bb0fac80e909d1132418a099c3eb0db21b6c8a090892006412c30480e11e22249202ac6f5244605e42da84a90b1625fc0ee811f00d61474099874d078213ac3bd88d70ae212441bb805507ce0c920eec7f10dea488c2da84a90b16045c291863b05ea48cc481890511ee1cd40ee88cd28d623145404905873a1a0405f49038dea25fc2c5817b07d6235c24a8ebd03f623dc2da877d24f215c436380410bb21b643268f628fe31bd4254858b12fe123c241848d255a1fc428a863b05ea240a1edc7bd07b5240e46b85b511ee1df493c85711ed6010436c8e611d1238a444cc0e111f11fc624688d70952240a275c3ed07de0f6c3d589e9127613ac55843db87da0fbc49a8aad09d6278a08bc5b50b1612a40bd86f5022e12f448d8899244601c43f8874d0a4601ac1ed923326ca2414241840d08ba15c40008c64920b0fac8c49183230e1e6448247f1897a246c44c83eb0c760bd49198011000a1fc47b084ef1eba13b408a85710e3a1bdc23780ba8fe312f448d848f0906123420587f125de242c2b88781053d242e0208e871f0e038436c892e91330fac48d8899255a2474030936b2312461c93b92410f32460c482c6d515cd226671390191c4a46aa08bc5b50b1605ec0bc86f5120a246c44c842d1216045a44cc6f50b6a05ec2c589111236488c0bc874d00be242c44c491187d60464488891292370fac1f68f751ee646ac8bf411787d6148c290863b244648cc0088005022e244c488832312b1244e75290b91d4646aa488c94112de040c4aa4905895205e437a83eb07da24148bf92230a2e145489090d90e9a4624181889906520f9c32a913f23061b744bf489994aa292c4878899139124160bc848d120a242e4a288f912d224261db88ca920b235c254890312b21cfc47b49038e9a23de4bf898b0f56261244cc3bf1195217604088990f7a24d23adc75b1372161454d450387e20fb442e41658a060592040c8f7010212a44b348f78f9625fa46ac5b511ed231629c896e8a0747d4281489d90362352040c6f508ea12bc46280808fdf104c1fa4081810216dca27889d128a25a43f7894e91ff232c4d348fb92421fbc48540818f6a23ec0bb808091f723ec49d45af8b6616ba46ac8d5128923f64f188cb155923ee4f48ab10762232a46dc63b05e923160bb88c491ab020c4b448cd8a72258a465c0c910c902064df80811275231647c8081128122761d783b1138d208e06588448fef214444f46f98b1e050c2da88d12212183c33d84e300b21ae40ca81930df212242398d1b01a9006e23c801b09a51fbe06688648e1f0f4420b46f58dea12ac38787ef1046129454b808102ee26ca387c6f5095612943f783d50e1e246c3fb893b113a1f1449a489d87d616343128177120a23f405286710b0a11f444a88171c811c3e37a889d0fde02042528966844b1c3c112489d82ee2502431c5870b022af242ec6011156140a417c58707d60fc438584d28fdf257c0bc86f58dea25122d7c5af13a11d8609f87b68e6705e40bd89908deb0504399882f10c6226425286f501b2296c52f85b10d8a032450e886507a20d7420b87ef0752267237ac4a50e6620bc43188990282217453b8aa10ec20d7446b86670f6e1bd244cc91301b224ea431c73307da0fbc43184a5113a231448d89210b621b1448583d1289a105c35183a9074e126447e89051b2a2262462c0c9018e2a24512808107a2269c458c3a9082d22761d8886512d102061f583ef1bd61614040486587da0fbc2d8922b02cd218e1d8885d905e0fb41f78761156224ec064922b1ac9213e76f8e45075205f2417c7d911f1208e255892e8fef244c3dc892e8fdf0fac1f883ef0b0a1f7605087ce8fb31f642d981a3103e1f944b483ed07de126a3ecc0c912d11f3e417847a8f6f0fc41f78585014241ba275c0c909d51d862d885b315611d6e2c3858313411d2e9f088628e67261425587bd12fd1c861f883ed0e13048428188af10460cda383c733076e04843f746f582f626fa2bfc70b0afe134a364c3cd082d1b162d880cd07da0fbc24d889d104649f2337c3972539194632880cb018e3332328cd5b019232b2327c1571a56046a121c2430f9a090c3df87b31b850bfe17f88c48c670b0490d42f185e21c6c73c46218f7e2d7215bc1ef06ca) (ReplayFast.packedGroup 6 0x1a1c29f81b5287e1c140c985550f6607045609277154a1a8c38441c18e5e1ecc099801b0af60fac1f883ed07de134c44f88510382292493b8a410d46126223cc7b70266006c397857b07d60fbc3d987c915ce18043e188b31de61554333927708f21a8c44588510de91f0e2ec87b70bae04cc1ce81b50e5e1f2455d8193038229123dbc72f0f7e1f2457047a18e662ab2300c1330e5e2a5c3df8ae1073a165c34991fc8a7f1a1c77941338e5e14fc30087b314ee297c2d18133244e1e842dd872b14c615fe299802e8267180439781330f6629dc52f87bf14e2006c35c86b50afe164c0c785ab0996201433389f3156a296a2bfc72f0c021a8c52f857f0ed31cbc2d1801b0af613aa300c7cd0e5d16ae2c9818f0f1914fe39787cd0e5e1ecc53b83d307a2272c50e86c514bd00be00d872f0af60fc41f6802f075910b6907842d00ce174a0e4c72f0b420fc41f681c8894749f406684a283831cbc00d81510206204445181c0897f164c3c8878d06ca1a4c34082030b9a12fc113452389860ad2283c2ab066a0682280c6b506cd01566a584bd0b7e174c29f85228037015400d8978894748a425144558b7a07640b941c982420cdc8fa85068037250422a801b11f214044a28175039114064b785750b4a1de40af81410c0222720e4c7bb12bd006e4c5801b039211542d585008e97138c2ee872d07a218dc36345ab893a166c2ef8055003115fe29b8a608a0314dc55e4455803607243d9845489cb14cc5644455930a262c299845512e5135629b896e839315fc2bc88f9028207244b4449d8a6614dc55b44759dbe06120e0c3eb07e215d426a401b8036045e3d9872e803716ac24e80550e66006c56a8ac315b601542cd85df14ce045c3e58ace822f01542cd85df14ce16ec1d483eb07e239147468761289e140450388d125022ae451783870e0a293413984d30672229c43781c081031a8c275401b8e9616ac39987cd0f92006c04085bb08aa045c570944f155a24d423a8a3a88ab16542ef8761026502062ca8aed14ee2b9c88488d102ea3b7c226866713d22a8450b81410b4e24ec2bb83eb07e20fbc051808120de139422a8f5e80371f243e685ab0e660fac1f883ef0ed22bb453b8ac115ce442446885751dbe199c382801b15411da63e6874b0e6616ec3b48abd14e215d493b86a30e122ab23b4c74b0b761f342d583eb07e2166c46885df048a1c140998a611396513c2ba84d3143a227c8d9927d14bd1d8688488d10cf6063c3adc6b90fa514fe294853f20691d2e24e873315962b242d583a9093a09144ec8aa7125205040e48577152239143e48ac68e671efc397c05512f11c262d184ea8deb2aa41f683ef0933168c24c45af898a04a408392848b5701544d685ab0f9a26722d5c055135a269c2d1849d13560fac1f883ed07de16bc4df85bb24ee16ac1e386a30f461efc3e4873b0e6a26e44d98195073a11143c789a90e0a134c3fb84988b5f01543d989ac8b5701544d685730af217944dc40818aee0fac1f7808101a9140602a8501157215f454945018aea15dc54641338f9a04ca24ec94100aa25e424e857712ce15e44c2805512f213843e4897e893b01544bc85a107e20fb41f7849d0e560eb44558501130a1ddc42f81410aff25143e3817512bd1406280898b00aa25e41f683f1093a1cac1d688af10b222ac45083eb048a442446889450e0a1bdc269896f117225543e4876912fe256439e81948a0301544bc83ed07e2127439583ad115616841f787790f76217c4af814102ea251224ec49d130a01544bc85010a2b1ecc4c5450180aa25e42d083f107da09144a28501079a1c244ac450180aa25e43d086a312d213ae1f683ef0072126224ec05512f21eb43e1898b12fe44cc359894508f7253c362896888eb0eec0658864888b164c2f243db8b7e002a1bbc7c915cd04ce3e48a6a822f278c0ba8a70810302640d5847a80ab02044af811702f6262c0bc894501b2261402a813312e50c9614b840282671ddc0a0874d0e561bd41f883ed0b5a258c4a085870c0222ac29a8500822f02044af8475022e04cc4b387a90f62261476f897e826704fc2c28325026604fc2c2817906ed0c9637a83250a6a258a1bbc05501021bd452b8a630a6a0c963bc83f107da0fbc2d5872f115904ce3bc805513b204cc494405591f20c944b380550a7a25bc08b80550a560ddc2be849d114a05ec1ed882f08890f6e1ed89b8893b045c1f583ef112211ec050847582f625021bbc57d022e015429583eb07e20fbc46b802b0cce1c1400d432580aa14f4192811706ee2aec23a8abd01b21ec4560447580aa14f419283770f7a2aea1bbc0550a7a0c9408b8edf02f205ec4ea89a90282218c0e48aa4864b045c02a852b0dea0fb41f7837708ea20bc44f88a50f522144444898b064a49e440586a3129e25a4065849c88eb0ddc2228985114a222408b80550a561bd476f832587d60fb44b1832512fd11162c0811700aa14ac1f583f109a61c14015898486ef0ddc4a043db87d60fc42bf437782f6045a192c643088907261f883ed07de232c06485b106ba1d2a099c5b30b0a072202ac055022f02044af405582f623e4099805502f2045a0e4c3eb07e20fbc09f87dc822f072423a83250eb60ddc4df811715d90dde23a875b07d60fc41f7877906ee04fc050847b1116)) (q (ReplayFast.packedGroup 6 0x2c141e1855902860e743bd82fd28ae1c9448286fb014e3b6412f825d01ca4e04196834c88bf166c1e1943f1166183c1f3819b02f600d42be920b100e117c06485e8833717340cd818888bf0f0c2cd839d287e22cc0a1877b08be0e0497b8d968bd31f246f3457d8f92334a16dc2db006915a62be855901b62c1446e803302f612e42cd88b30fbe00d440385690542422c3e493908afb00cc0bd84b085b71f243d98df68427166c0a1839d0ef650fc468860f0d06084c3c580a705b61c922acc17500650bf665c8c4c8067180439084a90c021c840198c0f160a12e4a0a84ab185a2f045c78deb102620040788c1e806712e43008721282a2c142ac817705fa00cc14487b51a4900ce01987b51bbe37a466a85e91a490bf658284b90c021c84a0a880b05fa05dc46e80db07521b242ac91090afa1c241a586ef210d15f658284b90c021c84a0a880b05fa05dc884866711a21c6c6168bc118862ea45eb80a30afa03b22acc4b90c021c841d49415160a367c67d80a31b4e05dc65f8559019216c415993d90756105c6db47218e42313a0d0c33f0ff60684407835914511c863e58c0e8e130cfc5f446f5819216c404186a51aa5088611080d481f303e413146018c023132362cf8f1ad51a362d1846d104519e6050866599d637aa300c7cd181d17a60518f2e8bab473c0ac83a70d1a24fc01f812727710cf641b8385075e07ac19e87da8b3f02bc010457f8d2a1a0c05d4559851e0a1467d42fd85fa15622b4c5691ace0a346744569850609d4691455999d209fc67d44d5819213522a7c38d02a5145605c92a689d7169c2754503a4ae206a275c5a3199113960dc8494897312e462844d58fda475444042b381920aca269c7fd0ffe45f440783550dd912e63e0827c894702140ed43b38efe494a16bc3d10efa07bc6be80b5074a050c16b82310bb628c402181a685af050c1d280b51afa0e0416b823080670ecc1d88cd48037006c019449d80361f8224cc01b0ba911ee00d87d484fb09f45828c0f08f6127424c817b101605e45c78c53175230e4041881b101e1fac5a980990bea2f0224ec47b181e09f45828c2d094605ec5c783951016314c0bc8ba9077e1272251cc2d181e09f45828c4f0cda05ec5c780a10b0630e423f8f9b112911ee607827d093212a45828bd702f62e3c616847b072a0eec24ecd07187112663de8c4e88f705e45d4447981920c9a216c29d1fcd101613a81eb1055049e1e781450d220e7c0f782991672049c51885cb016607f4568877287e346bc3f542b3a7ae068a076c0c701da1ff43ff91b3111a153c7624107853212e207ec29903de0e941e78145167228c47d381fd04d21dcc0838ad1056615a407e43ef816a3ce21f6c0991a710fae13f83af03d62cec40443778b4630e21b3c4050a8639fa1aeca310cf10bf61448a2c84fb31343df8c5083bb1bbc88441c983fe0ada0e0c59b089905962d886a90a4d04e62d2813388da49f406686b127f503e607c80690271045e0f783d10d7a0a6435991df00f61bfc31e81ff127d020631d842c805f16ec25e85930ef61e348fe871706c60da42ee9467244d006e39787b301021a8c0178133003615ec0b281171dbe2a840ee943f0b2612643848ab082cb1cbc3e48081038204cc1e3816522661cac0e4827d0bba2a9c2d0836684fb1ad455441c9805e04cc2df844503920204351876883931354397416582ca04cc1e3872f0f920204351802f0382006c2bd89dd0d721ad41d685dd13a21274384416582660f1c39787c901021a8c0e081650bba1ad435f8aa908f228d20b2c72f0b4e1f2404086a3005e04cc00d857b02ca2b1c35c86b5075a2a9c24e84ea82cb1cbc2d387c901021a8c299872103921cac3aa8165149e292c35e847914350596040802f02660f1c3d185551166159439785330b4e0e743bd81c1003615ec09f81650a06047c13e80a7044e11ea13ec08106ea0bf20b2c02f026650fc397853301020e743bd81c107da0d7413e80a70df6059408f82fd865a097423d41658e5e169c1f883ed02c909f632d80bb0ade18b47bc41c98e5e169c1b34081838204cc397808104fa045c1e382fd0bf217742e6872b0f92277456381c9149d09f6099827d0bf2020401792770aaa50fc333844d0e56167c0e083c70bba3b7c1b3872f003628045488ab5154d0d9e2bf872e83bb006c397857b07d60fbc333868f03b909f628a872e810300bc099872f0102045c93b85f90aaa16ec910943f04fa199c34087c90e5e006c54b8aa9156a283208bc11706ee1cba040c5e10bd200bc0998edf032a0d9c779943f0e0a15642c9866503e6020424cc72f0f6614dc56040818e5e1ecc00d872f0af60fac1f88aa11582285c2699409144100be39787bf093204cc3db802f0d6a49dc2dd872f09ca020223cc72f0b460fb41f784a2805f07040998499078e177439787a10b46006c2bd813f07e20fbc23c84eb0b8a1a8c45e85f910c21cac3bb802f1591126639787330f662bb223cc72f038204cc1e385dd0f7e13920e0c1330e5e175c2ec87bf038226141d6c39d0369070639784d508f20704040c72f0f42168c00d857b07e20fb43d987bf15da02044f186c50b8a28ec45e86b3289e22a439585bb075a2b22040c72f0f7e1ecc57685a3003615ec04080c0838311e42ec85d70266006c397857b073a) (ReplayFast.packedGroup 6 0x5fc2ce81730a320bba0adc15b0ba24bf42858468920b0e6406e877d078e0fa4135834d03e63c32481c7bf0f66317a480c3c70bb923fe8ec863525b923f635188fb85fa169c26588cb0d2a1d4440f87e527fe23e63d98c4091ef1efc61948dd87820eca466c7c70c42132a465cc330f5230d2462c7b30ed922ce3df8bdc915f00bc14e88ad8b8212c2135c0dd0c4609aa455d1fd0f1e164ca2b48a98a0e311a453c7c90f7e316a0e4c1b1039201241c0405d83660172411c29703de0e6441148a5804620c4352c6671c01072615c81b30391181e3528bd2812f0c3404b42ef8efa0bba1fcc4bd07f108f6303823c90f716ec43d4569a6ee4d2c9ac412996524914a30407f84f615a2030cef91e2101763a08328807704a40bf4037897a00dc02e807e806f00ec01b84ee80bb01740309402914704c4450c2c102fe167c0ab812b128d227e0b986bb24c1208e1ff882304550bfe17f90ef2222071c8a447f1818e1fc2092c89f018e049244fccd1019632c244ec2f71f9e09647e64017802e002464c8454913312b434886f30d9a17640f9822f045602cc0d34849909208ba44ac77f063a172a444c29703de0e64a0383fe90df15542b08494900f0b040bf480582d605fa3f8c0c91ab9051e0a3923a8fb709ec48347c78af215dc6194773883a132c34ac0c701962e92310c5a70ab61d42309cfb11f85132e5ef87ad17b9122613d92b8848708bc309822883c70ecc18e41258192357a04bceef017500be2e08489012e2dd494081250d1e3a3401787c70f9a2c445a68b570a0e2d0a092c7cd0c41025e04b87df0ce9025e24480970f9a19d434784cd09963a5c45c91090e2615cc12181e30f6631f46da8daf0a6e168c2e288bd117e203c44681248ceb1f341a5c7bf182900e601c93fe8487140427180bb0d721cb204bc4890d2a12242e082430b76513c3e687730fe20d2c04b80cb0fb619d43518e6e8fb70e3c1c68c7a8ceb168c3df8da3064e31ea04bc5c1012e06121a5c7bf1b59025e1d281430b82090c2dd877d01820d2c25e8595105217442b8815d0fb6025a1a5c5c104864a041a585fb09121f34391870b0cea201c256837f100a118c89d905b01ce40523f8c7bf1a8d1dce3df8d748e97168c2b646959d1a4f02244c4890f9a1f245ad461f88da033430f448989121f7c315c7cd113112262e084890f9a222c44c85930c4a0612244c5c10f9a12240c38899111636740a18245221218ac3e4886e89131f3444588990b82061c3b983a7250216ec3be8143048a166c88487f10ae21a543a584e308e61224294800f243a0572437c86f1982225444448998f921efc6df48958b4e156a445c7b30f923702444cd450ea23302437c5371b6121664378859197921be06480cb194521962dd944e90c70e7c8e0462b8b761a0c34a862b09c6499a3e3c4cd0a021d6c0c947a5826204ac0ec4409833e192c204451f8e3a1f1a1f9c4bd0a3e01ac96d435785ca2d2a0a7c59707e504962bd813f0b461bb4050846d029e0d5c09287a490c3089c0dd485d8e7e0ca242cc0c71a7d20be286822c8ee70e9c2ab84c30f221dcc8fe482b83de2522411c03f255507660ec80ad004101360268b02884f1df40f78426900f17ec1a5916e8c8b191457e48058b761df489980c10a1617422edc7350efa176c15d8eef09c51fde117822d008617aa2edc5d70bb6176415d928a8fb70f4c2dd816b01261f6c02a847310f650cc77747f18d064c0c49e47ed84fe0a545ed47db8cc233122fdc7db0bf5025e2e98097226517ee2fd8bf28fc3188c91347db8bf61f6a3eec131025600823edc33f17c11c2e6d98d750e1635c23ecc3d30cfe1a2c2ee47d58576178c27347cf874a050c1c08eef03de1b323e1c557276d1a1629b8b0289cb0ac4196431d8d2e1a1405d41d98f8600820b6d40509c904a608380da812f0e940a18129025a05b40b581d9063a17ac05480968f8f102c78847c38bd646c23dbd223206a477a3d0c017098a4fa23c5c0070236035234fc1070d3d167e054859e8ee71a54392476d8a6e312a3b4c537186d1cce0f7829904511cbe3e48b188e4307fc2fe47098f7e1f245bb457d8f7e1f2466d45598f661efc5bd42fd8f661efc66f42db85b60ba437d84b900660e7414e83c507d2133434787df00961fd489980c10c6a08cc35a85110ba6080c30b8ec085d31f2462742db8b82012c0bf40eda7b2151c076404b809612e416d80330b3611341748b0480af015c1d981fd04c90ba61428bc0809712e401982db0b36113476f817b05d2156409d8c4d287e0e7404d829b0cf61a1c02585e90df5012e1a688b90a820bf4803804b0dd645222acc55900660ba404c817b160a31345d4890717ad0ba625c82db0066166ca1f867b0d0e23442268edf02f60e7458280d505d215f414d809b05ce0d342f486fb1b0234846ee8199014640e22f4c2030d6515f625c80d500660b6c468859b287e05ec2ac857d100e17a237dc7b318a518060088005023517a658288dd01b6422c375876d211915f601984b905b6166c377943e8ad31d440638d6885b712e4019859b287e05ec16d845f9b8a035216dc45f006605ec16d8b0488bf00cc2b4815702f6156425c859b160a22cca1f860f09621a0422f803105ce15f438882270b9a0d322bec4b90b3600cc459803105ce12c4403943f0c1e))) (q (q (ReplayFast.packedGroup 6 0x22e0458a0880ab04bc39f80548257008c352837a81d7033404bc7bf16dd00f601780ad007a115c00685c1012e03ac2ac84bd0efa16ec93b817f0ba234e2075c02f015a00f422b800d0ab20a741cc8fe725020d3204bc00d005e02b40ea803d08ae025c2ac85bd24ee1f64204808e812f00bc056800d007a115c2ac812b058e00bc056829d07320f141f480170b7a00f40ba8145097a1df493b87d901d6025c3f9412b801a00bc05685c1007a115c2ac829d0fb204ac25641d5801a00bc01e80ad08ae0754940855883ab00bc056829d036f0e64636403d801a00f40b5c7b31619049e48a919a807b02b401785bb24ee023c34583c70f464a0414e83991fce1df400685c10d0a049c1a6819f045a05ac0bf83ef0ba200f428582fe82d700bc056829d0b7649dc047868b07323f9c940834d033e08b4093800d0d0a0f1c3d185c102ea05ac2a285130ba60b1c92e416b85fe2814325808482631efc58f412996d62d4458b85071691049e2dd92810f3d04963ef88ac80771ecc01d40ad8b8202b43ef84b0815b0034384407f8fbe0f7c884821304410196108819f256900ee3e48b78801b00bc2e0800d00ca049403f803b0d2217f42fa80ad07860a5c0f78399028a049c0698381056e31b2092c02f001a019443281290b820492094c02f001a0194432865d0b7a05d409488230d1e240a094c3c30902227c0fd412582fe0704481407f8cba0f0c14b8399090207ec31c9261112a3a4c0f7802d02fe09841698d7c80cb019445640718ef644242cd807080df1ecc16c400d801a01bc03f408f8d6a240203fc12500fe00343ef802f0b82021406d81450b7a05d44028129114e1a442e581310dca0c2ca1c9461288a023c9948a4300f208f424387f30a8a36ec8034131805e003403f8125010a036c2e085bd02ea0e6440281290fbe229c34886f3206a518431a813102d6100c940889882d718d41cc8c6d11fe067c39a86b5017504c695c827b116501be253806e824b003409287df094e229a096c591081613ba092c02f001a01fc0928691025617040bf86910b960e646548d7d07de0dd41b783e91a2e189c1f0834d0de6175c94087ce82570e642de83c5058205cc00b8c6d025a07640598d60824b170425940978b22120c243822d0dbe463c279407f805e00343ef829d114d01be00680658fbe229a006c8af005e01bca1c85c1001a05fc032840301b622b40e082fd119a14ac7cf830880cb1704006817f115e2294017806f28720e6417288ad03820bf4032845108ca2ff4379868b066604941e083e9012e01fc2924125869a34640ea4065805e01bca1c800d0b8205fc45788ad03820bf409280db05ca22941cc816b07820fa40db841d0dd6192c2278461012e149409888a302561fdc03241b785fa2ca40de83130a4a14ac46641258f6604920b5c1c1069a233429588c511f23e7c41480c9083a1bac3c38216811f14aca0188c480cb057407285951189003645788a5005e01bca1c83990b7a0f140ba83e9115a06dc0b582e500ca100ca1e9353058e4aac04786eb0616192c32484611a0a148426185cb0019023e047884d0de50b962e084ac80cb0e641e283e918da005c16392ab00ca1bcc3c392ae80cb1a2ca02809711de0dd42f58065065906de456802f078a16f40b9812d058206dc1cc88af18da0fa4452806f2872170425682e50613132c47c827b0196424483f86b1035a3012172c77b099a376c74b871305aa192400640978e721d0404b42d98f923172135c2c7255507c63e48cdc80e3029c2bf406f805e01bc06d82c700e203ac06e839902ea4aac0f884030dc208bc95781f3034e175c36641f18b8200bc1cc806f01b601c4163817525560f1440280eb01ba0fa464c80c30d4631b447f86e1045e4abc2f582e500ce133429284df0a5623dc47c85a3007106762d193fe81d705d41e285bd028a0e6494087a30e6a1cec4828c6d03fe1ad4957819f120101c6037802f01b60f142de8145058e32641cc829d01ba09ac94087a303e6196c77785db02ea4aac11882d90f1e229a037c8af005e0e640378a190c5a01c420192810d9a07cc424407180de18b450c88af114a1a8c017839900e200f436681f3045608bc419815b005e0f142e080eb02fd056e2e583991aae0fa201ec399078e3f9c35a85dd047a1834304834d1b0e055c01e4071914a2412037c8af005e0e642e0807125020f0440380dd07d201bc042891d0dc2118c2e585690a4a1d0418687ce80ff4d6441488c5119901be038928101ba00bc2e08399115e201c0e083c107d20b0425686e10b9601fc45088a3084201bc31c83090f9d01fe2e5822f06ea1f3c31c877280e322bc45286a3005e241403888ff00fe021448e815b1f5e1b84231822d275e14920adc02f02ea03ae0e088fa80ff170403f817f0b8222bc017839900fe358c1a68071114a504c1e280eb109a023a075c02f078a16f40b9812d002e1704457839900fe358c1a68071114a504c2e58d570bd60674047c7b309122f7a03fc071005e22bc452890502ea070447e4071805e22bc452890528261a8c1cc85c10efa16ec1e38fe70f461ae435a85dd069a1cd40ff8e97033e355c11684ad011e0dd40f8809908124be417986150a3205d42e8815b0a1601c417f85c311c61da403f80c901d61ff48d9885118f24ffc69b45198b76) (ReplayFast.packedGroup 6 0x188c363863900bd141e37f8426822f045c21342f1856204441788d3885f7234438c910902860e5c64084030cbe014437185cc856f133422685010326155435c927683ab1df435e8fe71db22cfc96041c9873e07bc287892680c71dec8de80630aba3df2054c0a907661a2c0ff81fd1f6d058e0a3811a81530a640f783cb074a050c49f822b0b9602a40e4838104c6034c15b401f8366007a049c5a10b4637a200bc0930ad2005c43280970127058c04988a70a0e0bec12282fb0f9a0752283c09302c616f400688a702ea01bc2228519101e22fc3e48c3d1726311c2d1853705a5024e00b88650126141c3e68c168a0f024c3dd801710ca085a049c00d002e21940b181750a0e024c3d98c4117922e5c2d18a21101e22fc3b682d28a0f219448140938ef616f40a28593012650fc33d87a082c7058c00b85070a7f1ecc5d8450790ca0aa63e48bac82c7005c2e081630b760f4428386b70f460aa445345198f92144a283c01710ca058e03785c1030a1ecc586800d1792028c2d385770b82240c0bf91090cce058c3b685070b89058e48191090cf623443078017073a026c14d83c30b4e22e4388840903fa09941338375069a030c14293d702c5144e5e28a211725141e45f888d09df11fc62044d7850a0c82154c6bf0d820aa40bf41f18f6607c2244c7b30f9a3402232c7b30ba106763f2819c875b1ecc698419d819206720b1c29b07860eb420486bb0e820cb4133811f02c5102645c83ad03660d32028c59b221201440a542fb8f9a222a0dfc7b3193504c60f7873306f6090c0008056802f005c09881398f922f6a098c1bf026204e42ef859b0b7611141e387a30e764a0400b82b5179a2f545c08507179506fe00b88b28263005c094c7b317bd005e09c80170a9615cc2a385770af2170c3cb85bb24ee177c24486a302ea331c2648dd8812f1ecc61a4017827200342e185bb078e1e8c93b873b0d46005c04b81290bbe11142cd81310bbe166c5c48825185104c69408cf718ce343c3e4850708ca344a094c12904ea07ac0988477104a06fc0ba87bf198d06fe3df8c8482631efc6ec41298f7e345204bc5bb078e1e8c39d927725022d3c3e487bf16ce2da435a82b5088a0aa45a38b650a0e2c5200bc1390b86003404b81310bbe166c05e8017025206fc172c7c9172508de3e48c8a837f0be44128c3c8253177c2cd85bb088a49dc35183c70f461cec94082b502522e2c5c68537042504a65108825101a21445fc8c370a0e0bea00bc5bb24ee0f1c3d19281001a155c2dd8445001a11442ef859b0aba0e74351873b078e170435a808f056a14fc00b81290811005e3be817f037e005c9e283811af2174c2899043206e0dfc11b904c826304e42e18097001a137c13a83e303d616ec93b86a3250204c417281750a320ed434687bf199d0b9626b83b50d1a1efc646413184ea07ac41282e50cee30fa094c5a30073032c01c40978b7649dc35183c70f461cec940800d012e177c222859b026204a439782f9161104a62dd84450d0a177c2cd82b50252168c2e288bf101e28845784131a50200345928b2d161e1f242838b31056a2c8a04bc5db012e13bc09881750bd62ad433b8b0a8bd71efc58d45db8f7e2cca2e1c7b30b8630d22e8c7c91a5d170e3d981390b8605ac1f185d123e1084e2d182128ba3170c4128c408b8700345e4459d8f92320a2b4c7c91861155e3e48bc482cb059462042fd85fa092a274ca21014a3d12162c3930cee1ddc51080a5101a204c274885b10720b1229dc7bf0f9234b2293c7bf175d14663df8cba8a171efc61f44ef8b4e149a26fc7bf178d135e3df8c7485831efc64d4133827e2054a294095977a04cc5cc405b877a1de402d4093873a1dec2de83c5028a12f445c859323fa1e442b8867b08e6024c04a82c1278d132e0af817e8987166c2ef44898af615cc26f85df190d119615a8cf088a314dc5df444f81463182225cbe724fa2e72210c66d0ce22f1a204c0a1014631a21f0cc4117be49f45d843018a7614dc60e42fd86020d8217dcbe70e962be2178c3a305e1075e2d082fc815b075c17d403d807a02b213ec78304f90f7e1e0866e87af172449843338c6a0f5a18cc62b24dd0c4e18c8d7a85b7003416d430988964ab217fc2971a210bf62ba84d685cb0e443a74063873e018a169c57b0b890aa61d482a8856b14041d1814b0326155c3c78687032a138c15a414b8746064c3c841398f9a2f3c3e6814b06962e8460482d3182e04e460542d39742496446891090c1e0b4c60982d982ca302a169c5bb0a02138c30f8c0a847b0ebc5cb8c350e8a2f22110c2731789085e3d98c1682971f340a542138b8a200c0ec4211976628845c041fb848a061a0ecc0a304ea4b5a0d4c3a30e321e3a0a5c34b0352052c6058bcf1812057c12291f3001a2bf42f98bb883532e1460581a9179d07565c287c9250244cc0608c1317e61cec39a86b5032a16ac606850717c60e8c0c9878e8353003457e8825177105660ee8186803300640c340ad815a35141468ce0815b0a0c13a8cfe807f0ce45e6403d852a29f41448cec805f06a4021803f01a90036017803d052e0e640f7800d015a21940ac840318fe15620acc03d015a219401785c1005a0a5c1cc83c307d207bc00681d5103205642ac41d5805e00f414b8399078631aa0e4c1ef0391)) (q (ReplayFast.packedGroup 6 0x35ac40f87e5057e30ea0a8cb07011a2fac5ec8bab018e05042c18777053a0e64216832f187611b42d8927d1036207c40e84c911ca217c3f287e30d46126ca1c85f9189a1cac27b870d0f121dd4333941881732f6416c80a700b60a741cc8c2f0382113422b868f172213342b98c450e0a05441e283e9160e0cbc04680a117d604642a7838d0206204442582cf032e515c116827b01724c3c9268fd3038a42ca0a8cbab053a05445f582b7080631640b28bfe82a3115c62281c117220544121880c80b71084617805b1786315c583870d12da23a444888c31875016e05382d900b60a6c617839d058205d4583862b017a0af45e18d3304a90b065d5805b05b2029c1ce809b057a0d345e18c2f160e028c16c805b014e0b0462c8285056630ea02dc42117862f640f5805b17562c1c13a82d9071630bc0cc80a502ea2e4202dcbd9178630bc02d8c5708422f0c386896d11d220e42028b0680b70b6461780a700b610820b2c7310d1230ea02dcbd9077605041c5816517fe0cd40c682ab189a17f462c87310b66016c478881b10aa1e6c0d1823f060917f65ec83bb09862c1c61d8d07172105961c581eb02ca31641388199014a2e448848667160e1b1410340a5814a4ba4510442197d6023458342d98842304405382d9030910866088fa3182230bc583808d17d60e145ec83af067e09fc1ec8869101e0bac5c88867236610845d582451a85108660883af1aca30ea16cc7f51a85090e8d9927d187505960da8b9118761c7c51040a7814e1082076c2030f4d029e12180ed05b2029c0bd816518622e4c5ed80d918ba161446b866702f22eb45848d6b0142206c44686e285f335ac2fa416581b20be416c80a701b205e40b243ab831a2c12053c02b11ae183c1ce858d0ef60f0c14b81ef0cba04ac21780a702f205ec16a86050a2a0d4e124888885b30b645e28c3111ae199c58480a302f62e4c28985850ded0b6606c82d905f31ec461a42d981b205e416c8bc917322bd437a8bbc85b303640bc82d901b205ec3d88b97161a31042c28f2482cb059416cc7b1176105963d8816517bd03b612182d901da304c17c8bc5186216341a98bdb04e60ebc1d58b9300fa21c4333833f23fa0e8c5f643ab86a62f6c5e28c3107524424364866718020ce42de8869106e439c0518b0886a72f141c38c310e1e51341d183a9187a1afc3608bed1726144c78b858510262244584828908fe068433385ab188d0be635380ed86a61f2c6048bcf177209dc17c8671170a0ea42fe8245082e2e841d58afd014603b22fecc09179e0be45c281eb182e05dc5d0887515f90d4e3e58c09177219c457e80a306a62e142c285fd14410d4e3e58afd18120ea40bb870f1742305c37a8c0a823f047c43691cb0ba50a56145829515e90b66121868d05b2304c5ed8c3106a6304c1a18bdb04f20ebc5c9838907b221a44078deb16110d4e3668b09074e16342db819111a2091460091fd0c1e2eb434180c7067209fc6188c3d24fa187c40f91b309c621044338c4f06a605a216cc2d90f963022346c2430d1a1aa237bc81311221b8e23f8c3c8d9b1ed462e46c7819230f2354c3a70e1e1a9e62e86a58f6a304a346c243074e1c3c16c8c090f7230d2337cdef0975189637386488c0f18943038bde8cdb3a6c17b87928cb72e14606810317c5192631b922304cd0b6616c85ea8c730d04394462d97f20ce460546258d521a9c620403f807e2f3a2f5c7cb0f62305a16cc2d90485151e2a38bcf0fda2bda2a3c28105062bf216cc58d0c4a0e9c38785470f960b622a3c7cb179d0b6616c8ba08487090c210c035160d090e2f484210a8e17a412184210f7a2f14584817b0a26204c44885ea8c5718ac05180a116fd18ae57880a515e9090e21082430a8d17d60bc8ba28a8f1ef4618424382f617d42a385f5161210845c98add101a46cc12187a918b9090e0af82428c2b067c1a6454782f22eb2121c2430a8e2f6a2fac7bd0841176e0bc8bb089a705e4579424382f6197414b812b03de0f0c1cc877d24f21d3421386bf0d824b0437f80bb048602e428a8a088843108462f8c5b18662c2c0bc8baf0dea30fa210cc5b18662c2c0bd8b950b0a134c5e38421051a514c1c884e9101a0d6c0bc91b30bb62eba269cc33161605ec5ca83c70bea2f74269860982f22eba269c0c7050602842698c6e8beb0e6458592790d461d343be8c330cba0a5c0f7817902564b0461f8baf0bea300a2f4c5e90f821ef460945fd9026224423f8c0a8beb11b463c85b101924fea2f5c8c3187917a662d87cb182903b606380ec8bb7359461f4547a4fa30f217dc2fb182e31743e28c5e85f70bec3d587b918290bee60987af18b506d688486871d1a166c28083a902861df41e682f10a8e06d20fcd13303f21d22178c501029606a62eb85da80ff0bc417d807f0061065639b8203032a06a22edc6b90b99174641e92c48b8746d42dec387075e221218dc5c1003107e606086b50fea44cc1e981450efa1bdc37f84cd070207e46bc831a8ad30e6421642df85be05720dac5cd0d7222ec0da819507664e4c3c581f88aaf06641388dfa879709c498c42c1873a513c2aa8546837f06fc3d682c081530a641e583a5028a07bc054403d807a2cd22a3c5010bd21a1c8fe4537a4423b6207cc3d301f2174a048c09103f20c6e18d85d28a33) (q (ReplayFast.packedGroup 6 0x2e40bd809501d205e45cc40e9812a0f5407880e911ae199c1ea81eb116e0e44274827509a503c608088b702a60e440f5827509d219dc30440e982f22e6a04ac15f0b6602542d9814b01e2235c33380e9042220348d9827281d30efc2d9862b01d103c62d9815f012a0efc2d980f1029704040a581538f522f720a5cec51036203c41b8a21080a2e52080c7a9161503c6315877b11ae199c074821117022bdc4098391049a0a1441c84e9064207a41ef8bca81d307ac07880c704ea3b1440d881f106e20044208209262e03a2078c1eb15e20e440ad4095812a2eca05cc0b901e205ec0ff81530c560f1c0a581010fd6203440991b3107209cc93e823d177909ce5e98bcd18f22bda11ed27d080a2c020a5cb7f17022bc40a58b94817302e4078415397922f7c5868b9718be0e4433b815281e30f540bc817b116e2e645cd8af303fe0e4413a81eb175e19dc27440b9878205ec31580f103fe02e408087eb102620e411e8bc917be1014586423d82f618ac3f5880d23664a0425c85ad047a2ecc93e8bbc847b1df40bd862b0fd6205c475881310720e541e0867712da1c1411e840305620d14365826f00820bb211ec17b0c561fac40691b3047a09ca080cbc70202220a0ffc0d911ae2f245ef8b0d172e199c1c8815383d609d427440f182f618ac1e083d507060e741cb81ff0b0a054c4068817236623ac08080f1250209f42d6823d176609cc4b6423d9d8a08f457a42738e1a2f2a11ec14102be0eec0f582c5089504065858c5f17ba2f1c13a80c7020107fe3158b7f17022bc45c18b9503d609d438685830ff107664ed927c82b709c427440f182822f245ef8bf103d60eec16240b996fe2e045cb8b8b03d649e413888c08027016c0538013017203c44058c17282a1ea460a41558b1213c2078c80b282a02da05cc05b014e004ca0a80b918661f0460440b980b6029c00980b9282a30540788ba118162bf45e780cb02ee2e14050827b07e103c6a0a8c1504862bf45e780c7077605040af9415182a160c3bb85b71816036c23685b11aca132430f881b103e1a8c407885f0fca489c56e84b509360d8c1b78b85083212ac603841b0bfe00cc04c87d30e6a3bac47781ff0b9e010c923822f0a424a3c378889c8173016c05380130f6a5054078941502aa03c43e083b11616317c06385b7068602e413f881f2366210443383d906aa180c1238c030d4600520aac7c116162ebc13f8177172a19e461f40f18f822f72052c6a3099101f610188268027016c053801300fa02945dc8afd050a029457e8bb902aa2e145108813100203c42558c0682ab02945dc8afd0146202c60b817717420acc60540c598be2e5c6208a2127d6230a052c0a5101602de3da87c118bd0296405815b0f6a16344058b0d01460a24052828910160e1c0bb8bb107620d0c1ec886723663bf462040a5972e28844098839070e0d0c438835b018a0294333819903b101f64058c350f6a302201fc6250849004e02d80a70026302401f87b51869004e01f8013179e1ed45ef4013807e004c60b8afd177217cc6054013807e004c15b87af161a17c4620401380260b3c009862b007e07ac1398155016e00fc2c687b5172e08f403e833f0cce07668ff8bf082ab09cc0f583af16162bc4586858d0b0a01f443887790cce05548fe83a315f1004e0bb803f00262f245cc8af51ad6207c3f282bf1779004e01f81eb04e6004c0ec8bb119ae2e920ecc0a304e607ac05b91090cce439c41a91b31ad60f8205bcc5f19ae30fa009c273007e2c345798013160100fe01f8c0917a21f046048bbb15fe30cc2c68501016e05f4060887718521a8c1d180cb07d60cfc5f240b7986609140da830517462fdc02582c12366219c19c85bc807f00fc05b87c1179d02de01f80b717722bf42f88c0a829717c45c540b78f8200fe01f8bb9179e2bf405b8b851442204c40081d9181502de57e82750146305412283051742012c1dd80c70b5a4f6201fc0b717ba2ecc57b858d0a020e1c2a880a3007e08445c088130b0a22440be80c110ee2f4c35c83a308fe2f2c33385ab03422f5201fcaf7048a06d41828b9b179a012c1d883372366219c01f8808816f02dc06086a30d721ad40bb814b059f18ac57a8bbd16fe09fc332414b859e052c5858b95187e28848d681d8829716340a542cf84e60ebc16c82cf03b2032c2e887fc859f2e2c1678be685b32bc457c82cf867e21c205bc2cf178e2e6457a827f02fa06d41828bb7009602dc3b38bb511722efa167c17d04e60ebc16784ab05b200cc1828b0b187e028c0638668860b1d8437c42d98582207c8d988010fca219c2de82d9036a2c2c0ec8c3e85b316b4316905908da033476e42cf84e60e1c1d78baf15e606d488480a3173e199c19c887d21cd0b0619b8ce515f606d458542b78f5e2f22121c7a9182d056e3da8bc8817349f461f405b814e0b6402d80b902a2315c0ad87f52619059656e80a11026224423f866707fe208c3ce415b814e0b6402d80b9185e2c1c046829d025607bc1e18bab022e31641df85b318763594064881f0fca4ffc351848100f60d4a08bc399022d05460f783c3053a0e64226868f099a15740ad84ba81730b646178bd90172315c0a88b0702ea2e4456e80a104f6204c40092d71875054661780b918ae2f6416c80a700b62eac583815118b2) (ReplayFast.packedGroup 6 0x177c0f842ed819a031c5b742d98ca203345b6428b8af215d46f1413182622f2a09cc0190fa104c600c813917361efc3d98bdd17be22e4095813117aa2f343b38bd683f30a2c5d94019803207e409c42bf9136231a0fcc2bf00322f2c0fc88b2857f006409442738bc60c1a0d6c7bf17dd00e638082ba8033006457c82bf00321f340d6827305b6168406086a317c62e0c2bd85330f7e2fbc1ed8be700722f9215fc01915f21f3400c8273176a2e0c4128be684e705d45f141ad803202463d98bf08077159c139401980760064048800d072e0afc0fc81ad059d09ce2c8836709e506b601d91330032024400680c10c6a0e5c15f8569068a1d2437e814502ea06f4288829d03f21a8c16d85a10b7e1df40d687c70a6623dc2e288bd117e2144407856d17162b7461f41ad85b616840068691035a16442b8846b05da1efc61f827305b10bb62958dbd03d906b62e08541197209ec8a59111229e1e140d68c0285b30b0444b83b88583032c24f40918582005c1cb83d3028a0304899863506ba198c048862306fe100a160c5bf00160b04167c7bf16150b060ba85bf00161efc16042c58f7e3472161c5190cc60f7a160cbc7172a209461f42b78a2630c200cc03b0f9a0adc2e0801906310afe1e98145018244cc311863503e60d7215bc1f906950ad613a81eb0b46032c96288451086152c44983b8807700ec052817505671ecc5cb40a58f9a085a01dc7cd11f200ec0b58903117201bc3d98825002e15ec09f85c1186a314c60b8c4b179211b4159829d0772150445e827b1e4e029201dc2b50ab20e8c722803a856b209448183a30fbe391423242b38a5a312a140c5a106ed09f67848a2084ef0ee444b84a084e715ec2ba8b9516aa31220f2c613039607948224261a85e4f7c379425d83a641da0e8c36526d9073e12e81cf03a2079c7fe41cfa25e073c815425da2e6404c0e9911a849b0114209424ba05246640e9912a82cb15742b28165167d04560028114848f08b4117861706de325a0fcc12b0746030409886b903f108f617380d4844b19249194221897a0bba108c5431e01082e3ab90f8837706ec25f86810d261c4411385cc841307dc8f1410189a21fa408041bb994e12fc2d587170d8217320a6c80f1da205342a6833c829f053c340869310c2138c3898522829f165c3ca8ca7029e1c6436081ba84071a043498202840b0e0412e832c83ff1a4c0a741959bfa01420b2c41f0f45058698a832c805f0ea42cd9427005d056e28291f51b91054e28086b3289e155405f414b8b8649f2098c75b056904ae28082f125961cf40ca4101871a21aa078c20528121342074c5250f8615bc8fe40c5896e14bc11240a78d2a2f4c0648b9a814b16a4a284095812a08846094095850209dc5dc407b8f2e17ac352405b8746105a009c0a700b6004c04a9415014a202c4658179014a05ec32e807b053a07bc1e19415018a2df45798baf174a16140b240c5a82a0e6414e817910160f0c0bd865d018a040407887a901421614a0a8399053a05e440583c302f6197406283bf0b6630fc06485ff0956309203dc29d025607bc1e183990262237428a807b04c21aec39040c583de2c346208c5f172e16c40648395064e341c35183b700f604c460240a5a82a029446580a507322f440bc8ba307760a740958aff018e1df43a6856924f21a8c614927d103e2104062817b17125054619881b101e1fac04c87e50d6a03a461689010d16185411640e9894212ac60c40c5a58207a413d8246814b0a740bc941502f602940a987a9018902960bc80a501d248342698b9b15ba02844098801174a09ec96b40e9a82a1822052c29d282a031407480a50296505414e80a5072a1ddc0a0815f07322b7440687e7236620f41f0827324fa339493c85690d6a031c1dd8bf909721a8c0b0890105fa1a2c30a8eda8297057c57b8b0d15f62c049c683bb24f21d342b4927d0d461cac197881f103a210442b81ad0e060d7c12540a5814a0e540af8add101a46cc1f0927925021a8c25c85ad19ca11e45e940a595ee2c340528b0081d32e045cb8b8b014b49e423685b10149031661f85b116162e545ee8ec5018e206c40f880f10821bb4175835517de100c3018c02812b004c02d80a7012a202c06288cb177602540bd8b8907222bfc04f813f101630d43bc829b07860e7446b802b02f2026c33386870cf62e8c1df8c290106206c410880f106e1fec0a68c2b11721c442048be503fa09940f4836105860832062c01300b6029c04a880b018a2f2407487a9178d03a60bd8b7f0b0a2bd44058bc90c56235c0bc866717322ef472b8082818b004c02d80a7012a05ec31580c501d2052c0bc81538f522eba0a5c09502f618ac0748101077e03c41c88d070f5230fa078c7a9172903a60bd88d702f2199c0748b7d0b0a2884409889108fe2e92074c3bf11ae199c0748585072228844068813236622440d180c301e2341c1ce809b11ae19ec33384ab123211f460d840907fa30da078c47f160103a60bd8af117160a1415940c58026016c053809502f618ac4058b0d172e0e443768813112203140bd880b172e161446b866709dd02e603c8c24812b02545dd8bd103d62bfc13a817b171202e461a80e910360be2074c391013e203c41b8b53041630cc33388d6817309d40f592790d4630a423b85f4812b))))) (q (q (q (ReplayFast.packedGroup 6 0x45c04d80fb02a6233c0ca8737062a0c5c130933d04921b4c0fb80bb09720af42e084df050a066495c90c721da190432584fb0a8606a207dc09b065e12e439585271b0606fa05cc0db0172075c9408153097204e429388b301f61664762881f1082206c41b80c7077609641cd82bd09be0e2c142819903d60bbc9ec84490482081c351809903a6199c93b815d0ac24f8c24a9079277e41f20ebc25903ae50e41cd82bd069a1ba47f341d78972075c29340b984b2036c2e082db001a0a742d08527014e22cc13d844901f61a446be83ef094e423c92881ed0a8602e43c290a481f703ec299862084b30c6c33a42518a6209da127c29923bd08f61c2883e84771a4c34084e28473031462342178af609f20ffc7c917d907c627a8cb90f662e5c46c8c4a83bb1efc5ca41d7831a06fa040c081226503be1e3839d089a1a3c2668555115603ba0eac6b70d7e17720d4ca050f0e45220d0c3750cdd066e3678546832b0a6c0ea41938b621322038c3a500e105c647b801282d30c0472f4165873a026a0acc36902c9054e2f081a88257051441540fb8f8e004a01cc0fb00710196000806481170dd404540578792015a08ec64f023104461c481a080e3050c038410185560cd40b440d58af615dc631407f85560cd40804063889e350464e405186ea48c2005c051057a002c03f8325011e0a64031867480ff0af4005805100fe1f442e083c305fe05fc43989031dea229a028c2bd001601440ca86b3289e15542af86bd02b2005c03f80d50cea149c0b892211c5a1a8408e862f2652144422c846109da04aa06ac2bd001601440ca944f0aaa1acc35e83d102b201fc1d188b902a647f43c8863d0cce1c140cd819301aa1f3408840d58aaa0e8c3c8829b0136099413382e703ea035c1eb855301a9064e00b8c2d178230e455a819283371af400b8ba317322e9c5d48ba50f9a2ad45d08b7d03ae0a6c07f826701aa092495b419580a2056400b807f057a002c481853f0f9a22e437d819b032a04420cdc6fb03ba14fa0cac29b0805064e0258b8e82b3014403f82bd001617047a889030a4e219433a817102b204aa0b8c29b05c504ae3df812b18a105660ac817f092234e20acc6bd10ca07c4359811d094e38b499440f983661392075c3bf076e3012028c8a701d601fc15e800b0b82014404782b102b10146075806f002e22e465c807f057a002c07c8051049e14da07cc0f90552169c2e288bf101e1f2415b415987860e8c0bf802d032903ae453807f0b8206140ac807f0b820f9c0bf82bd00160e8c9368681026222e403f82a900de053c0cd804b0f9203aa0acc5c100fe05fc0c28397057a002c1e183e9114e49b44688491047904e62d084ea8263175c2ec81fe82270a441438b2681fb0afc16940f98af615dc5c440bd9d3619b417b82590471024e2d2809280ff0af400580f90fea01fc45c890280ff0af400580f90fea1f3410b829b080601fc15e800b01f21fd495884f50e8e240c65c85c10a8202f48a8829b02b102f615e800b01f21fd4089807f09ea32e40b592b10e8e240c2e08541017a03f40ba82170512122205ec16b057a002c2e0818702a202f414290670c562eea089c2bd001603e43fa8f51120503e607c807f09ea0af4005808f072e01bc1e78145018244cc128811281f303e40ba808e81f34f0403f84f5057a002c1e78145072e03e40b8806f24ee44cc12f81138d820d7207cc397057a002c201807f09ea01bc3be85bf24ee44cc2e980f90d8238b449b89270a22069417992831172229a07cc375056203e203fc2bd0016044c3fa86fb00fe044c00b8edf057a002c3fa89028227044c00b82e88227229c03f83db00dd01fe15e800b0b8200cc00b807f030d02ae25e811280ff0f3c2d780b1021a02ac22a400b801604c400c813900fe064a0eec7b318961d9c60241938a7e01bc48188b90b823b7c0c9840303ba05fa0c9c4f519721684145855b09ea32e42a485770e0e2fda095cc490ece300a075cc010ece311a03fc5c102fe01fc45c8d390a4e02643df87db161501fe03f84f5197203ac09585270f7e2c2c62485750c4103ae27a8cb90b82150403f80db078e04dc85781930a4e03ac09081bf8f7e300a0c9c50111a244240c986b90dde08ea03fc5c102fe229c45c8271037e01fa138c2a909ea32e42e08541026e09c494681210c4215d45fd40a7814e4e3203fc34500fd0a2e19b875115f503ae06d9075018e03aa138c0db20ea1f2416c41f1868a0ac4771817e837f0f1c3be83970b2e0594a1f82c3040617e2088c7bf0f66305460b88b9025630343b38bf2811f1f343e48c1280170b6c047800b027204c400c84b91dbe30b45d48bc107c62c12047c2e9001707c409c8131001604c400c80171dbe1704138808f0ab2005c76f800d075a23e4412846707da06fa047c5bb24ee04440474271802e3b7c00682710ab2005c76f88c5058215e42ba828b1a3e0ad46fa42c18b4e3b148d988bd077223e2138c0171dbe00342dd92770d460b043df8b6f166609c424b42c18776169c76280c7103e46cc42087e5117a0bbc16284510582152c1dc42ef84ea4b12005c06f002e16ec005800d0776169c384853b28723b1406381eb04ea4c9a15ac3bd0d620ad20f8c139003207c400c80171dbe149a088c5910e3a102c902811102fd07c62be80170b2e) (ReplayFast.packedGroup 6 0x492123c013024a097c123826589523532123c0130fbe091c12e928117ea0ce412f88c9170e0e241ec886904c22d8c0a6c0130fbe3424407814d0ff62fb445c8dca84c30954092425f8f6a309c092880b0f96308a12ec7b5184d09667ff84fd1fb9040e09481510206056a12ac4a9002509468848ef32706061a123c27f1e3909062098f97082108f61e8941c82d704cc3d487b1023f08dc07ec1270137026c00940c3822e05ac06580fc80eb030c08f807481230a3c048403b81fe00ea08bc0c70192045a103c673040d053609f8385013e053211bc035161108ce14c9212843f48c491942178f7a317a104c2630412099a109c0a50c51083648688d303962382102c7a9026505861e48160815302a40c341f18ef607c20d4c77b0351011602287ee83532c240d487c50f722dea022c3f5008a3b9a101c6d90daa40ca0d4cb5d0f562d7a0b8cb090f961ec45af415d8352057413c817083ff1f2c3de8c1483f72eb43e58ba083ef07dc7e89085038a41f20fbc1f71f92071c7e341f783be09720f9d10d05f507c63be82fa83db13e48b540ed879a03b20f4c3631e09078e2db836f03de07cc3f0910c83bb12f4262811a83af2d8c6a6827f1b35074e207882e839b059414d81c9806a04820e0c08d024106fe45c8bec836b316c5848c3d18022eb45c9850318f106b625280128093087c0d68005009106b610f8787020a38a470881cd1c2906ae396842481f30f243a080f88017002c64841a980163eca0cec00b175506560058bc282e3002c59e416b801632aa0b2c00b17b105760058b5882b7002c6224153801630420a8c00b17d504ee00589748273002c626413580162ffa099c00b18b104a60058b90824f002c62b412580163082090c00b160d045e0058d588203002c61d40fd8016332a07dc00b1ad903be1c8869c817f0c64a2682fa81731cec7a040a58efe1e0405d40138016004a051c3d1221902861b19350812f025c093891522ee1d7c8d340978e0a1d4c48a919d0ed645e2049c48f275902460058cfd050a2d62047c0c902010236005808c806b002c01a406f818e056a031c00b006a2d6202bc1ef073e072432c8228809702d434f869907fd00be1d2859f23a5003658f800d195d00b63f88062803f0a545848289178900661e8877d0e7e081443d4017878e005c360801e802f07bc14b839907fe0dec0f1400d8196031c667400b80160064047400b801600b43e68019002e00bc006800b196500be0af87d10033002c00681ff00160064016c00d0121006600680170032002c0178e8d0986442402581390cce06d40168b9d1dbe054c5f283b7024215dc299869a805f00340d6402d801a2be200cd385002f00343fa8018801b005c006806e802f005c00680a4802f028405f8151001a02e400680bf02d63b7c04b80a3071603bc884866711a2183c00b804b02ea0af40508151005e15dc04985c1005a0e7414d81650ef60d3402b81e904aa066414285531cca04ec10681350dd620ec86392b911264bb49ba85c481df003405f8edf012e15dc0b58017012602840a882b305d6203c45f85c50cd632e42c9943f0cce2ad447c40d598ca13f47ed90cb03a64312061c3310479028600680a50142003409440b98f662f22050c0bf001a028422b81c1099a0b6c38281f08143003406180b90142005c0ba80970a7e15dc1f1866b0c41028600680c301720acc1c6809705d602843d988130aae2f22062d2c927c60572061cedf017f003448140b9801a05aa04dc4e11dbe061a031c2ed168100c60f58132801b003401885c1063207ec3e88031806216fc0ba800d00c60f6c222801705ca32e4140809b017203f416d8bc081731f2411c409b81362c12018c063001a049400682a900624e1c05c8063001a1f24600818d017e324c11b85df287231e42cb86a3103e06742ce40bf8986012a018c031270a003403182bd078e0e742e084b111a24424307928102b21df40dd868104061c942e682b9040a0c3c95d845e806300341549281270e02e4031800d0f9200c40258c9280631f241e38159073a00343be853301861a8c93b85f90aaa1cf4a1f80bf0cbe4b041508030818730f4061854b03262f6a061c62117b502e600687c91611026e3e480c516e1018e453800d80c61fd412c8175057a026c76f800d018602e2006c5bf088a3b7c1ce80c1226618d43fa8175001a0a742b484cd0d1e08cc123826b0ba5030e2df85e50ae6111400b82811972171445f880f01862e2c5bf8b8904262e02061c0fd05d62eea05cc0630136096476f85bf088a05d405c82db1606031457840b98b7e111457a80170d0a0a0457f821715e1026e04d82590ad20af41a6825900c6026c2b482db059e0304351913302ea0c5c2e980c303ba142c1c6857b0b420c9c1288171094e1efc612409b80c61fd4459825900c605d40ee84df059e2094285406384b2026c76f819500c6005c5d44063832a0af412c809b017203bc07d8edf0b42018c8848667174a2e6408b8ba280c73b7c5be806301aa16842a7880f117e14cc1694195857a096404d80b901de03ec76f85a7270a4424261804b0cce06340a9cbb717ee2fe408bc5330aee028c0d5847e81df003407740fb8172096404d8edf15f62bcc00b83aa8173026c2e081b502fd026e167938504b20af40a1839b01721acc35e88650536)) (q (ReplayFast.packedGroup 6 0x29c20e40c98166004c16b817d0b9e0a5c0f7839904560ffc32e944d0d82329c40583d1091e0d34042819f0bba02f205bc19b05b102ce0998013016602643e58c16813302645e48c410266004c05b8bb1161a0344059c4a918b9026609985db019a0a5c069839903de08ac0cb83ff013204cc586817b172e004c3ef8c5f072a31042d880c90fd62034408865d2366212c197816706b203ac19280b305962fc2066c0dd016e2ec400981330952033206ecc41016e2ec42d88bdf0266004c13780e51619033606e8c5d17be3104066815f0c0e2c3406d82832121034e009869118ba310405b8bb10026034c5e487df042d039625281cc81a72c34068c13302f62e5c1c880c9013e0a341f88f2f1102317c1ad87ff11e6235a05bc179026502ce00987df18be0c943868bf08153401c159913e81230adc154900281172e1404f8afc80c7015c2564035833200d202bc4a70025011605b8242803f09fc00f8afd051a2ee2017c02f008a015c4058013051e0a145dc85d5048500be0488045004e0a3c0548062804f009c0d681c10116057404881ef04de048c0c2818702de034c1d280b3001202bc414802f0452047410a8d7d0faa12c437091de816702440c383a5011605740c280d101a605bc0f7826f004202cc0ab850f028d02ce0488187012f35f4009408b82ba02440f7826f0382048c0c28187079e039c1d28a0904d2158c2df83810022001404582bb04561b848ee4057851e0a4c6094045851e09ec5e740278026009c0ae8185030e099425940278b9e12a40f8865504fa03ec2c5808504de011401380b3016a121c24881a102fa07bc0a285b90256249c07385710e461304086402781f609f40f7826f111e05f410f80e5004e0b8a022c34f095207c432a80fb04fa07bc2c5825f010a09bc02285b9043e039c06880d3012e015c07281b905c5025e1e78145239e02cc2478487021a0b4c2b88ad10982079a022c4a90caa0d3c04b80fb053a426c46d813d010a0114072413d816a05f2073c3cf1b4205ca072c0e5027a074c073420b851e0a145dc40e781ca04f480c82b12041039607280e70415039615a82a901c9082e80b82c52045039e0738125056e41720e9c0e7059e417a09ed06501ce409a072d01b01ce4182022c02705c612a41378831092608b40e9861127ce1b8437588e70cfe001c002824908e603942e484db008a04f4019923504660a6c1058fc509f63f32119c73306c608ca171c26f01f612bc246822c804f09bc9e892470372009c25493b504f90a76147829d01920a4c660429d852636aa14dc28f10b1082e15b8295213d04f6773813d02a9079e147870a83570a4c13d828519d903ee1478293050a33fa01ac0fb21de00d47f481e7052a0adc09281ab21e1079e07d90ef0416079c87880fb21de004c3b190f7094e4e2a0f3c0fb0c82363a0d5c1ab21d900d604281ad0026048401a8084837b16d43f94035894e00d207dc0fb05c643e207dc29d0536118c7f480fb21e2079c87492b9037a4bb42e7808d28690b8e07d875521e10a762e7812085372ff407d92b901f643c45fe8fe9057e488c87640fb81f610a47f440fb8b9e03ec8768461056643ac45a85cf05ca43dc07d90ed08c20acc8758013091612342e7870d0f1a049a0d5d2f321d503ee2e781c908a618c418586e521ea41e448b922321f206ac86f82670f3208fc07d41ed8bce07b48b384ff22e107b627d81ec818f004c0638121053a0a6c1378edf02f22bdc5858af315ea2c043d484970eba2c32063c0130952031a0e6c0790891031e00984a7039a0b8c0ba819d018e0b9414e819503320e6c15e80130b32031414d808500f2036c7e342e385c60b9414e819903290b8e17182e5053a04a41c781cd032a027c1e58ec716a50b960e0815085c7004c76f812685bf0e7c5a542db874e15fc5a542d984fa2c22169d16f22ca0aa48b44125887e0492167c44102490b1621e812480f301e4092407780ee0492161c53902490b0629a8124857f10ec09242b78872049215ac43702490ace21a8124856310cc09242a98862049214ac44302490a26323812484ef190c092414d8a7a05320d4c77d0351074e9d681d283430d940d040b98b7602e20acc37102b1016e02d81c0843309dc3ca406584320192045c36d011504461448110822b004408a42918066036425c402d83c634d2006c02d0019085e3d88216830747f40c1878c851700cca1f84b884073ef411640e184060a2c3688d8920560384834428ba05a42a4070906a8407080c36a86d9215a03848364281894204920fcc09503f109fe00f8c1284fb0a3c149827b1a8902f6092864d084a02f213cc56b0ace4bf428b832c84ef16340e042718002491c28684830fe509ae20d8124842308440924265824205d40838090843f0f3c918821f007e0bd46f6424384863052081c1690a8a1c8c08c800b020642fa130c32b0459097e1a1833b17e505ae3fa816a84bb02f4092424787420b7a0a6c5b5097a221c1fc4125824a05320ebc83107ce23b470c80e11b2d049609281d7184a036461382610f62308a0ebc2610f7a308a0a6cc070f961f04611814d00261384612414d829a1f04612414d970e0974009825f024a0f543ef8247006609941d7826103ae2d8c684814d103621a4672880919860cfc1e9805b17d90996009825f04ca) (q (ReplayFast.packedGroup 6 0x10c046823100261a5c06b826d03120bea02ec00b01020d4400983a5020e02d405f809b04b601741e481f3001602d4083814303de0f241d283b3010218d4199831d0e862d2c25285ef0372173c042809f04b9017600581070b1e050c2da81dd28d21e9402e885d0d85026e0f7940723a50246252800a811b093c0fe868b127d02060bd800a80c702a40318091227901ce1e881d480c702a40488125200900d614a9144806309ac019400b83921b3c005819d023e026c01882048017072400580c302be004c23a81c8804b019c91b401b87a6016a005c00b1016057c0c288650069002e12a815f030a018c0408691003609bc265839b1fce35f41f786270de61a8c00581650b2a050c012846b00e50206065801b89964d8c00585950286006c090815f018e045c03180db2112120c039c2210069006e0af817f0036002c2ca83fb02be018c3488185016a21bc24a927708d61a8c0b280258326040200dc121022e03f4065819502ca048408085b102760eec0f583930eee023422481670102125c9ec815100e6009440d82af055a1abc355809d106e006c24e82070931032e090816504ea0652062c1ef0f6e098a061c205024d002e06580170d9e047c0e087830b76513c00987230016129c062812101b605a42a280c32149032e0c280c5813600c201dc03b005902a6054914281074bf49fc405980b2028c753400f849a13742eb8083001e48ca060c67d179d02e68658fe3038a433204fd37927f21e9a04ac095013e0ad415f9028813f409414a9192812b40ac8cc82b72329023e0459029203a0b14815408b8116461414a918a81170b3c092919881071764205847280bf0c8c28e805e810305040ec407f81162ee202ac125202100c60e4807f0eee048404181c102a20e3c0478055026a0aac0408175018e1fd409481650b0e0ed401881b70329023e0e08013010205d425381028103020403f408380fe005c040c7c102a501fe0938013010201fc0934081895200b203fc17903fd01265d081fb0026213c3e08bae802f004c00b84a90069005e01a8017005a012405980d900af1ef461f40498f6200b201dc6a324f2181a00bc03502f200b40bd803b0092005c5e380d900c1012601a8179007600b402480830b520184146817b01b249e45ca8baf0d46027c26a403b8f7a00b201ac1c90102049c0478165040a0b943be8057032a07ac01a81350102049c1c98777020204e400982bd05561c3419a9431033a05140ba85bf226603040948e2d25861ae409f807f0e9232240ad86fd108e16442b8803b0599023e01a8135020204e40b5819d038205440478120806b02040938057032a04040e480c7012a059409082050fea05fc1428034812b065409082750196025401ac40302a2065400985990736031401a40958242470c094408180263b7c0e440578026015c0938597089a072202bc139020216a400981c9018e081404a8165024209ec02b8081094e084202bc013024202540b2827b033a015c0e64095820e1fd40bf40838522018203ac20d08020fda030c7b1016501263d887bd01660364585402d8092304c11b8013187a020c2dc8061016600b41e987df221a489c458805b178a1cac3518b9317da2c2400f809f067e04446238075180206ec5ed80cb07d5020e61e804918262eb404187b50092304c11b8013016600b43ef8bc52502300419c814b17b60f4405c86b701461afc0a788b1047616ac5f688a91725020e5d68c3d0092313c03080b3005a020c6008767031a06fc6234083802608dc024802d0fbe2f142db8c13079a0054458805b0d462e4c5f684c7047206ec5ed40618d4a0126024823702f62e4c06e8bad187a2c2400b8083178a206c04f880f106e1fac3fd8c5b188e00ac46b871b0cce135c5f64049846e05e411b817b172602cc06c8c5b24f21a8c0098b0900c2313c00b8bc516a620344288c3d009212941404061846e025411b817b17261e5c06e8061161203245d680ff178a0394077406180c2311c069823702f62e4c2c08b0901ba2eb400b8bc528a6039640691b30092068a06ec179046d034e11b809581664a040bc8237161203640bd8b93002e034c5e24061846e16d4009858b0a7a473425e8ee7025a484406e80610166025493c874d12021c545848037044e195c0bc9469091e029c06d8d97065e075a06ec02d046e3b9c38d809480c3004c11b814d00c1034e04f81b4812b08dc773853d002647342da80950d5a0fcc919814d04e5025625e8013046e14f40968ee7029a4b0a011c09503f22f3a00bc013094a008c064817d24f21d3431a879725d6005a011c0c902fa49e43a6863507321e5c00981ad002e199c18e80230a0d03460f783c9237a058a064c0130fbe02f605980618f621ea462d4049975a1b1c584402d98b61f046094017802602cc016806102fa0e64413873d250216dc00a83cd0efa12a42e781e3002e123c02482971d4e021405e404987d2100c9608315010a012200bc3990166004c00b822f0462036c05383e71256365a030c8270e6e0f343ef85b70efa050c6be83a5016a12a42e781e3129a08c40a38d3d0086046c030848309b900b606480d102fa004c05a83a5016612a401640d1819202cc1e39279073203442b483e90caa173c68680a71b2d034605980c90b6e0f9c3cf8085002612a432a80db019b) (ReplayFast.packedGroup 6 0x319402393f927ba0a2c05c829504b2071c06a8ff2808f488c184818103b6123c2468483012e017404e932f03d20f9c0458b4b06ca111c2eb836b020215c420a827903b60d1c431839f03de2d2c163806d005f029c0fb400f8906000c00080d10c32011c0dc81a50096248c05d863b001e027408083f308b9003e00b86e7012e488c152808b079e123c69c817c80071234001809306120fec007922310a6025c8cb802f01a2011c0d286df12860cac02580a101fa034c2af86e727ba10740b9811f021d00be04991970906025c18483fb001e488c03a8181257208b40f28201015a00fc133809d0fe61054124806d005e048458440ada57206ac584845b1641024e91183090bae186417a92b9015a099c04b80b700da029a001d223061201d400185d9081618640c092b90c6e025c04980830d8608b406e801e80074d94002801126f20274911830900ea105401087f3020a465c00140e18c2215ba06fc10705f5036603682488173319405c84fd206244c40e2910a819f466c8178125231901568b690d50026488c88c805522f20b0c06740559e92020c9b5805522c5033e04e872b06064b6c1948bfa813709f4130820a804f026c13e802704160f24638811d036625c4046409b8086033c031404589c2011204bc0690025017e632805f052a02e204acfd71fb20ad47ea405f9fc23f7c1628fe2806f026c048808f011a040c01b806901b212f404b809d00be11bc2388485090e025408a84230102063c03b40ab854600f402140a5803e010a04ac09b02060234919863b01ce036413980c926ca027407690dd02e20384016405f8ae21dec0f8808104e60454919403781b21c5425e809b012e042c28f80ab013a024403480370caa02349118021011e15c43c080a503e201b414f842300be4874073408f811e02547c381251ec5025614a82cf1eb9023e7148e25058a3872010c46f08e202ec211802081170a9c2f682a481131ed40594041808200a4025809480ef004c03485e8809f005c2f44041801e0fec014804b011d00a6009801d80d21952007c00f01be488c0918041225e062c02781cb00ee070c0e791530a1a00744a18f2101a64304834842527ba1b9c9bc93f90c3a436c853811100520c0c0798089021901060918013001e03ec0208ed5247e00140458df08247488c00780df2316449409186310ca5048e30681c5220103ee7cc8f690c16101a06fc00f203a40ac305863101f6037c20940fb8c1638bc0208ed5247e001420a808b89060402007c08b203a38bc02081230052146c041863b27f2003c919800501f5020e02e84830105048e02590290c820104091805d2446049c04e82710385049e14593dd09fa3f92091c641248e488c0e1408b8246022a007c00f0fad048e14a86410096048c215824a82470a540258041013a09c40ef910681171904025808a822f0d44272834e806b00d408b41218246047c09041238246047c8a94123823e1b5c8d141218dba1b548ad411f8da21b6c36c9154823b488c0624035823a0adc01a411da00a0ad4804411b8ef6136c3c640ed8bc2175c6a580ed2439045e8a49007057e450a021c043228245240929008822344bc853823f2345043e3288b08821b11ec41681ae821301740a491d0820712f4081403b85820a248c8400b8076002a02cc0590015041e900800a82074df40054101837a002a07fc203001503f60aa800a81f7090400540f783c6002a07ac8b10015028e051800a81df1c3c00540eb8bee002a073c8d500150396405800a81bb1d3400540d987ea002a069cee7001500ae015800a81a33ef400540cb904e002a064c8d7001502d60c8800a815f036400540a9a4f2002a04ec5b50015026e29e800a812f1624005407d8b6e002a038c5b9001501b60bc800a80d312a4005405d8b16002a021c043227e0b3c8034043852a0b1480140398016004c36785e90f621a4c340807d01650026005839f043250541ab4007812e002c0218009000e02041d28177028642ac1a8806900ba4c842fd803880bb002c02e8043000e0e940f7814307920c7c0a3859f0136237c11e83a503de01741e481470086167c04d8299019101a6005805d0102010c1d2800703de050c03483c903660c7c0a3859f0136171c46f829924ce01c417d406980160174040817700860e9400381ef0286139c2f191a524724c14054405d801602040bb83a502860de43be8373260a0172021c007074a050c0d880970026041c05a80c8807300cc04e80af03d9002604b800b000e0024002806d00d218040ee853d0469002600580090b6a001c04083a502ee050c2cf80390136237c14c825324ce002c01c805d0faa0ae418981b311aa046c02182db05f5026e1d281ef0136043c08e405d83de10bc1c08001019500e60f7863d09ce0c7c000873303e100260038081074a050c0048011098a03dc08480f500ba00e2065c73305f5017600585b50c7a18fc294403983de139c1e483b301a2084c0f8868b0532172a003c013020e03240098007074a050c3be842705ae00e402e407380e60bea061c0250ae102d600580a3015f50cc21340a98452010c04d409d806604dc3a381ec8097173c0054007800e012c0094007800e025a046c46904b90176005858f028612140f040078016050c0f783c9074a0ecc040817706a201740038005015e)))) (q (q (ReplayFast.packedGroup 5 0x3fc002400b801a012c0008029011a120c247848d012e000c02e800b081a34e401a809b02da2c24116811280170a941538b55000d000e048801d001a012c000808d091a03242478091012e005c00583ff27a200b4001803507ce128c12b80a90179002e006804b0002024404b802d0016023424680c9091e003c13b809d012e023403c8293205a38a401a925b04e20f9415080f70461003e3de8b0a801b02440424009813600160898b0880070a4c1438af480030244014800f0012003400080a92446361442980c7005a1ec404c4001801200a4911800f1b0a003442980c700a60004001937926ca0044002806b003200b413b80210c2e01543b280ce8043088c02e8c9f0042125200cd365000a00449bc805d122e142406e91db0041003600483e70012003c6c28029001a001406c922300da0894066400d8012003c6c280290dbe00ac00c922307ba01b403480c501b6107400687bd021d00660078d850052000c91181a5286e175c0208425006e025c02580431bf21b6c9f240098096000c014800f001200649118d8510a6014c0238097054e025c3ef82fb00e602fc02c83d12502019400893648033488c6c28853246a4fe49bc8425009600142eb8047012e088c0d38ed901bd00260078d850052000c00c923527f24de4212804b000a175c02381a7034a025c01f8ed9043a086c00482fa803302740078001069e0d4400c8517025e04240be80b10fb90066007835105ba0b441a78d85000200a4001922300ba012c0478047012e017c1e480f90032236c319936100a1003e02580030052003c911805d010a06040ed8027012e0f9c03a8043005e0f0c062806d004a4bf406e808305ea019c06b81f52461020e911864904ce098c8ed837c804b488c2428487004a01040f281f70402038c57a402fa446021403680db005d01469118083010e4bf40b0832d00a20bd2043c20f004a0822041c09d00d6145c0618224804f000c014800f013a488c02e818103b6025c0f880470106009c0358517021215c4243834f06a204bc123817c8107025c0f8922300ba18ec46d92fd08de121405d861b01060c4439f830d06a24d841044083812e07c41a488f505aa0b841e8842726c20292013c05f0692027496d809700ba028c17d81710fbe04c40c183a301d20a9c013405f8792045a023c097054a02dc021400fa44648949fc93dd002e012c019805f18ca02e427e82c5052a407a001d2f30006003c0709365000a4de404e83092446011c068827100a61b7c4a180d2808f123c043809726ca01ac18492230302076c041932f07ce2d2c1cf81d10691003e001830924460174246800f0096) (ReplayFast.packedGroup 4 0xa8c8ac40098026000606e87350001001605980090f52001400580131dbe0cec601400b865e031c1e0840307d20e741a08bee800b1ea40048089000a3052004c0610059001e04b802d00c2005c0048097000e0ce43e58c00800f00242fd800700b60f4445c801b012e07ec6078c0d179e2fcc03786448013002400b83cd000e03d40be4009812e002400d804e8013051400b807d002a032c39e83cd0efa025c3b8876f000e02d407a803300120cfc009801f005a01fc5c2803901e20944606818f03761984151809109b219548a44009802e025c5f687cb17c5001e04b804e800b004c7a88638800717ac01640018122025c32a8097000209dc0164001801601e4000800d0096000c04b8005011a12342478009000e120c7158e29204e0404160803280170004006804b0006025c002808d091a123c004800709062c240d482771602002c00781011eee0adc7c3400f806609ac01d400b9c52408c08080308013023415380090069001e04680d116960e7c1d38119000e01e404a865b005a09dc0058727205d002e813808d01a23fbc16484cf0f8a35fa003c1191612013413b8095217a0adc85d40058096025c001800d000200a4046848d091e002c0688005054a0a9c16f8006800b002c006804b000200a4046848f091a025c00180350136)) (q (ReplayFast.packedGroup 3 0x60058013002e1ec400080b2800f002c43c81ff00261f7c1d487b10f96001c0598bb901de0302003c00b0012001c04087cb1815001e00387cb0f621ef463b8c8f010202bc64640098016015c43f80af001202ca008c00301d5003e04b807a8017025c0164003800601740ac800b091a120c08d400b810a004400a8ed50016003a00ac0970006023405583d1013d004604b8655006d003e04b803d0546018a004c7b10011002e07286548013025c61e4007812e322a001c09d002e000c038807d002601140be400380fa000a002c097000e001494087590ede00b400980910caa00242fd85e9029e041c3ef80230476) (q (ReplayFast.packedGroup 1 0x91400d80290012000c00a80050f96046432d8010801f00040074017800201da003c00700020122008c091250209dc014929e80131f7c0084007800e) (ReplayFast.packedGroup 0 0x9804b000e000400680170122002c00780b30fbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32465 : (runProg 6 (evenMask 217) (s32465,get4 s32465 0) p32465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32465 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3395,Z6818,(R u1 Z15 1)⟩,⟨Z1111,Z4347,Z1111,Z1111⟩,⟨Z1735,(R (R Z4998 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z5954,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3645,Z7096,(R (R Z190 u72 72) u84 84)⟩,⟨Z1210,Z4563,Z1210,Z1210⟩,⟨(R Z1950 u40 40),Z5160,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2768,Z6132,Z2768,Z2768⟩⟩,⟨⟨Z465,(R Z3983 u72 72),Z7526,Z465⟩,⟨Z1374,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1374,Z1374⟩,⟨Z2210,Z5463,Z2210,Z2210⟩,⟨(R u113 Z2939 113),Z6422,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4108 u12 12) u76 76),Z7735,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z5638,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6588,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z6849,(R u65 Z34 65)⟩,⟨Z1137,Z4388,Z1137,Z1137⟩,⟨Z1800,(R (R Z5016 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z5994,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z3708,Z7152,Z262⟩,⟨(R (R Z1250 u72 72) u84 84),Z4619,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2002 u40 40),Z5217,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2785,Z6200,Z2785,Z2785⟩⟩,⟨⟨Z531,(R (R Z4019 u72 72) u103 103),Z7590,Z531⟩,⟨Z1406,(R Z4799 u72 72),Z1406,Z1406⟩,⟨Z2237,Z5494,Z2237,Z2237⟩,⟨(R Z2994 u124 124),Z6458,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4155,Z7830,(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z5720,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3259 u128 128),Z6664,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z6960,(R u65 Z68 65)⟩,⟨Z1169,(R Z4439 u103 103),Z1169,Z1169⟩,⟨Z1834,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1834,Z1834⟩,⟨Z2628,Z6034,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u72 72),Z3761,Z7278,(R Z299 u72 72)⟩,⟨Z1310,Z4671,Z1310,Z1310⟩,⟨(R u109 Z2116 109),Z5264,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,Z6270,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4051 u12 12) u76 76),Z7646,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z4824 u72 72),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5536,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3045,Z6498,Z3045,Z3045⟩⟩,⟨⟨(R u20 Z990 20),Z4194,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1580 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z5749,Z2435,Z2435⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6724,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,Z6995,(R u65 Z118 65)⟩,⟨Z1193,Z4527,Z1193,Z1193⟩,⟨(R u104 Z1861 104),Z5058,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2719 113),Z6078,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3868,Z7490,Z354⟩,⟨Z1346,Z4715,Z1346,Z1346⟩,⟨Z2176,Z5420,Z2176,Z2176⟩,⟨(R u104 Z2869 104),Z6380,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4080 u12 12) u76 76),Z7683,(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),(R Z4859 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5566,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6544,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u20 Z1006 20),Z4246,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1643,(R (R Z4979 u12 12) u76 76),Z1643,Z1643⟩,⟨(R u113 Z2511 113),Z5810,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,Z6772,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z6823,(R u65 Z21 65)⟩,⟨Z1118,Z4352,Z1118,Z1118⟩,⟨Z1752,(R (R Z5003 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u113 Z2550 113),Z5964,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,Z7108,(R u1 Z195 1)⟩,⟨Z1215,(R Z4591 u103 103),Z1215,Z1215⟩,⟨Z1960,(R Z5167 u103 103),Z1960,Z1960⟩,⟨Z2772,Z6146,Z2772,Z2772⟩⟩,⟨⟨Z492,(R Z3994 u72 72),Z7552,Z492⟩,⟨Z1388,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1388,Z1388⟩,⟨Z2217,Z5469,Z2217,Z2217⟩,⟨(R u60 Z2949 60),Z6430,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4118 u12 12) u76 76),Z7752,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z5658,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,Z6632,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z6864,(R u1 Z38 1)⟩,⟨Z1142,Z4395,Z1142,Z1142⟩,⟨(R Z1814 u103 103),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6006,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3716,Z7159,Z281⟩,⟨Z1254,(R Z4635 u103 103),Z1254,Z1254⟩,⟨(R u104 Z2070 104),Z5229,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2797,Z6212,Z2797,Z2797⟩⟩,⟨⟨Z551,(R Z4027 u72 72),Z7612,Z551⟩,⟨Z1410,(R Z4803 u72 72),Z1410,Z1410⟩,⟨Z2241,Z5501,Z2241,Z2241⟩,⟨(R Z2998 u124 124),Z6468,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z934,Z4163,Z7844,Z934⟩,⟨(R u93 Z1536 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),(R Z5727 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6676,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z6971,Z88⟩,⟨Z1173,Z4467,Z1173,Z1173⟩,⟨Z1847,(R (R Z5040 u12 12) u76 76),Z1847,Z1847⟩,⟨Z2660,Z6048,Z2660,Z2660⟩⟩,⟨⟨Z309,Z3765,Z7309,Z309⟩,⟨Z1327,Z4687,Z1327,Z1327⟩,⟨Z2145,(R Z5286 u103 103),Z2145,Z2145⟩,⟨(R Z2837 u103 103),Z6282,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4062 u12 12) u76 76),Z7667,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z4830 u72 72) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2298 45),(R Z5543 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),Z6510,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u20 Z994 20),Z4207,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1590 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5768,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6735,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7022,(R u65 Z128 65)⟩,⟨Z1198,Z4538,Z1198,Z1198⟩,⟨Z1868,(R Z5094 u103 103),Z1868,Z1868⟩,⟨Z2736,Z6086,Z2736,Z2736⟩⟩,⟨⟨(R Z374 u16 16),Z3877,Z7501,(R Z374 u16 16)⟩,⟨Z1353,Z4720,Z1353,Z1353⟩,⟨Z2180,Z5425,Z2180,Z2180⟩,⟨(R u104 Z2876 104),Z6388,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z750,(R (R (R Z4091 u12 12) u76 76) u103 103),Z7702,Z750⟩,⟨(R u93 Z1487 93),(R Z4874 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5577,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3067 60),Z6552,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z1042,Z4251,Z1042,Z1042⟩,⟨(R Z1654 u128 128),(R (R Z4985 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),(R Z5827 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z6794,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,Z6833,(R u65 Z25 65)⟩,⟨Z1122,Z4362,Z1122,Z1122⟩,⟨Z1760,(R (R Z5007 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z5978,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7114,(R u65 Z232 65)⟩,⟨(R u20 Z1219 20),Z4599,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u104 Z1966 104),Z5173,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2776,Z6154,Z2776,Z2776⟩⟩,⟨⟨Z504,(R Z4006 u72 72),Z7571,Z504⟩,⟨Z1393,(R Z4757 u72 72),Z1393,Z1393⟩,⟨Z2224,Z5476,Z2224,Z2224⟩,⟨Z2978,Z6438,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4123,Z7776,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z5694,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3207 u128 128),Z6640,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z6872,(R u1 Z44 1)⟩,⟨Z1146,Z4404,Z1146,Z1146⟩,⟨Z1820,(R (R Z5025 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z6014,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z3733,Z7204,Z291⟩,⟨(R u93 Z1281 93),(R Z4647 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z5234,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨Z2807,Z6238,Z2807,Z2807⟩⟩,⟨⟨Z558,(R Z4036 u72 72),Z7621,Z558⟩,⟨Z1414,(R Z4809 u72 72),Z1414,Z1414⟩,⟨Z2247,Z5508,Z2247,Z2247⟩,⟨(R u60 Z3006 60),Z6476,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z979,Z4174,Z979,Z979⟩,⟨(R u29 Z1556 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z5734,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6684,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,Z6979,(R u1 Z92 1)⟩,⟨Z1178,Z4506,Z1178,Z1178⟩,⟨(R u104 Z1851 104),(R (R Z5045 u12 12) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2677 u84 84),Z6055,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z340,Z3816,Z7344,Z340⟩,⟨Z1335,Z4696,Z1335,Z1335⟩,⟨Z2156,(R Z5291 u103 103),Z2156,Z2156⟩,⟨(R u64 Z2842 64),Z6354,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4068 u12 12) u76 76),Z7671,(R Z694 u16 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z4841 u72 72) u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2304 45),Z5550,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3055 60),Z6518,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u20 Z998 20),(R Z4223 u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1594 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z5781,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7056,Z141⟩,⟨(R u20 Z1202 20),Z4547,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1906 109),Z5122,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6114,Z2750,Z2750⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3882,Z7506,(R (R Z379 u16 16) u40 40)⟩,⟨Z1357,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1357,Z1357⟩,⟨Z2185,Z5434,Z2185,Z2185⟩,⟨(R u104 Z2885 104),Z6404,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4096 u12 12) u76 76),Z7716,(R u80 Z759 80)⟩,⟨(R u93 Z1491 93),(R Z4885 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z5601,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6564,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4326,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4990 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z5845,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,Z6801,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,Z6841,(R u65 Z29 65)⟩,⟨Z1132,Z4368,Z1132,Z1132⟩,⟨Z1765,(R (R Z5012 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5986,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3682,Z7123,Z247⟩,⟨Z1231,Z4608,Z1231,Z1231⟩,⟨(R Z1998 u40 40),Z5186,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2780,Z6182,Z2780,Z2780⟩⟩,⟨⟨(R Z508 u76 76),(R Z4012 u72 72),Z7582,(R Z508 u76 76)⟩,⟨Z1400,(R Z4764 u72 72),Z1400,Z1400⟩,⟨Z2231,(R Z5482 u103 103),Z2231,Z2231⟩,⟨Z2990,Z6450,Z2990,Z2990⟩⟩,⟨⟨(R u20 Z894 20),Z4143,Z7818,(R u20 Z894 20)⟩,⟨(R u93 Z1528 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z5701,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3216 64),Z6656,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z6947,(R u65 Z64 65)⟩,⟨Z1155,Z4414,Z1155,Z1155⟩,⟨Z1827,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6022,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3741,Z7250,(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),Z4655,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),Z5253,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2818,Z6252,Z2818,Z2818⟩⟩,⟨⟨(R Z562 u76 76),(R Z4046 u72 72),Z7639,(R Z562 u76 76)⟩,⟨(R u60 Z1420 60),(R Z4819 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2256 60),(R Z5524 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3041,Z6486,Z3041,Z3041⟩⟩,⟨⟨(R Z984 u84 84),Z4183,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z5743,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3273 64),Z6696,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,Z6987,(R u1 Z104 1)⟩,⟨Z1182,Z4518,Z1182,Z1182⟩,⟨(R u104 Z1856 104),(R (R Z5050 u12 12) u76 76),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2682 49),Z6066,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,Z7355,(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,Z4706,Z1342,Z1342⟩,⟨Z2165,Z5306,Z2165,Z2165⟩,⟨(R u64 Z2851 64),Z6362,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4075 u12 12) u76 76),Z7676,(R u80 Z711 80)⟩,⟨(R u29 Z1473 29),(R Z4854 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z5561 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6534,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u20 Z1002 20),Z4231,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1627 u16 16),(R (R Z4974 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),(R Z5794 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,Z6758,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3639,Z7083,(R u20 Z160 20)⟩,⟨(R u20 Z1206 20),Z4552,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1945 u40 40),Z5143,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2757,Z6122,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7510,(R u65 Z446 65)⟩,⟨Z1362,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1362,Z1362⟩,⟨Z2197,Z5449,Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z6410,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4103 u12 12) u76 76),Z7721,(R u80 Z813 80)⟩,⟨(R u93 Z1495 93),(R Z4900 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z5626 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6579,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1091,Z4336,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z5864,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,Z6811,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3399,Z6819,(R u1 Z18 1)⟩,⟨Z1114,Z4349,Z1114,Z1114⟩,⟨Z1736,(R (R Z5000 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z5956,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3647,Z7100,(R (R Z191 u76 76) u84 84)⟩,⟨Z1211,Z4576,Z1211,Z1211⟩,⟨(R u104 Z1951 104),Z5161,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2769,Z6134,Z2769,Z2769⟩⟩,⟨⟨Z478,(R Z3990 u72 72),Z7532,Z478⟩,⟨Z1380,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1380,Z1380⟩,⟨Z2211,Z5464,Z2211,Z2211⟩,⟨Z2942,Z6424,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4114 u12 12) u76 76),Z7748,(R u80 (R Z827 u72 72) 80)⟩,⟨Z1500,(R (R Z4908 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5643,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6592,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z6850,Z35⟩,⟨Z1138,(R Z4390 u103 103),Z1138,Z1138⟩,⟨Z1811,(R (R Z5017 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z5996,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3710,Z7154,Z263⟩,⟨(R Z1251 u72 72),Z4620,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2003,Z5224,Z2003,Z2003⟩,⟨Z2787,Z6206,Z2787,Z2787⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4020 u72 72) u103 103),Z7591,(R Z533 u12 12)⟩,⟨Z1407,(R Z4800 u72 72),Z1407,Z1407⟩,⟨Z2238,Z5495,Z2238,Z2238⟩,⟨(R Z2995 u124 124),Z6460,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4156,Z7833,(R Z931 u84 84)⟩,⟨(R u93 Z1533 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),Z5723,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3260 u128 128),Z6666,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,Z6964,(R u65 Z69 65)⟩,⟨Z1170,Z4452,Z1170,Z1170⟩,⟨Z1838,(R (R Z5036 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u60 Z2645 60),Z6036,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z300,Z3762,Z7285,Z300⟩,⟨Z1315,Z4675,Z1315,Z1315⟩,⟨(R u109 Z2121 109),Z5273,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),Z6272,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4054 u12 12) u76 76),Z7653,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z4827 u72 72),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5537,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),Z6500,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u20 Z991 20),Z4196,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1581 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2441 64),Z5752,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3278 64),Z6725,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z6996,(R u65 Z125 65)⟩,⟨Z1195,Z4531,Z1195,Z1195⟩,⟨(R u104 Z1862 104),Z5064,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2720 113),Z6080,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,Z3873,Z7494,Z356⟩,⟨Z1347,Z4716,Z1347,Z1347⟩,⟨Z2177,Z5422,Z2177,Z2177⟩,⟨Z2870,Z6382,Z2870,Z2870⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4083 u12 12) u76 76),Z7691,(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),(R Z4864 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5567,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6546,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u20 Z1007 20),Z4247,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u80 Z1644 80),(R (R Z4980 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),(R Z5821 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,Z6773,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z6825,(R u65 Z22 65)⟩,⟨Z1119,Z4354,Z1119,Z1119⟩,⟨Z1755,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z5966,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,Z7111,(R u65 Z221 65)⟩,⟨Z1216,(R Z4592 u103 103),Z1216,Z1216⟩,⟨(R u104 Z1961 104),(R Z5168 u103 103),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2773,Z6148,Z2773,Z2773⟩⟩,⟨⟨Z495,(R Z3995 u72 72),Z7555,Z495⟩,⟨Z1389,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1389,Z1389⟩,⟨Z2218,Z5472,Z2218,Z2218⟩,⟨(R u60 Z2958 60),Z6432,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4119 u12 12) u76 76),Z7754,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5666,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3202,Z6634,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z6869,(R u1 Z39 1)⟩,⟨Z1143,Z4396,Z1143,Z1143⟩,⟨Z1815,(R (R Z5022 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6008,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,Z3718,Z7160,Z282⟩,⟨(R u29 Z1255 29),(R Z4636 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2073 104),Z5230,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2803,Z6214,Z2803,Z2803⟩⟩,⟨⟨Z554,(R Z4030 u72 72),Z7613,Z554⟩,⟨Z1411,(R Z4804 u72 72),Z1411,Z1411⟩,⟨Z2242,Z5502,Z2242,Z2242⟩,⟨Z2999,Z6470,Z2999,Z2999⟩⟩,⟨⟨Z936,Z4167,Z7846,Z936⟩,⟨Z1553,(R (R Z4932 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z5728 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3266 64),Z6678,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z6972,(R u1 Z89 1)⟩,⟨Z1174,(R Z4483 u103 103),Z1174,Z1174⟩,⟨Z1848,(R (R Z5041 u12 12) u76 76),Z1848,Z1848⟩,⟨Z2666,Z6050,Z2666,Z2666⟩⟩,⟨⟨Z310,Z3767,Z7314,Z310⟩,⟨Z1329,Z4691,Z1329,Z1329⟩,⟨Z2150,(R Z5287 u103 103),Z2150,Z2150⟩,⟨(R Z2838 u103 103),Z6284,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z671,(R (R Z4064 u12 12) u76 76),Z7668,Z671⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4831 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2299 45),Z5545,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3050 u124 124),Z6512,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u20 Z995 20),Z4211,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1591 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2474 80),Z5770,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6736,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7023,(R u65 Z129 65)⟩,⟨Z1199,Z4539,Z1199,Z1199⟩,⟨Z1871,Z5097,Z1871,Z1871⟩,⟨Z2744,Z6088,Z2744,Z2744⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3879,Z7502,(R (R Z375 u16 16) u40 40)⟩,⟨Z1354,Z4730,Z1354,Z1354⟩,⟨Z2182,Z5426,Z2182,Z2182⟩,⟨(R u104 Z2878 104),Z6394,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4092 u12 12) u76 76) u103 103),Z7703,(R u80 Z755 80)⟩,⟨(R u93 Z1488 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5579,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3068 60),Z6554,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u29 Z1044 29),Z4252,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4986 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5830 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,Z6795,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,Z6834,(R u65 Z26 65)⟩,⟨Z1125,Z4364,Z1125,Z1125⟩,⟨Z1761,(R (R Z5008 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z5980,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,Z7116,(R u65 Z233 65)⟩,⟨(R u20 Z1220 20),Z4603,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1969,Z5179,Z1969,Z1969⟩,⟨Z2777,Z6156,Z2777,Z2777⟩⟩,⟨⟨Z505,(R Z4007 u72 72),Z7572,Z505⟩,⟨Z1394,(R Z4758 u72 72),Z1394,Z1394⟩,⟨Z2225,Z5477,Z2225,Z2225⟩,⟨Z2979,Z6440,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4130,Z7777,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z5697,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),Z6644,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z6874,(R u1 Z45 1)⟩,⟨Z1147,Z4406,Z1147,Z1147⟩,⟨Z1821,(R (R Z5027 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6016,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3735,Z7215,Z292⟩,⟨(R u93 Z1286 93),(R Z4648 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R (R Z2081 u72 72) u103 103) 104),Z5236,(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 (R (R Z2081 u72 72) u103 103) 104)⟩,⟨Z2809,Z6242,Z2809,Z2809⟩⟩,⟨⟨(R Z559 u76 76),(R Z4042 u72 72),Z7625,(R Z559 u76 76)⟩,⟨(R u20 Z1415 20),(R Z4811 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2248 60),Z5516,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3009 60),Z6478,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z980,Z4175,Z980,Z980⟩,⟨(R u29 Z1557 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z5736,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6690,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,Z6980,(R u1 Z99 1)⟩,⟨Z1179,Z4507,Z1179,Z1179⟩,⟨Z1852,(R (R Z5046 u12 12) u76 76),Z1852,Z1852⟩,⟨(R (R Z2678 u84 84) u124 124),Z6056,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z343,Z3821,Z7346,Z343⟩,⟨Z1336,Z4702,Z1336,Z1336⟩,⟨Z2157,Z5299,Z2157,Z2157⟩,⟨Z2844,Z6356,Z2844,Z2844⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4070 u12 12) u76 76),Z7673,(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R Z4843 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z5554,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3056 60),Z6520,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u20 Z999 20),(R Z4224 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1595 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),Z5784,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,Z6752,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3632,Z7057,(R u20 Z147 20)⟩,⟨Z1203,Z4548,Z1203,Z1203⟩,⟨(R Z1920 u103 103),Z5133,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2752,Z6116,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z3884,Z7507,(R u1 Z408 1)⟩,⟨Z1358,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1358,Z1358⟩,⟨Z2187,Z5436,Z2187,Z2187⟩,⟨(R Z2888 u128 128),Z6405,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z776,(R (R Z4099 u12 12) u76 76),Z7718,Z776⟩,⟨(R u93 Z1492 93),(R Z4890 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5603,Z2329,Z2329⟩,⟨(R u60 Z3072 60),Z6574,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u93 Z1077 93),Z4327,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z5848,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,Z6804,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z6842,(R u65 Z30 65)⟩,⟨Z1133,Z4375,Z1133,Z1133⟩,⟨Z1770,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1770,Z1770⟩,⟨Z2574,Z5988,Z2574,Z2574⟩⟩,⟨⟨Z249,Z3684,Z7125,Z249⟩,⟨Z1236,Z4615,Z1236,Z1236⟩,⟨(R Z1999 u40 40),Z5192,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2781,Z6186,Z2781,Z2781⟩⟩,⟨⟨(R Z509 u76 76),(R Z4015 u72 72),Z7583,(R Z509 u76 76)⟩,⟨Z1401,(R Z4766 u72 72),Z1401,Z1401⟩,⟨Z2232,(R Z5483 u103 103),Z2232,Z2232⟩,⟨Z2991,Z6452,Z2991,Z2991⟩⟩,⟨⟨Z908,Z4146,Z7820,Z908⟩,⟨(R u93 Z1529 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z5713,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3237,Z6658,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,Z6948,(R u65 Z65 65)⟩,⟨Z1158,Z4415,Z1158,Z1158⟩,⟨Z1828,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6024,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3756,Z7259,(R Z296 u72 72)⟩,⟨Z1304,Z4659,Z1304,Z1304⟩,⟨(R u45 Z2090 45),Z5256,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2820,Z6254,Z2820,Z2820⟩⟩,⟨⟨(R Z563 u76 76),(R Z4047 u72 72),Z7640,(R Z563 u76 76)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z4820 u72 72),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2259 60),Z5526,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3042,Z6488,Z3042,Z3042⟩⟩,⟨⟨(R Z985 u84 84),Z4184,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z5745,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3274 64),Z6704,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z6989,(R u65 Z115 65)⟩,⟨Z1184,Z4519,Z1184,Z1184⟩,⟨(R u104 Z1857 104),(R (R Z5052 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2708 113),Z6068,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3860,Z7383,(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,Z4707,Z1343,Z1343⟩,⟨Z2170,Z5308,Z2170,Z2170⟩,⟨(R u64 Z2855 64),Z6366,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4076 u12 12) u76 76),Z7678,(R u80 Z712 80)⟩,⟨(R u29 Z1474 29),(R Z4855 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z5562 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3060 60),Z6536,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u20 Z1003 20),Z4236,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1637,(R (R Z4975 u12 12) u76 76),Z1637,Z1637⟩,⟨(R u113 Z2508 113),Z5797,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,Z6765,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3641,Z7084,(R Z163 u12 12)⟩,⟨(R u20 Z1207 20),Z4556,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1946 u40 40),Z5146,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2762,Z6126,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7516,(R u65 Z452 65)⟩,⟨Z1368,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1368,Z1368⟩,⟨Z2198,Z5458,Z2198,Z2198⟩,⟨(R u113 Z2928 113),Z6412,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4104 u12 12) u76 76),Z7725,(R u80 Z819 80)⟩,⟨(R u93 Z1496 93),(R Z4903 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z5627 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6580,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1095,(R Z4338 u103 103),Z1095,Z1095⟩,⟨Z1712,(R (R Z4995 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z5865,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3417,Z6820,(R u65 Z19 65)⟩,⟨Z1116,Z4350,Z1116,Z1116⟩,⟨Z1749,(R (R Z5001 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z5958,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3649,Z7101,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1213 20),Z4584,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u104 Z1953 104),Z5163,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2770,Z6136,Z2770,Z2770⟩⟩,⟨⟨(R Z483 u12 12),(R Z3991 u72 72),Z7546,(R Z483 u12 12)⟩,⟨Z1382,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1382,Z1382⟩,⟨Z2212,Z5466,Z2212,Z2212⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4115 u12 12) u76 76),Z7749,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z5645,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3169 64),Z6596,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z6851,(R u1 Z36 1)⟩,⟨Z1139,(R Z4391 u103 103),Z1139,Z1139⟩,⟨(R Z1812 u103 103),(R (R Z5019 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6002,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3712,Z7155,Z267⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4623 u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u104 Z2067 104),Z5225,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2795,Z6208,Z2795,Z2795⟩⟩,⟨⟨(R Z536 u12 12),(R Z4023 u72 72),Z7592,(R Z536 u12 12)⟩,⟨Z1408,(R Z4801 u72 72),Z1408,Z1408⟩,⟨Z2239,Z5498,Z2239,Z2239⟩,⟨(R Z2996 u124 124),Z6466,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4158 u103 103),Z7835,(R Z932 u84 84)⟩,⟨(R u93 Z1534 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z5724,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3261 u128 128),Z6668,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,Z6965,(R u65 Z70 65)⟩,⟨Z1171,Z4455,Z1171,Z1171⟩,⟨(R Z1839 u40 40),(R (R Z5037 u12 12) u76 76),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6038,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z304,Z3763,Z7307,Z304⟩,⟨Z1316,Z4677,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z5280,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z6274,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4055 u12 12) u76 76),Z7654,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,(R Z4828 u72 72),Z1440,Z1440⟩,⟨(R (R Z2294 u76 76) u124 124),Z5538,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z6506,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u20 Z992 20),Z4198,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1582 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5754,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u64 Z3279 64),Z6732,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7016,(R u65 Z126 65)⟩,⟨Z1196,Z4534,Z1196,Z1196⟩,⟨(R u104 Z1863 104),Z5068,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2731,Z6082,Z2731,Z2731⟩⟩,⟨⟨Z359,Z3874,Z7495,Z359⟩,⟨Z1348,Z4718,Z1348,Z1348⟩,⟨Z2178,(R Z5423 u103 103),Z2178,Z2178⟩,⟨(R u104 Z2872 104),Z6384,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4084 u12 12) u76 76),Z7694,(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),(R Z4869 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5568,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6548,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u20 Z1008 20),Z4248,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u80 Z1646 80),(R (R Z4982 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2513 113),(R Z5823 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,Z6774,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z6826,(R u65 Z23 65)⟩,⟨Z1120,Z4355,Z1120,Z1120⟩,⟨Z1756,(R (R Z5005 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z5974,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,Z7112,(R u65 Z226 65)⟩,⟨Z1217,Z4595,Z1217,Z1217⟩,⟨(R u104 Z1962 104),(R Z5170 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2774,Z6150,Z2774,Z2774⟩⟩,⟨⟨Z502,(R Z3996 u72 72),Z7559,Z502⟩,⟨Z1390,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1390,Z1390⟩,⟨Z2220,(R Z5473 u103 103),Z2220,Z2220⟩,⟨(R u60 Z2959 60),Z6434,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4120 u12 12) u76 76),Z7756,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R Z5681 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),Z6636,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,Z6870,(R u1 Z40 1)⟩,⟨Z1144,Z4402,Z1144,Z1144⟩,⟨(R Z1817 u103 103),(R (R Z5023 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6010,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3719,Z7163,Z283⟩,⟨(R u29 Z1260 29),(R Z4643 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z5231,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨Z2804,Z6220,Z2804,Z2804⟩⟩,⟨⟨Z556,(R Z4034 u72 72),Z7614,Z556⟩,⟨Z1412,(R Z4806 u72 72),Z1412,Z1412⟩,⟨Z2243,Z5504,Z2243,Z2243⟩,⟨(R u60 Z3000 60),Z6472,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u20 Z941 20),Z4171,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1554 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z5730 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3267 64),Z6680,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3568,Z6975,(R u1 Z90 1)⟩,⟨Z1175,Z4495,Z1175,Z1175⟩,⟨(R u104 Z1849 104),(R (R Z5042 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2675 u124 124),Z6053,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z320,Z3773,Z7326,Z320⟩,⟨Z1330,Z4694,Z1330,Z1330⟩,⟨Z2151,(R Z5288 u103 103),Z2151,Z2151⟩,⟨(R Z2839 u103 103),Z6350,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4066 u12 12) u76 76),Z7669,(R Z692 u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z4838 u72 72),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2300 45),Z5547,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6514,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u20 Z996 20),Z4216,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1592 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5772,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6739,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,Z7027,(R u65 Z130 65)⟩,⟨Z1200,Z4540,Z1200,Z1200⟩,⟨(R u45 Z1873 45),Z5110,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,Z6090,Z2748,Z2748⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3880,Z7503,(R (R Z377 u16 16) u40 40)⟩,⟨Z1355,Z4731,Z1355,Z1355⟩,⟨Z2183,Z5427,Z2183,Z2183⟩,⟨Z2879,Z6396,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4094 u12 12) u76 76),Z7712,(R u80 Z756 80)⟩,⟨(R u93 Z1489 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6556,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z1065,Z4314,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4987 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5831 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,Z6799,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,Z6836,(R u65 Z27 65)⟩,⟨Z1128,Z4366,Z1128,Z1128⟩,⟨Z1762,(R (R Z5010 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z5982,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3679,Z7121,(R u65 Z239 65)⟩,⟨Z1221,Z4604,Z1221,Z1221⟩,⟨Z1975,Z5183,Z1975,Z1975⟩,⟨Z2778,Z6170,Z2778,Z2778⟩⟩,⟨⟨(R Z506 u76 76),(R Z4009 u72 72),Z7573,(R Z506 u76 76)⟩,⟨Z1395,(R Z4759 u72 72),Z1395,Z1395⟩,⟨Z2229,Z5479,Z2229,Z2229⟩,⟨Z2982,Z6444,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4132,Z7782,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z5698,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,Z6648,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z6876,(R u65 Z62 65)⟩,⟨Z1148,Z4407,Z1148,Z1148⟩,⟨Z1822,(R (R Z5028 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6018,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z3737,Z7216,Z293⟩,⟨(R u93 Z1287 93),Z4649,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5242,Z2083,Z2083⟩,⟨Z2815,Z6246,Z2815,Z2815⟩⟩,⟨⟨(R Z560 u76 76),(R Z4043 u72 72),Z7637,(R Z560 u76 76)⟩,⟨(R u60 Z1417 60),(R Z4815 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),Z5522,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3037,Z6480,Z3037,Z3037⟩⟩,⟨⟨Z981,Z4176,Z981,Z981⟩,⟨(R u29 Z1564 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z5737,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6692,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z6985,(R u1 Z101 1)⟩,⟨Z1180,Z4511,Z1180,Z1180⟩,⟨Z1854,(R (R Z5047 u12 12) u76 76),Z1854,Z1854⟩,⟨(R (R Z2679 u84 84) u124 124),Z6058,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3823,Z7347,(R Z347 u72 72)⟩,⟨Z1337,Z4703,Z1337,Z1337⟩,⟨Z2158,Z5302,Z2158,Z2158⟩,⟨(R u64 Z2845 64),Z6358,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z696,(R (R Z4071 u12 12) u76 76),Z7674,Z696⟩,⟨(R u29 Z1470 29),(R Z4845 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z5559 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6524,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u20 Z1000 20),Z4227,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1606,(R (R Z4972 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z5785,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6755,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3633,Z7061,(R u20 Z153 20)⟩,⟨Z1204,Z4550,Z1204,Z1204⟩,⟨Z1924,Z5136,Z1924,Z1924⟩,⟨Z2753,Z6118,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7508,(R u65 Z434 65)⟩,⟨Z1359,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1359,Z1359⟩,⟨Z2189,Z5438,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6406,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4101 u12 12) u76 76),Z7719,(R u80 Z806 80)⟩,⟨(R u93 Z1493 93),(R Z4897 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5606,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3076 60),Z6576,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u93 Z1082 93),Z4332,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z5852,Z2522,Z2522⟩,⟨Z3373,Z6806,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,Z6843,(R u65 Z31 65)⟩,⟨Z1134,Z4379,Z1134,Z1134⟩,⟨Z1788,(R (R Z5014 u12 12) u76 76),Z1788,Z1788⟩,⟨Z2575,Z5990,Z2575,Z2575⟩⟩,⟨⟨Z250,Z3688,Z7132,Z250⟩,⟨Z1242,Z4616,Z1242,Z1242⟩,⟨(R Z2000 u40 40),Z5213,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2782,Z6190,Z2782,Z2782⟩⟩,⟨⟨(R Z511 u76 76),(R Z4016 u72 72),Z7585,(R Z511 u76 76)⟩,⟨Z1402,(R Z4778 u72 72),Z1402,Z1402⟩,⟨Z2235,(R Z5486 u103 103),Z2235,Z2235⟩,⟨Z2992,Z6454,Z2992,Z2992⟩⟩,⟨⟨Z926,Z4147,Z7821,Z926⟩,⟨(R u93 Z1530 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2381,Z5718,Z2381,Z2381⟩,⟨Z3254,Z6660,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z6956,(R u65 Z66 65)⟩,⟨Z1164,Z4416,Z1164,Z1164⟩,⟨Z1832,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z6030,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3758,Z7272,(R Z297 u72 72)⟩,⟨Z1307,Z4667,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z5260 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2822,Z6258,Z2822,Z2822⟩⟩,⟨⟨Z564,(R Z4048 u72 72),Z7643,Z564⟩,⟨(R u20 Z1424 20),(R Z4821 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2269,Z5527,Z2269,Z2269⟩,⟨Z3043,Z6494,Z3043,Z3043⟩⟩,⟨⟨(R Z986 u84 84),Z4186,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z5746,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6718,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z6992,(R u65 Z116 65)⟩,⟨Z1187,Z4520,Z1187,Z1187⟩,⟨Z1858,(R (R Z5053 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z6074,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3861,Z7390,(R (R Z351 u72 72) u103 103)⟩,⟨Z1344,Z4708,Z1344,Z1344⟩,⟨Z2171,Z5309,Z2171,Z2171⟩,⟨(R u64 Z2858 64),Z6374,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z722,(R (R Z4078 u12 12) u76 76),Z7679,Z722⟩,⟨(R u29 Z1476 29),(R Z4857 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),(R Z5564 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3061 60),Z6542,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u20 Z1004 20),Z4239,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u80 Z1638 80),(R (R Z4977 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2509 113),Z5802,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z6766,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3642,Z7089,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1208 20),(R Z4558 u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1947 u40 40),Z5147,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2763,Z6128,Z2763,Z2763⟩⟩,⟨⟨Z455,(R Z3979 u72 72),Z7522,Z455⟩,⟨Z1369,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1369,Z1369⟩,⟨Z2199,Z5459,Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z6414,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4106 u12 12) u76 76),Z7730,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5633,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6582,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1107,(R Z4340 u103 103),Z1107,Z1107⟩,⟨Z1723,(R (R Z4996 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z5868,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3392,Z6813,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3418,Z6822,(R u65 Z20 65)⟩,⟨Z1117,Z4351,Z1117,Z1117⟩,⟨Z1751,(R (R Z5002 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z5962,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3651,Z7107,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1214 20),Z4588,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u104 Z1954 104),Z5164,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2771,Z6142,Z2771,Z2771⟩⟩,⟨⟨Z491,(R Z3992 u72 72),Z7547,Z491⟩,⟨Z1383,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1383,Z1383⟩,⟨Z2215,Z5467,Z2215,Z2215⟩,⟨(R u60 Z2947 60),Z6428,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4116 u12 12) u76 76),Z7750,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z5646,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3170 64),Z6630,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z6863,(R u1 Z37 1)⟩,⟨Z1140,(R Z4392 u103 103),Z1140,Z1140⟩,⟨(R Z1813 u103 103),(R (R Z5020 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6004,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z3715,Z7158,Z270⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4627 u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u104 Z2068 104),(R Z5227 u103 103),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2796,Z6210,Z2796,Z2796⟩⟩,⟨⟨(R Z537 u12 12),(R Z4024 u72 72),Z7598,(R Z537 u12 12)⟩,⟨Z1409,(R Z4802 u72 72),Z1409,Z1409⟩,⟨Z2240,Z5499,Z2240,Z2240⟩,⟨Z2997,Z6467,Z2997,Z2997⟩⟩,⟨⟨(R Z933 u84 84),(R Z4159 u103 103),Z7840,(R Z933 u84 84)⟩,⟨(R u93 Z1535 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R Z5726 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z6674,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z6967,(R u65 Z71 65)⟩,⟨Z1172,Z4466,Z1172,Z1172⟩,⟨(R u104 Z1845 104),(R (R Z5038 u12 12) u76 76),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6046,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z308,Z3764,Z7308,Z308⟩,⟨Z1321,Z4679,Z1321,Z1321⟩,⟨Z2136,Z5283,Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z6278,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4056 u12 12) u76 76),Z7658,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4829 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2297 45),Z5540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),Z6508,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u20 Z993 20),Z4199,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1583 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2468 80),Z5760,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3280 64),Z6734,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7020,(R u65 Z127 65)⟩,⟨Z1197,Z4535,Z1197,Z1197⟩,⟨Z1864,Z5093,Z1864,Z1864⟩,⟨Z2734,Z6084,Z2734,Z2734⟩⟩,⟨⟨Z365,Z3875,Z7496,Z365⟩,⟨Z1349,Z4719,Z1349,Z1349⟩,⟨Z2179,Z5424,Z2179,Z2179⟩,⟨Z2873,Z6386,Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4087 u12 12) u76 76),Z7698,(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),(R Z4872 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5573,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3066 60),Z6550,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u20 Z1009 20),Z4250,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u80 Z1649 80),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2514 113),(R Z5824 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z6793,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z6827,(R u65 Z24 65)⟩,⟨Z1121,Z4356,Z1121,Z1121⟩,⟨Z1759,(R (R Z5006 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z5976,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3674,Z7113,(R u65 Z227 65)⟩,⟨(R u20 Z1218 20),Z4596,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u104 Z1963 104),(R Z5171 u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2775,Z6152,Z2775,Z2775⟩⟩,⟨⟨Z503,(R Z4003 u72 72),Z7567,Z503⟩,⟨Z1391,(R Z4753 u72 72),Z1391,Z1391⟩,⟨Z2223,Z5474,Z2223,Z2223⟩,⟨(R u60 Z2962 60),Z6436,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4122,Z7761,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),(R Z5682 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3206 u128 128),Z6638,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z6871,(R u1 Z42 1)⟩,⟨Z1145,Z4403,Z1145,Z1145⟩,⟨Z1818,(R (R Z5024 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z3724,Z7165,Z290⟩,⟨(R u29 Z1261 29),(R Z4644 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),Z5233,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨Z2806,Z6224,Z2806,Z2806⟩⟩,⟨⟨Z557,(R Z4035 u72 72),Z7618,Z557⟩,⟨Z1413,(R Z4807 u72 72),Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z5505,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3005 60),Z6474,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z962,Z4172,Z962,Z962⟩,⟨(R u29 Z1555 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),(R Z5731 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3268 64),Z6682,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,Z6976,(R u1 Z91 1)⟩,⟨Z1177,Z4499,Z1177,Z1177⟩,⟨(R u104 Z1850 104),(R (R Z5043 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6054,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z323,Z3774,Z7340,Z323⟩,⟨Z1333,Z4695,Z1333,Z1333⟩,⟨Z2152,(R Z5290 u103 103),Z2152,Z2152⟩,⟨Z2840,Z6352,Z2840,Z2840⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4067 u12 12) u76 76),Z7670,(R Z693 u16 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z4840 u72 72),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2303 45),Z5549,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3054 60),Z6516,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u20 Z997 20),(R Z4222 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1593 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5779,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R u64 Z3284 64),Z6741,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z139,Z3619,Z7029,Z139⟩,⟨Z1201,Z4546,Z1201,Z1201⟩,⟨(R u109 Z1905 109),Z5120,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6106,Z2749,Z2749⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3881,Z7505,(R (R Z378 u16 16) u40 40)⟩,⟨Z1356,Z4732,Z1356,Z1356⟩,⟨Z2184,Z5430,Z2184,Z2184⟩,⟨(R u104 Z2882 104),Z6402,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4095 u12 12) u76 76),Z7715,(R u80 Z758 80)⟩,⟨(R u93 Z1490 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5593,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6560,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4316,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4989 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z5842,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,Z6839,(R u65 Z28 65)⟩,⟨Z1131,Z4367,Z1131,Z1131⟩,⟨Z1763,(R (R Z5011 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z5984,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3680,Z7122,Z244⟩,⟨Z1229,Z4607,Z1229,Z1229⟩,⟨Z1996,Z5185,Z1996,Z1996⟩,⟨Z2779,Z6178,Z2779,Z2779⟩⟩,⟨⟨(R Z507 u76 76),(R Z4010 u72 72),Z7575,(R Z507 u76 76)⟩,⟨Z1396,(R (R Z4760 u72 72) u103 103),Z1396,Z1396⟩,⟨Z2230,Z5480,Z2230,Z2230⟩,⟨Z2989,Z6449,Z2989,Z2989⟩⟩,⟨⟨Z883,Z4134,Z7789,Z883⟩,⟨(R u93 Z1527 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z5700,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z6654,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z6894,(R u65 Z63 65)⟩,⟨Z1154,Z4408,Z1154,Z1154⟩,⟨Z1826,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3738,Z7242,(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z4651,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5252,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z6250,Z2817,Z2817⟩⟩,⟨⟨(R Z561 u76 76),(R Z4044 u72 72),Z7638,(R Z561 u76 76)⟩,⟨(R u20 Z1418 20),(R Z4816 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2254 60),Z5523,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3038,Z6484,Z3038,Z3038⟩⟩,⟨⟨(R Z983 u84 84),Z4182,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z5742,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3272 64),Z6694,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z6986,(R u1 Z103 1)⟩,⟨Z1181,Z4515,Z1181,Z1181⟩,⟨(R u104 Z1855 104),(R (R Z5049 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6062,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3830,Z7351,(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,Z4704,Z1341,Z1341⟩,⟨Z2159,Z5305,Z2159,Z2159⟩,⟨(R u64 Z2849 64),Z6360,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4074 u12 12) u76 76),Z7675,(R u80 Z708 80)⟩,⟨(R u29 Z1472 29),(R Z4852 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R Z5560 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6528,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u20 Z1001 20),Z4228,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u64 Z1624 64),(R (R Z4973 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2506 113),Z5788,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z6757,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3635,Z7082,(R u20 Z157 20)⟩,⟨Z1205,Z4551,Z1205,Z1205⟩,⟨Z1943,(R Z5140 u103 103),Z1943,Z1943⟩,⟨Z2754,Z6120,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z3974 u12 12) u72 72) u76 76),Z7509,(R u65 Z440 65)⟩,⟨Z1360,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1360,Z1360⟩,⟨Z2191,Z5445,Z2191,Z2191⟩,⟨(R u113 Z2921 113),Z6408,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4102 u12 12) u76 76),Z7720,(R u80 Z807 80)⟩,⟨(R u93 Z1494 93),(R Z4899 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5610,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6578,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1083 93),Z4334,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4993 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z5859,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,Z6807,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3464,Z6846,(R u65 Z32 65)⟩,⟨Z1135,Z4384,Z1135,Z1135⟩,⟨Z1789,(R (R Z5015 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5992,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,Z3707,Z7139,Z261⟩,⟨(R (R Z1248 u72 72) u84 84),Z4618,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2001 u40 40),Z5216,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2783,Z6192,Z2783,Z2783⟩⟩,⟨⟨Z512,(R (R Z4018 u72 72) u103 103),Z7588,Z512⟩,⟨Z1404,(R Z4782 u72 72),Z1404,Z1404⟩,⟨Z2236,Z5492,Z2236,Z2236⟩,⟨(R Z2993 u124 124),Z6456,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z927,Z4154,Z7825,Z927⟩,⟨(R u93 Z1531 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z5719,Z2382,Z2382⟩,⟨(R Z3258 u128 128),Z6662,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,Z6959,(R u65 Z67 65)⟩,⟨Z1167,Z4418,Z1167,Z1167⟩,⟨Z1833,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6032,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,Z3759,Z7275,Z298⟩,⟨Z1309,Z4668,Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z5262,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z6268,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4050 u12 12) u76 76),Z7645,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1426 60),(R Z4822 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2270,(R Z5534 u103 103),Z2270,Z2270⟩,⟨Z3044,Z6496,Z3044,Z3044⟩⟩,⟨⟨Z988,Z4187,Z988,Z988⟩,⟨(R u29 Z1569 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),Z5748,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6719,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,Z6994,(R u65 Z117 65)⟩,⟨Z1190,(R Z4523 u103 103),Z1190,Z1190⟩,⟨Z1860,(R (R Z5056 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6076,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3866,Z7489,(R Z352 u103 103)⟩,⟨Z1345,Z4714,Z1345,Z1345⟩,⟨Z2174,Z5312,Z2174,Z2174⟩,⟨Z2867,Z6378,Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z4079 u12 12) u76 76),Z7680,Z724⟩,⟨(R u29 Z1477 29),(R Z4858 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z5565 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3062 60),Z6543,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u20 Z1005 20),Z4240,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u80 Z1640 80),(R (R Z4978 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2510 113),Z5806,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z6769,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3644,Z7095,(R (R Z189 u72 72) u76 76)⟩,⟨Z1209,(R Z4560 u103 103),Z1209,Z1209⟩,⟨(R Z1948 u40 40),Z5150,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2764,Z6130,Z2764,Z2764⟩⟩,⟨⟨Z459,(R Z3982 u72 72),Z7524,Z459⟩,⟨Z1370,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1370,Z1370⟩,⟨Z2209,Z5460,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6416,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4107 u12 12) u76 76),Z7734,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z5636,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6584,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1108,Z4344,Z1108,Z1108⟩,⟨Z1734,(R (R Z4997 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z5871,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3393,Z6816,Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32465 ok32465)
