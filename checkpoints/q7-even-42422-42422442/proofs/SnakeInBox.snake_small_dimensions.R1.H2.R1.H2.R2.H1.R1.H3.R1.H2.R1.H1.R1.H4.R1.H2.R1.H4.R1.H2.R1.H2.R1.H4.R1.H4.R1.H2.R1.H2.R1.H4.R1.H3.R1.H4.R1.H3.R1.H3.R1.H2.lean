import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s19472 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9298239962830412316700) (lf 286725) (lf 286725)) (node (lf 4362543157) (lf 9298239987019668127816) (lf 4362543157) (lf 4362543157)) (node (lf 1892547) (lf 8560118002699601379364) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 118209782145171) (lf 6715398563727063498796) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 972862741596012564) (lf 12819226783) (lf 12819226783)) (lf 16040943787) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 8265042160611307880494) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557845983428) (lf 972858889278226440) (lf 127557845983428) (lf 127557845983428)) (lf 16577896691) (lf 1080963977066709046)) (node (node (lf 1974445) (lf 8855301946572114755638) (lf 1974445) (lf 1974445)) (node (lf 15101272265) (lf 972859988789870606) (lf 15101272265) (lf 15101272265)) (lf 8389566573) (lf 1144046257687216240))) (node (node (node (lf 4630585349) (lf 8855220868584682405918) (lf 4630585349) (lf 4630585349)) (node (lf 1564861) (lf 9372081008709192351820) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 9002983975657512042532) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 3825377289) (lf 8855301941074556616748) (lf 3825377289) (lf 3825377289)) (node (lf 1728707) (lf 137999715794980) (lf 1728707) (lf 1728707)) (lf 139104396091621) (lf 1134992876326379548)) (node (node (lf 7046897703) (lf 8855446057362144362542) (lf 7046897703) (lf 7046897703)) (node (lf 129757137707210) (lf 1044925280483049480) (lf 129757137707210) (lf 129757137707210)) (lf 16443547829) (lf 1080971125838446656)) (node (node (lf 93091568025198314593337380) (lf 8265105215404137693238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056395) (lf 8781388850795878055956) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054) (lf 9371720694350722990108))) (node (node (node (lf 13356032135) (lf 9371765731446508404766) (lf 13356032135) (lf 13356032135)) (node (lf 8389140541) (lf 9372081014206750490710) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 972878680488017976) (lf 7449927751) (lf 7449927751)) (lf 3539291)) (node (node (lf 10478020865789331144716) (lf 8265105209906579554348) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512007) (lf 138001057972280) (lf 13490512007) (lf 13490512007)) (lf 13503521126143666995246) (lf 864785697394393132)) (node (node (lf 24741897609229) (lf 7896071253637961613364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890756684) (lf 1044942872669356040) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 17114783927) (lf 14362632278)) (node (node (lf 9002857885867424645268) (lf 112163071557696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523620447) (lf 9076536757075279380502) (lf 8523620447) (lf 8523620447)) (lf 3449251) (lf 8264961085922410414108))) (node (node (node (lf 14161207443) (lf 8265060166213724373022) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 138001997414408) (lf 1564735) (lf 1564735)) (node (lf 7047274569) (lf 8560262136579375169606) (lf 7047274569) (lf 7047274569)) (lf 3309935)) (node (node (lf 123158188507292) (lf 9371756733043346669614) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120437257) (lf 1062968269717995608) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017710) (lf 1080959579020197934)) (node (node (lf 11142112669538808283150) (lf 131953475846196) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 675621309442588684) (lf 118211661586583) (lf 118211661586583)) (lf 16443580633) (lf 1135024764781297750)) (node (node (lf 135801968418967) (lf 9371954901322555981888) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321753) (lf 972859988790345750) (lf 6510321753) (lf 6510321753)) (lf 3473695) (lf 9371846795140289593372)))) (node (node (node (node (lf 1204357) (lf 94568603549726) (lf 1204357) (lf 1204357)) (node (lf 106115288719541) (lf 123158993305676) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 8707745998485074772004) (lf 1925283) (lf 1925283)) (lf 3440955)) (node (node (lf 819742003734659206) (lf 8264952087519248678956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 882790749182656534) (lf 1581121) (lf 1581121)) (lf 68727060930637) (lf 810733699330375708)) (node (node (lf 100617059360903) (lf 112161863598126) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663115) (lf 747680004065902600) (lf 1663115) (lf 1663115)) (lf 16577880243) (lf 1144014371850010678)) (node (node (lf 3691421747) (lf 7896107283534492270646) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608356753915930) (lf 6051207677487115059220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548161054703836) (lf 1144052856904466556))) (node (node (node (lf 11074183301) (lf 7379508364282998194206) (lf 11074183301) (lf 11074183301)) (node (lf 1564851) (lf 139652339056726) (lf 1564851) (lf 1564851)) (node (lf 15906676933) (lf 7969822193439333613606) (lf 15906676933) (lf 15906676933)) (lf 3227975)) (node (node (lf 1261038683465875464) (lf 7896107278036934131756) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 112713432342661) (lf 1071946881670430756) (lf 112713432342661) (lf 112713432342661)) (lf 139104396091565) (lf 810734798842003486)) (node (node (lf 7046733833) (lf 9372026949020989390894) (lf 7046733833) (lf 7046733833)) (node (lf 130856783528134) (lf 91264834125832) (lf 130856783528134) (lf 130856783528134)) (lf 69826975031351) (lf 1144019869408149568)) (node (node (lf 99517816152213) (lf 8855446061760190873654) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321741) (lf 828743700665794580) (lf 6510321741) (lf 6510321741)) (lf 8523751521) (lf 8855220867485170778140))) (node (node (node (lf 111062084173963) (lf 7896071241543333707806) (lf 111062084173963) (lf 111062084173963)) (node (lf 4094009373) (lf 9372081028500401651824) (lf 4094009373) (lf 4094009373)) (node (lf 16040927463) (lf 8707836081472738623544) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 990895282651873428) (lf 8855446056262632734764) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453701) (lf 1071957876786708536) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735783) (lf 11543273516)) (node (node (lf 11068532857727317475340) (lf 9371810779537410097204) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16309182611) (lf 972886377069330440) (lf 16309182611) (lf 16309182611)) (lf 140204310421719) (lf 15033983072)) (node (node (lf 93694038668630720082395158) (lf 9298077853035035983936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523603999) (lf 7969741119849947774998) (lf 8523603999) (lf 8523603999)) (lf 3244303) (lf 7379562406379015110684))) (node (node (node (lf 810733704834072708) (lf 138549069316126) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523358271) (lf 138004279394312) (lf 8523358271) (lf 8523358271)) (node (lf 132506789404873) (lf 1062977062656868432) (lf 132506789404873) (lf 132506789404873)) (lf 3277173)) (node (node (lf 1400995) (lf 8264961095818015064110) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 1130534364192292972) (lf 57730333810761) (lf 57730333810761)) (lf 7584211049) (lf 12080930868)) (node (node (lf 16040452267) (lf 9298122882434240004148) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 828752495148040204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135256306680024) (lf 1080987066810892384)) (node (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095064) (lf 8707836062781040951318) (lf 123709958095064) (lf 123709958095064)) (lf 3391789) (lf 9298077833243826683932)))) (node (node (node (node (lf 1335431) (lf 9297933719155262193694) (lf 1335431) (lf 1335431)) (node (lf 105565532897460) (lf 8855401037858544992332) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876069) (lf 972867685371740196) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 963870386419851398) (lf 7084369473998944649260) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581241) (lf 1071941933532561430) (lf 1581241) (lf 1581241)) (lf 68726792233005) (lf 878307490923020316)) (node (node (lf 1035927981531652258) (lf 9371864819434403758126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625501773) (lf 972859988789870600) (lf 59929625501773) (lf 59929625501773)) (lf 1675407238955417700) (lf 12886237248)) (node (node (lf 16308936883) (lf 8265060179407863906358) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 8559964871516177481748) (lf 2056413) (lf 2056413)) (lf 9335178535360133824700) (lf 8264852999531353325596))) (node (node (node (lf 1543577607) (lf 9371756724247253647390) (lf 1543577607) (lf 1543577607)) (node (lf 1466523) (lf 138554572243056) (lf 1466523) (lf 1466523)) (node (lf 15369543845) (lf 1044926379995037734) (lf 15369543845) (lf 15369543845)) (lf 3293521)) (node (node (lf 1261056277933621256) (lf 112161729380396) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1026930679425286276) (lf 91269867634726) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9298240007368016167116) (lf 10940039198)) (node (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 15973728454) (lf 1098969576328445960) (lf 15973728454) (lf 15973728454)) (lf 13798700558169410289718) (lf 13422362691)) (node (node (lf 134702591025317) (lf 9372026953419035902006) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369885) (lf 8560172037099036901396) (lf 8389369885) (lf 8389369885)) (lf 8389533761) (lf 7379508363183486566428))) (node (node (node (lf 9887652997285959254020) (lf 9371810767442782191646) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16980123837) (lf 85222217662472) (lf 16980123837) (lf 16980123837)) (node (lf 16577847527) (lf 891820483728162884) (lf 16577847527) (lf 16577847527)) (lf 3228003)) (node (node (lf 999903581552459926) (lf 9372026947921477763116) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852103) (lf 1071964473856475204) (lf 48933703852103) (lf 48933703852103)) (lf 16175194287) (lf 1080958479508570156)) (node (node (lf 15906218155) (lf 9298059832039456702516) (lf 15906218155) (lf 15906218155)) (node (lf 65426915254295) (lf 127550328799240) (lf 65426915254295) (lf 65426915254295)) (lf 140204310192311) (lf 16912769148)) (node (node (lf 93696104730989123407757334) (lf 131954281152576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 828744800177422358) (lf 1827031) (lf 1827031)) (lf 3391773) (lf 8855301932278463594524))) (node (node (node (lf 98966516703364) (lf 9298122870339612098590) (lf 98966516703364) (lf 98966516703364)) (node (lf 4228243487) (lf 138004682096648) (lf 4228243487) (lf 4228243487)) (lf 16175145161) (lf 3252619)) (node (node (lf 99517413499013) (lf 7527136368864564609070) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125765) (lf 82464848576520) (lf 119310502125765) (lf 119310502125765)) (lf 7584194641) (lf 1080962877555081268)) (node (node (lf 1071961176664260774) (lf 9371954894725486215220) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777753) (lf 91264834125836) (lf 1777753) (lf 1777753)) (lf 134155989614776) (lf 1135030259721961539)) (node (node (lf 9076653868811560468630) (lf 123158724870216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 7969741127546529169444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 7527055295275178770462) (lf 1597587) (lf 1597587)) (node (lf 516139) (lf 9298167931624653324364) (lf 516139) (lf 516139)) (node (lf 7852630117) (lf 1098968476817162276) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 5972877333) (lf 7527136367765052981292) (lf 5972877333) (lf 5972877333)) (node (lf 680003) (lf 747687708499165220) (lf 680003) (lf 680003)) (lf 132507057873069) (lf 1008895937198424092)) (node (node (lf 3825524773) (lf 139649654702126) (lf 3825524773) (lf 3825524773)) (node (lf 130306960629957) (lf 747687700647411720) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517) (lf 1008911880586788928)) (node (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 738671708118220820) (lf 2056415) (lf 2056415)) (lf 1148555360443678942) (lf 7527046286976412385308))) (node (node (node (lf 4764852231) (lf 100066161770526) (lf 4764852231) (lf 4764852231)) (node (lf 1548349) (lf 9298167937122211463254) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 9003056034351061729318) (lf 7986815079) (lf 7986815079)) (lf 3490135)) (node (node (lf 1302683) (lf 123156845821996) (lf 1302683) (lf 1302683)) (node (lf 12027736542807803314182) (lf 1062940781927301158) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9298226494919463764140) (lf 1080950779504255006)) (node (node (lf 11745452171) (lf 9371765743541136310324) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 1098979471933243400) (lf 62128917192781) (lf 62128917192781)) (lf 16577880279) (lf 1008918477656555596)) (node (node (lf 9002857885867424759972) (lf 8265042170506912530496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353229) (lf 8707836061681529323540) (lf 16980353229) (lf 16980353229)) (lf 3187075) (lf 9371756723147742019612))) (node (node (node (lf 10134659219) (lf 8855337962174994251806) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 101165472088072) (lf 12684992669) (lf 12684992669)) (node (lf 16577781927) (lf 8560262135479863541828) (lf 16577781927) (lf 16577781927)) (lf 3309929)) (node (node (lf 1843359) (lf 98967723868206) (lf 1843359) (lf 1843359)) (node (lf 48933166964745) (lf 138004682096720) (lf 48933166964745) (lf 48933166964745)) (lf 17114718439) (lf 864786790463569966)) (node (node (lf 1062952877763674276) (lf 9298077846437966217268) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103367511432038939215151126) (lf 1098997064119549960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577896633) (lf 17046683715)) (node (node (lf 101717107859607) (lf 9298122889031309770816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826975) (lf 7969876227838769135638) (lf 1826975) (lf 1826975)) (lf 3522845) (lf 7896107269240841109532))) (node (node (node (lf 5838725143) (lf 9371954882630858309662) (lf 5838725143) (lf 5838725143)) (node (lf 17114341567) (lf 698140415546802196) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 3187075)) (node (node (lf 810742502000967812) (lf 8855301942174068244526) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1044953874296258756) (lf 747678904554258440) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16175194345) (lf 918834384642531382)) (node (node (lf 1581231) (lf 7527136373262611120182) (lf 1581231) (lf 1581231)) (node (lf 6510288969) (lf 118753162035212) (lf 6510288969) (lf 6510288969)) (lf 2089211) (lf 1144037463741677664)) (node (node (lf 3825655861) (lf 8265105225299742343240) (lf 3825655861) (lf 3825655861)) (node (lf 1876163) (lf 7231952429390097743908) (lf 1876163) (lf 1876163)) (lf 3424565) (lf 9371909845535072895004))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9372026939125384740892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362543157) (lf 9372026963314640552008) (lf 4362543157) (lf 4362543157)) (node (lf 1892515) (lf 8707691955289546227748) (lf 1892515) (lf 1892515)) (lf 3522871)) (node (node (lf 100615985488007) (lf 8264925065921484406828) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325167) (lf 1044920335634071572) (lf 17114325167) (lf 17114325167)) (lf 9224444023324234301610) (lf 3408255)) (node (node (lf 1368103) (lf 8855337970971087274030) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 1044916484389896200) (lf 1679563) (lf 1679563)) (lf 16443662547) (lf 1080963973643788342)) (node (node (lf 1974465) (lf 9298023804341949300790) (lf 1974465) (lf 1974465)) (node (lf 123159866687688) (lf 828752495148040206) (lf 123159866687688) (lf 123159866687688)) (lf 8389501021) (lf 1144046259834699888))) (node (node (node (lf 4630618117) (lf 9297942726354516951070) (lf 4630618117) (lf 4630618117)) (node (lf 1548467) (lf 123159664394326) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 8707908128071660404772) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 5972860937) (lf 9298023798844391161900) (lf 5972860937) (lf 5972860937)) (node (lf 97926681079912863791333380) (lf 972867689868099620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507057823949) (lf 1144003926019784732)) (node (node (lf 7046750217) (lf 9298167915131978907694) (lf 7046750217) (lf 7046750217)) (node (lf 1062970472097464516) (lf 1062939679260966920) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104664461493) (lf 1135012670153392192)) (node (node (lf 93091568025198314593337364) (lf 8855401025763917086774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1663131) (lf 6789149498030877360148) (lf 1663131) (lf 1663131)) (lf 8523849841) (lf 6715398554930970476572))) (node (node (node (lf 73733) (lf 7379562407478526738462) (lf 73733) (lf 73733)) (node (lf 4094074925) (lf 9298240000213807661152) (lf 4094074925) (lf 4094074925)) (node (lf 7986798663) (lf 1044936275599687736) (lf 7986798663) (lf 7986798663)) (lf 3318163)) (node (node (lf 10478164998020038606868) (lf 8855401020266358947884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503909063) (lf 972878684984377400) (lf 15503909063) (lf 15503909063)) (lf 13503584176538450182190) (lf 864785690951942188)) (node (node (lf 59926403915789) (lf 8265006135112823734324) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756680) (lf 1062957271447273480) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16577781975) (lf 14362001475)) (node (node (lf 1499191) (lf 7896125303430559924288) (lf 1499191) (lf 1499191)) (node (lf 6510338079) (lf 6789149499130388987926) (lf 6510338079) (lf 6510338079)) (lf 3514795) (lf 8855256896282189807644))) (node (node (node (lf 1220629) (lf 9298077834343338311710) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 16844980232) (lf 4362592311) (lf 4362592311)) (node (lf 7584161865) (lf 1044953867785797712) (lf 7584161865) (lf 7584161865)) (lf 3482023)) (node (node (lf 319523) (lf 7084369475098456277038) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 1071975468972752984) (lf 57730333745221) (lf 57730333745221)) (lf 1974385) (lf 1144009973803499566)) (node (node (lf 11142328850567594852390) (lf 138550545711156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116066455) (lf 81369229328396) (lf 135804116066455) (lf 135804116066455)) (lf 16443580601) (lf 1135024762163740739)) (node (node (lf 105015642742935) (lf 9298239982621621616704) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288977) (lf 1044917583902015510) (lf 6510288977) (lf 6510288977)) (lf 3522847) (lf 112160655638556)))) (node (node (node (node (lf 1335429) (lf 7895981169550786134046) (lf 1335429) (lf 1335429)) (node (lf 12416639157) (lf 131955086458956) (lf 12416639157) (lf 12416639157)) (node (lf 1990851) (lf 9002893903664964468772) (lf 1990851) (lf 1990851)) (lf 3473723)) (node (node (lf 963857191810515078) (lf 8855247897879028072492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047702584) (lf 972862741730230294) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68727060930605) (lf 819740898585133084)) (node (node (lf 127005875364007) (lf 8265060175009817395246) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 828744798566531080) (lf 1679437) (lf 1679437)) (lf 16309182643) (lf 918839888039215168)) (node (node (lf 3557187603) (lf 8265042165009354391606) (lf 3557187603) (lf 3557187603)) (node (lf 1827037) (lf 6789077440436839301140) (lf 1827037) (lf 1827037)) (lf 1139548161054703804) (lf 7379409283991684235292))) (node (node (node (lf 13221666949) (lf 7527082316872943042590) (lf 13221666949) (lf 13221666949)) (node (lf 1564843) (lf 131956428636256) (lf 1564843) (lf 1564843)) (node (lf 15906676901) (lf 8560118003799113007142) (lf 15906676901) (lf 15906676901)) (lf 3293511)) (node (node (lf 1261056275651919880) (lf 8855337969871575646252) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1026932878649893058) (lf 828753601303609382) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 139104127590605) (lf 819741998096760862)) (node (node (lf 7046897673) (lf 9372080992216517935150) (lf 7046897673) (lf 7046897673)) (node (lf 14899822790) (lf 972868784883023880) (lf 14899822790) (lf 14899822790)) (lf 13798732086116386390102) (lf 1144019866924638272)) (node (node (lf 134702322573461) (lf 9298167919530025418806) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 9076626827968315326484) (lf 8389402717) (lf 8389402717)) (lf 8523751489) (lf 9297942725255005323292))) (node (node (node (lf 24740957888523) (lf 8265006123018195828766) (lf 24740957888523) (lf 24740957888523)) (node (lf 8389107757) (lf 16844423176) (lf 8389107757) (lf 8389107757)) (node (lf 16577798375) (lf 9002983986652628320312) (lf 16577798375) (lf 16577798375)) (lf 3539297)) (node (node (lf 1302559) (lf 9298167914032467279916) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1130512371275055172) (lf 48933166964805) (lf 48933166964805)) (lf 16175194343) (lf 963864884029186092)) (node (node (lf 11068532865973856059404) (lf 109963242962996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1089988771729391762) (lf 1044943972181000200) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 140204310421687) (lf 16107462768)) (node (node (lf 93696104730989123407855654) (lf 9371864829330008408128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101321431) (lf 8560036930209727168534) (lf 15101321431) (lf 15101321431)) (lf 3424537) (lf 105563585773596))) (node (node (node (lf 85771907383428) (lf 139648580960286) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228309039) (lf 129752774836232) (lf 4228309039) (lf 4228309039)) (node (lf 15638257865) (lf 8707908156658962727000) (lf 15638257865) (lf 15638257865)) (lf 3309941)) (node (node (lf 1466531) (lf 8855256906177794457646) (lf 1466531) (lf 1466531)) (node (lf 48933703852041) (lf 1099009161364930670) (lf 48933703852041) (lf 48933703852041)) (lf 7584211025) (lf 12080144436)) (node (node (lf 12819226791) (lf 9371909858729212428340) (lf 12819226791) (lf 12819226791)) (node (lf 9076770979996205891734) (lf 90165322481676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135256306679992) (lf 1080987063388209219)) (node (node (lf 9076653869361651925142) (lf 8265060189303468556360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 8707908120375079010326) (lf 843877) (lf 843877)) (lf 3457325) (lf 9371864809538799108124)))) (node (node (node (node (lf 1597575) (lf 9371720695450234617886) (lf 1597575) (lf 1597575)) (node (lf 499763) (lf 9298122895628379537484) (lf 499763) (lf 499763)) (node (lf 7315726437) (lf 1044925280483409956) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 7896026205551422750854) (lf 8264961094718503436332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 565315) (lf 1098963531296833558) (lf 565315) (lf 565315)) (lf 110016824881924623630630956) (lf 10940022812)) (node (node (lf 1035923583015338118) (lf 117659421818926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 1044917583901540360) (lf 59928820162573) (lf 59928820162573)) (lf 13724936101522781798452) (lf 12885450816)) (node (node (lf 16308953267) (lf 8855355989767643299894) (lf 16308953267) (lf 16308953267)) (node (lf 1810587) (lf 8707538824106122330132) (lf 1810587) (lf 1810587)) (lf 2089087) (lf 8855148809891132719132))) (node (node (node (lf 2617319431) (lf 7084369466302363254814) (lf 2617319431) (lf 2617319431)) (node (lf 1400987) (lf 139654083887216) (lf 1400987) (lf 1400987)) (node (lf 9003074085041038983332) (lf 1062940778772955174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359063)) (node (node (lf 237595) (lf 8265060173910305767468) (lf 237595) (lf 237595)) (node (lf 1026932878448541828) (lf 137999850012710) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9298240007368016167084) (lf 10603749406)) (node (node (lf 3154485291) (lf 8264961099116549947444) (lf 3154485291) (lf 3154485291)) (node (lf 130856783528134) (lf 101160438923272) (lf 130856783528134) (lf 130856783528134)) (lf 13798732086115580952630) (lf 963880277192015907)) (node (node (lf 134702591025301) (lf 7527172407557188288576) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305037) (lf 891794095449096212) (lf 15101305037) (lf 15101305037)) (lf 8389402689) (lf 98966515908636))) (node (node (node (lf 25840603750407) (lf 109961766567966) (lf 25840603750407) (lf 25840603750407)) (node (lf 12685058221) (lf 90170355646472) (lf 12685058221) (lf 12685058221)) (node (lf 16040911047) (lf 8560181070686570725444) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 1302685) (lf 9372080991117006307372) (lf 1302685) (lf 1302685)) (node (lf 57729796874311) (lf 138001997496390) (lf 57729796874311) (lf 57729796874311)) (lf 17114718443) (lf 1135001675037114412)) (node (node (lf 12684992677) (lf 112162266251316) (lf 12684992677) (lf 12684992677)) (node (lf 65426780905495) (lf 129749620490248) (lf 65426780905495) (lf 65426780905495)) (lf 9372058511608756486326) (lf 16912449603)) (node (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587351) (lf 7969822184643240591382) (lf 17114587351) (lf 17114587351)) (lf 3440925) (lf 9298023790048298139676))) (node (node (node (lf 1237015) (lf 9371909846634584522782) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 134150821412872) (lf 8523341871) (lf 8523341871)) (lf 1080992019110461640) (lf 3277175)) (node (node (lf 125906229502117) (lf 105564793733166) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 5368807432) (lf 128106595147973) (lf 128106595147973)) (lf 7584161873) (lf 1144013272338382900)) (node (node (lf 12953444525) (lf 9298239976024551850036) (lf 12953444525) (lf 12953444525)) (node (lf 53332287348809) (lf 1062940778772611084) (lf 53332287348809) (lf 53332287348809)) (lf 1024123) (lf 1135030264486920288)) (node (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 8560036937906308562980) (lf 1892581) (lf 1892581)) (lf 3457327) (lf 139648446742556)))) (node (node (node (node (lf 7158066364012550996100) (lf 95668115193886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1007679) (lf 9371954907919625748556) (lf 1007679) (lf 1007679)) (node (lf 7315693637) (lf 1107975676206120996) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 3825393673) (lf 105564659515436) (lf 3825393673) (lf 3825393673)) (node (lf 1614019) (lf 828752495148040219) (lf 1614019) (lf 1614019)) (lf 139104127639757) (lf 1008892084880957468)) (node (node (lf 2617548809) (lf 8265105211006091182126) (lf 2617548809) (lf 2617548809)) (node (lf 1062970472097464516) (lf 828752495148040200) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104664576181) (lf 1008911876090257472)) (node (node (lf 64324987412517) (lf 131953610063926) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826971) (lf 7969732111551181389844) (lf 1826971) (lf 1826971)) (lf 1148555360443678910) (lf 94568469331996))) (node (node (node (lf 4764917767) (lf 8264961087021922041886) (lf 4764917767) (lf 4764917767)) (node (lf 4362575925) (lf 9371954913417183887446) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 882806687403638840) (lf 7047274567) (lf 7047274567)) (lf 3539287)) (node (node (lf 1269907) (lf 131952938975276) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 1130533259983028262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9298240007367613317292) (lf 1134996726899245086)) (node (node (lf 15772016811) (lf 7379562419573154644020) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192777) (lf 891820483057057800) (lf 62128917192777) (lf 62128917192777)) (lf 16577880247) (lf 1080976071694614604)) (node (node (lf 9002857885867424759956) (lf 8855337980866691924032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832738461) (lf 6789140491931134230550) (lf 14832738461) (lf 14832738461)) (lf 3195139) (lf 7084369465202851627036))) (node (node (node (lf 12013707411) (lf 9371846796239801221150) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 107762541953032) (lf 16980091053) (lf 16980091053)) (node (lf 15503777959) (lf 8707836088069808390212) (lf 15503777959) (lf 15503777959)) (lf 3195245)) (node (node (lf 1581213) (lf 8264952088618760306734) (lf 1581213) (lf 1581213)) (node (lf 57729259986953) (lf 138005084799056) (lf 57729259986953) (lf 57729259986953)) (lf 140203773452463) (lf 878307492130979886)) (node (node (lf 1433647) (lf 9371864822732938641460) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 1062977062656868360) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577798361) (lf 17047249022)) (node (node (lf 135802102669479) (lf 9371909865326282195008) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587295) (lf 8707745990788493377558) (lf 17114587295) (lf 17114587295)) (lf 3359007) (lf 8265042150715703230492))) (node (node (node (lf 5838921751) (lf 9298239963929923944478) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 747682760227078164) (lf 12819292335) (lf 12819292335)) (lf 15906726091) (lf 3219847)) (node (node (lf 1026919682631049378) (lf 9298023799943902789678) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118760746303684) (lf 882786895388639240) (lf 118760746303684) (lf 118760746303684)) (lf 16175177961) (lf 12214362166)) (node (node (lf 1974447) (lf 105565330604086) (lf 1974447) (lf 1974447)) (node (lf 123709622509769) (lf 127550328799244) (lf 123709622509769) (lf 123709622509769)) (lf 2056435) (lf 1135039058432458864)) (node (node (lf 4362543159) (lf 9298122893429356281928) (lf 4362543159) (lf 4362543159)) (node (lf 1876131) (lf 7305739405685070168100) (lf 1876131) (lf 1876131)) (lf 3473717) (lf 8855446047466539712540))))) (node (node (node (node (node (lf 1106053) (lf 9372080982320913285148) (lf 1106053) (lf 1106053)) (node (lf 466997) (lf 9372081006510169096264) (lf 466997) (lf 466997)) (node (lf 1990891) (lf 9002839860469435924516) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 118209782210711) (lf 9297942734051098345516) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 1062934734143586324) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 3309953)) (node (node (lf 3691372583) (lf 9298059828740921819182) (lf 3691372583) (lf 3691372583)) (node (lf 15772262603) (lf 1062930883167813640) (lf 15772262603) (lf 15772262603)) (lf 16443662515) (lf 1135007172595253302)) (node (node (lf 131954281660588) (lf 9371810780636921724982) (lf 131954281660588) (lf 131954281660588)) (node (lf 1007709) (lf 90165322481678) (lf 1007709) (lf 1007709)) (lf 139104664527069) (lf 1144052854756982908))) (node (node (node (lf 4630683653) (lf 9371729702649489375262) (lf 4630683653) (lf 4630683653)) (node (lf 1548459) (lf 131955757547606) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 9003056033251550101540) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 5973155861) (lf 9371810775139363586092) (lf 5973155861) (lf 5973155861)) (node (lf 11953940559313576148996) (lf 1044925283906158628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057823917) (lf 1144000075715338268)) (node (node (lf 3825508361) (lf 9371954891426951331886) (lf 3825508361) (lf 3825508361)) (node (lf 129757137707204) (lf 1098968476816801800) (lf 129757137707204) (lf 129757137707204)) (lf 1135041812513980596) (lf 1135012667535679552)) (node (node (lf 93091568025198314593222676) (lf 9298122883533751631926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956932425629850) (lf 7969741118750436147220) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523849825) (lf 95667980976156))) (node (node (node (lf 598025) (lf 7527136360068471586846) (lf 598025) (lf 598025)) (node (lf 4094074909) (lf 9372026976508780085344) (lf 4094074909) (lf 4094074909)) (node (lf 7986798631) (lf 1062950674377605176) (lf 7986798631) (lf 7986798631)) (lf 3375457)) (node (node (lf 10478164998020038606860) (lf 9298122878036193493036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8486466154191170060422) (lf 1044936279022436408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735787) (lf 878307491996762156)) (node (node (lf 11068316684945203691532) (lf 8855301945472603127860) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 1098986069003108360) (lf 1728595) (lf 1728595)) (lf 16577781943) (lf 15033720928)) (node (node (lf 31339772796967) (lf 8265060184905422045248) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604055) (lf 7231871356900223533078) (lf 8523604055) (lf 8523604055)) (lf 3547567) (lf 9297978754052024352796))) (node (node (node (lf 3557007381) (lf 123155906297886) (lf 3557007381) (lf 3557007381)) (node (lf 4362592303) (lf 118757658394632) (lf 4362592303) (lf 4362592303)) (node (lf 13282160193960349040712) (lf 1062968266563715152) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178869)) (node (node (lf 1351843) (lf 100067235512366) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 1062977065811017832) (lf 48933166948361) (lf 48933166948361)) (lf 62129856946281) (lf 864790095440904244)) (node (node (lf 11142328850567594852366) (lf 139650057355316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 747680004065902604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443449529) (lf 1144031961552699459)) (node (node (lf 135801968320663) (lf 9372026958916594040896) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738600517712) (lf 1062931982679932950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457321) (lf 8265060165114212745244)))) (node (node (node (node (lf 1597573) (lf 8264916051025648255006) (lf 1597573) (lf 1597573)) (node (lf 12953526455) (lf 138552156323916) (lf 12953526455) (lf 12953526455)) (node (lf 1990819) (lf 891802891542118436) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 963870386419851410) (lf 9297969755648862617644) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581247) (lf 1044920335768289302) (lf 1581247) (lf 1581247)) (lf 62129722466349) (lf 864780749122306076)) (node (node (lf 127005875298439) (lf 8855355985369596788782) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 891795194289242120) (lf 59928820162629) (lf 59928820162629)) (lf 9224480056519836713138) (lf 918839882200670272)) (node (node (lf 7717953587) (lf 8855337975369133785142) (lf 7717953587) (lf 7717953587)) (node (lf 1810643) (lf 7231799298206673846292) (lf 1810643) (lf 1810643)) (lf 1139548161054572732) (lf 86871887822876))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (node (lf 1564827) (lf 138553498501216) (lf 1564827) (lf 1564827)) (node (lf 16443547845) (lf 8707691956389057855526) (lf 16443547845) (lf 16443547845)) (lf 3178833)) (node (node (lf 1261056277933637652) (lf 9298059827641410191404) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 918844288368394372) (lf 1130504672680280102) (lf 918844288368394372) (lf 918844288368394372)) (lf 139104127590573) (lf 864777994370547742)) (node (node (lf 1333122668064718884) (lf 7084369478396991160372) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 15973564614) (lf 1044926379994693640) (lf 15973564614) (lf 15973564614)) (lf 13798732086116386390070) (lf 1144021520621748288)) (node (node (lf 103916265447573) (lf 9371954895824997842998) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510321693) (lf 7305793440084505690132) (lf 6510321693) (lf 6510321693)) (lf 8523620417) (lf 9371729701549977747484))) (node (node (node (lf 24740957888517) (lf 8855301933377975222302) (lf 24740957888517) (lf 24740957888517)) (node (lf 8389107741) (lf 10401988616) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 9076770962947600744504) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 10551816850382935736334) (lf 9371954890327439704108) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259987013) (lf 138001863278660) (lf 57729259987013) (lf 57729259987013)) (lf 17114734831) (lf 1008900885470511148)) (node (node (lf 11068532865973856010252) (lf 7896107282434980642868) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761367) (lf 1098987168514752520) (lf 1761367) (lf 1761367)) (lf 140204310323415) (lf 16107044931)) (node (node (lf 93696104730989123407855638) (lf 117660629778496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 8707610882799672016918) (lf 1843423) (lf 1843423)) (lf 3490073) (lf 7896071240443822080028))) (node (node (node (lf 98966516703378) (lf 8265105202209998159902) (lf 98966516703378) (lf 98966516703378)) (node (lf 4228309023) (lf 138004547862536) (lf 4228309023) (lf 4228309023)) (lf 16175145189) (lf 3162487)) (node (node (lf 1351717) (lf 9297978763947629002798) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1108016360619688046) (lf 57729796874249) (lf 57729796874249)) (lf 7584194665) (lf 963869282075697204)) (node (node (lf 16040452263) (lf 8855446060660679245876) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 1062939679260966924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135256306548920) (lf 1080987068958376032)) (node (node (lf 9076626847213796245654) (lf 9298077857433082495048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942181) (lf 6789149506826970382372) (lf 942181) (lf 942181)) (lf 3506477) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 6715398556030482104350) (lf 1204363) (lf 1204363)) (node (lf 499755) (lf 9371909871923351961676) (lf 499755) (lf 499755)) (node (lf 7852597349) (lf 1062939679261327396) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 1543675913) (lf 8855256905078282829868) (lf 1543675913) (lf 1543675913)) (node (lf 581699) (lf 1107970730551590934) (lf 581699) (lf 581699)) (lf 139104396091627) (lf 10469531676)) (node (node (lf 1035927981061849222) (lf 131953073193006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 1062931982679457800) (lf 59928551661581) (lf 59928551661581)) (lf 1675403390463279156) (lf 963875879145463872)) (node (node (lf 16308920467) (lf 9298077847537477845046) (lf 16308920467) (lf 16308920467)) (node (lf 1827027) (lf 6125057704176870785044) (lf 1827027) (lf 1827027)) (lf 8523800687) (lf 9297870667660967264284))) (node (node (node (lf 4764803079) (lf 7379517371482252951582) (lf 4764803079) (lf 4764803079)) (node (lf 2056347) (lf 139654889193596) (lf 2056347) (lf 2056347)) (node (lf 1892455) (lf 8560262118987189125158) (lf 1892455) (lf 1892455)) (lf 3408215)) (node (node (lf 253979) (lf 9371864818334892130348) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 972868789379727398) (lf 1630279) (lf 1630279)) (lf 8855504637150434525356) (lf 963857187447791646)) (node (node (lf 11611234443) (lf 8855256909476329340980) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 1044936275599491080) (lf 53331750395977) (lf 53331750395977)) (lf 113039213249465437307715638) (lf 13690830915)) (node (node (lf 103915996881045) (lf 109964048269376) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 972858889278717972) (lf 16980386013) (lf 16980386013)) (lf 7584096321) (lf 8855247889082935050268))) (node (node (node (lf 1215997189164187654) (lf 7896107270340352737310) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12685058205) (lf 91269867290632) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 972885277557784644) (lf 16040911015) (lf 16040911015)) (lf 3211625)) (node (node (lf 12953313437) (lf 7084360467899201519662) (lf 12953313437) (lf 12953313437)) (node (lf 44535120453641) (lf 138004279394384) (lf 44535120453641) (lf 44535120453641)) (lf 140203773485231) (lf 1144008874291871788)) (node (node (lf 15906218149) (lf 8265060178308352278580) (lf 15906218149) (lf 15906218149)) (node (lf 103367511432038939215151174) (lf 1044953867785797640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577896681) (lf 16913031292)) (node (node (lf 101717107957911) (lf 139650862661696) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038111) (lf 8560117995003019984918) (lf 14967038111) (lf 14967038111)) (lf 3473693) (lf 9371810766343270563868))) (node (node (node (lf 2080563219) (lf 8855446048566051340318) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 135250333057032) (lf 8523341855) (lf 8523341855)) (lf 1925227) (lf 3309943)) (node (node (lf 125905692565637) (lf 7896071250339426730030) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 129749619933192) (lf 128107668906183) (lf 128107668906183)) (lf 132507192107241) (lf 1144013269854871604)) (node (node (lf 1433773) (lf 9372026952319524274228) (lf 1433773) (lf 1433773)) (node (lf 6510288983) (lf 1062950674377408524) (lf 6510288983) (lf 6510288983)) (lf 1040507) (lf 1144037461594194016)) (node (node (lf 35737953558581) (lf 138551887888456) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 8707610890496253411364) (lf 1925349) (lf 1925349)) (lf 3375413) (lf 8855401011470265925660)))) (node (node (node (node (lf 1089541) (lf 7895990176750040891422) (lf 1089541) (lf 1089541)) (node (lf 417835) (lf 9298239989218691383372) (lf 417835) (lf 417835)) (node (lf 7852564549) (lf 8560262117887677497380) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 5972877321) (lf 7896071249239915102252) (lf 5972877321) (lf 5972877321)) (node (lf 1630403) (lf 828752501791981604) (lf 1630403) (lf 1630403)) (lf 139104127639725) (lf 1080953531236483100)) (node (node (lf 7046750245) (lf 9298122879135705120814) (lf 7046750245) (lf 7046750245)) (node (lf 120960038027460) (lf 90165322481672) (lf 120960038027460) (lf 120960038027460)) (lf 16980549861) (lf 1080969474624847936)) (node (node (lf 64324987297813) (lf 138550679928886) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 8560027921910960783380) (lf 1728715) (lf 1728715)) (lf 1148555360443547838) (lf 8264916049926136627228))) (node (node (node (lf 11208417415) (lf 8855256897381701435422) (lf 11208417415) (lf 11208417415)) (node (lf 4362575917) (lf 9298239994716249522262) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 8707746009480191049784) (lf 7047274535) (lf 7047274535)) (lf 3359067)) (node (node (lf 1269899) (lf 138550008840236) (lf 1269899) (lf 1269899)) (node (lf 14430052551) (lf 1071947981182058534) (lf 14430052551) (lf 14430052551)) (lf 1957999) (lf 1134993975838007326)) (node (node (lf 8633859947400709554314) (lf 7527136372163099492404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791060552) (lf 107757508788232) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17114783975) (lf 1135019267223158860)) (node (node (lf 9002839869819446395028) (lf 9298059838636526469184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353181) (lf 738672807629848598) (lf 16980353181) (lf 16980353181)) (lf 3227907) (lf 7527091322972686172188))) (node (node (node (lf 14161191059) (lf 112160789856286) (lf 14161191059) (lf 14161191059)) (node (lf 16980091037) (lf 138001863180296) (lf 16980091037) (lf 16980091037)) (node (lf 9076870068535266164902) (lf 972886377069412422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244399)) (node (node (lf 1843357) (lf 8855247898978539700270) (lf 1843357) (lf 1843357)) (node (lf 48933703852101) (lf 138005219033168) (lf 48933703852101) (lf 48933703852101)) (lf 16040911023) (lf 963865983540813870)) (node (node (lf 25841409253391) (lf 117659824472116) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038389123694614) (lf 1099005860212703240) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577798329) (lf 1008923970718318659)) (node (node (lf 135802102669463) (lf 8855446067257749012544) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 7969885235038023893014) (lf 1843297) (lf 1843297)) (lf 3408159) (lf 8855337961075482624028))) (node (node (node (lf 47832447049751) (lf 9372026940224896368670) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 828747553519894548) (lf 12819292319) (lf 12819292319)) (lf 15906726059) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 9371810776238875213870) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127556839325892) (lf 891794094777597960) (lf 127556839325892) (lf 127556839325892)) (lf 132507124990184) (lf 963870386754863158)) (node (node (lf 1581229) (lf 7896071254737473241142) (lf 1581229) (lf 1581229)) (node (lf 15101272279) (lf 129749620490252) (lf 15101272279) (lf 15101272279)) (lf 2056427) (lf 1135039055815114819)) (node (node (lf 4362543159) (lf 9298167929425630068808) (lf 4362543159) (lf 4362543159)) (node (lf 1925351) (lf 828752496758816804) (lf 1925351) (lf 1925351)) (lf 3506485) (lf 9298167905236374257692))))) (node (node (node (node (node (lf 1138821) (lf 7379472335485979164702) (lf 1138821) (lf 1138821)) (node (lf 532537) (lf 117661435084876) (lf 532537) (lf 532537)) (node (lf 1925315) (lf 882795692287361060) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 118209782145159) (lf 7084360466799689891884) (lf 118209782145159) (lf 118209782145159)) (node (lf 9371810785588483047582) (lf 828747553654112278) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 68726792478765) (lf 711654507528044572)) (node (node (lf 6912598055) (lf 9371846805035894243374) (lf 6912598055) (lf 6912598055)) (node (lf 1925323) (lf 738672804676943880) (lf 1925323) (lf 1925323)) (lf 16577880275) (lf 1135007169977540662)) (node (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 1007711) (lf 1062939679260966926) (lf 1007711) (lf 1007711)) (lf 139104664527037) (lf 1144052852273938499))) (node (node (node (lf 4630814725) (lf 7084360459103108497438) (lf 4630814725) (lf 4630814725)) (node (lf 1548443) (lf 138552827412566) (lf 1548443) (lf 1548443)) (node (lf 16443613413) (lf 828753596270444582) (lf 16443613413) (lf 16443613413)) (lf 3211591)) (node (node (lf 5973155849) (lf 109962706092076) (lf 5973155849) (lf 5973155849)) (node (lf 125907840344261) (lf 1062939682415673380) (lf 125907840344261) (lf 125907840344261)) (lf 139104396091597) (lf 774706001822973982)) (node (node (lf 7046897701) (lf 9298239972726016966702) (lf 7046897701) (lf 7046897701)) (node (lf 16040681671) (lf 828753594659684360) (lf 16040681671) (lf 16040681671)) (lf 2023543) (lf 1135014321366990912)) (node (node (lf 101716973740181) (lf 9371909859828724056118) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 8560036929110215540756) (lf 1810525) (lf 1810525)) (lf 8523849793) (lf 8264925057125391384604))) (node (node (node (lf 1006739467) (lf 105563719991326) (lf 1006739467) (lf 1006739467)) (node (lf 8389107765) (lf 9372081019704308629600) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 1098979471933440056) (lf 6912794663) (lf 6912794663)) (lf 3408225)) (node (node (lf 12684861589) (lf 9371909854331165917228) (lf 12684861589) (lf 12684861589)) (node (lf 1646665) (lf 1062950677531951160) (lf 1646665) (lf 1646665)) (lf 16175194347) (lf 918828892922937388)) (node (node (lf 11068532865973856059428) (lf 9298023803242437673012) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309215443) (lf 108857020432392) (lf 16309215443) (lf 16309215443)) (lf 16577650871) (lf 15033172035)) (node (node (lf 65424633159703) (lf 8855355995265201438784) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 747680006884605974) (lf 6376054815) (lf 6376054815)) (lf 3195149) (lf 9371765730346996776988))) (node (node (node (lf 99516339626117) (lf 131951999451166) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592287) (lf 127553751547912) (lf 4362592287) (lf 4362592287)) (node (lf 16175145191) (lf 1098997064119550032) (lf 16175145191) (lf 16175145191)) (lf 3195253)) (node (node (lf 1368227) (lf 7896026214343152943150) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 1130533264412213352) (lf 57729259970569) (lf 57729259970569)) (lf 7584211053) (lf 878307492533633076)) (node (node (lf 11745452199) (lf 8855401024664405458996) (lf 11745452199) (lf 11745452199)) (node (lf 8191327264458147414166) (lf 972859988789870604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 15638143161) (lf 1080987063388209187)) (node (node (lf 7010591510958326464662) (lf 9372081002112122585152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305049) (lf 1071939182068891670) (lf 15101305049) (lf 15101305049)) (lf 3375405) (lf 8855355975473992138780)))) (node (node (node (node (lf 1204359) (lf 8855211861385427648542) (lf 1204359) (lf 1204359)) (node (lf 12953526453) (lf 139651667968076) (lf 12953526453) (lf 12953526453)) (node (lf 8929278100447367282850) (lf 8707755005684329529380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 963870385950048390) (lf 9371756731943835041836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581245) (lf 1130533258909286422) (lf 1581245) (lf 1581245)) (lf 68726792429613) (lf 864776894858919964)) (node (node (lf 819750800901554310) (lf 9298077843139431333934) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 82468740972552) (lf 44535388872717) (lf 44535388872717)) (lf 2007157) (lf 918841539252813888)) (node (node (lf 12282405043) (lf 9298059833138968330294) (lf 12282405043) (lf 12282405043)) (node (lf 1810635) (lf 675621313334919188) (lf 1810635) (lf 1810635)) (lf 1139548160517701820) (lf 7895918118056491204636))) (node (node (node (lf 1006706695) (lf 9297969747952281223198) (lf 1006706695) (lf 1006706695)) (node (lf 1466539) (lf 139653010145376) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 8781478932684030279718) (lf 16443547813) (lf 16443547813)) (lf 3244369)) (node (node (lf 1261056277933637640) (lf 9371846803936382615596) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8412634141899923931268) (lf 1130511269750145062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104127393965) (lf 918821190502998046)) (node (node (lf 1333122668064702472) (lf 7527091336166825705524) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 15973728458) (lf 1062940778772611080) (lf 15973728458) (lf 15973728458)) (lf 13798732086116386258998) (lf 918844280247222339)) (node (node (lf 101716973625493) (lf 9298239977124063477814) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241755165) (lf 882786896194338836) (lf 6241755165) (lf 6241755165)) (lf 8389533793) (lf 7084360458003596869660))) (node (node (node (lf 42334217805837) (lf 9298023791147809767454) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953559221) (lf 85222083428360) (lf 12953559221) (lf 12953559221)) (node (lf 15638257831) (lf 8707908139066776682552) (lf 15638257831) (lf 15638257831)) (lf 3195235)) (node (node (lf 10551960982613777399830) (lf 9298239971626505338924) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 1130531062973005892) (lf 40136939708425) (lf 40136939708425)) (lf 140203907735727) (lf 1008913530458210348)) (node (node (lf 11611234469) (lf 8265042163909842763828) (lf 11611234469) (lf 11611234469)) (node (lf 65426915254343) (lf 118753162035208) (lf 65426915254343) (lf 65426915254343)) (lf 140204310323383) (lf 16107724912)) (node (node (lf 93696104703966975552176150) (lf 123158187999296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 17114603743) (lf 9076545764274534137878) (lf 17114603743) (lf 17114603743)) (lf 3375389) (lf 8265006121918684200988))) (node (node (node (lf 98966046916740) (lf 8855401012569777553438) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341879) (lf 130852286480392) (lf 8523341879) (lf 8523341879)) (lf 15638241481) (lf 3211639)) (node (node (lf 3557138469) (lf 9371765740242601426990) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745161) (lf 81365202731016) (lf 57730333745161) (lf 57730333745161)) (lf 62129722695761) (lf 1008905283517022260)) (node (node (lf 16040583343) (lf 9298167918430513791028) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 828753594659684364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135255501242552) (lf 1135030262339436640)) (node (node (lf 9076653869361651826838) (lf 117661166649416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 747687703466000420) (lf 942183) (lf 942183)) (lf 3359023) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 7084333437505344225310) (lf 1335443) (lf 1335443)) (node (lf 516147) (lf 8855446073854818779212) (lf 516147) (lf 516147)) (node (lf 7047258181) (lf 1071946878650286116) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 3825393685) (lf 7379562415175108132908) (lf 3825393685) (lf 3825393685)) (node (lf 614467) (lf 747687700647411739) (lf 614467) (lf 614467)) (lf 132507057873101) (lf 963856087936163868)) (node (node (lf 8486322024707295297670) (lf 138550143057966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 1107967979624251400) (lf 130305886871749) (lf 130305886871749)) (lf 16980549875) (lf 1008911876090232867)) (node (node (lf 8929043885775664726162) (lf 117659958689846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827019) (lf 6789140490831622602772) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718) (lf 9371657643955939688476))) (node (node (node (lf 1543626759) (lf 7527091324072197799966) (lf 1543626759) (lf 1543626759)) (node (lf 9224227824150015983770) (lf 8855446079352376918102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449944167) (lf 8707908129171172032550) (lf 7449944167) (lf 7449944167)) (lf 3424599)) (node (node (lf 1286299) (lf 117659287601196) (lf 1286299) (lf 1286299)) (node (lf 56630687899719) (lf 1044926383417786406) (lf 56630687899719) (lf 56630687899719)) (lf 9298240007368015970476) (lf 1008893184392585246)) (node (node (lf 15772000427) (lf 9297978767246163886132) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418185) (lf 1062950674377408520) (lf 62127843418185) (lf 62127843418185)) (lf 17114783987) (lf 963882476215304259)) (node (node (lf 6936804533563976614036) (lf 7896107289032050409536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101304989) (lf 1044916484390387732) (lf 15101304989) (lf 15101304989)) (lf 1729451534465237088) (lf 9297969746852769595420))) (node (node (node (lf 1215997190170861574) (lf 8265042151815214858270) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16980091061) (lf 137999849668616) (lf 16980091061) (lf 16980091061)) (node (lf 16577781959) (lf 1044942872669454404) (lf 16577781959) (lf 16577781959)) (lf 3228009)) (node (node (lf 1581215) (lf 7527082325669036064814) (lf 1581215) (lf 1581215)) (node (lf 57730333745223) (lf 138004547862608) (lf 57730333745223) (lf 57730333745223)) (lf 16040943791) (lf 864786796906020910)) (node (node (lf 15906349229) (lf 8855355988668131672116) (lf 15906349229) (lf 15906349229)) (node (lf 103366625961301253300994070) (lf 1062968266563715080) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577896665) (lf 17046986878)) (node (node (lf 105015777091735) (lf 8855401031261475225664) (lf 105015777091735) (lf 105015777091735)) (node (lf 2089183) (lf 8707691947592964833302) (lf 2089183) (lf 2089183)) (lf 3490077) (lf 109961632350236))) (node (node (node (lf 3691241495) (lf 9298167906335885885470) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 16844980236) (lf 12953575607) (lf 12953575607)) (lf 7449976939) (lf 3449251)) (node (node (lf 125906229436549) (lf 8265006131814288850990) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906181) (lf 738671705165299720) (lf 128107668906181) (lf 128107668906181)) (lf 16175194349) (lf 864791188510081078)) (node (node (lf 16174669997) (lf 9372080995515052818484) (lf 16174669997) (lf 16174669997)) (node (lf 5973401673) (lf 972885277557686284) (lf 5973401673) (lf 5973401673)) (lf 2072827) (lf 1144037459110920259)) (node (node (lf 3825655861) (lf 139651399532616) (lf 3825655861) (lf 3825655861)) (node (lf 1990885) (lf 9002758795676143108132) (lf 1990885) (lf 1990885)) (lf 3391797) (lf 9298122869240100470812)))) (node (node (node (node (lf 1409359877) (lf 8264925058224903012382) (lf 1409359877) (lf 1409359877)) (node (lf 94905178124558540946620442) (lf 9372026965513663807564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15906709733) (lf 8707836070477622345764) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 5973155863) (lf 8265006130714777223212) (lf 5973155863) (lf 5973155863)) (node (lf 1663171) (lf 90170356006948) (lf 1663171) (lf 1663171)) (lf 130307900154029) (lf 1080949679992627228)) (node (node (lf 3825524745) (lf 9371909855430677545006) (lf 3825524745) (lf 3825524745)) (node (lf 129756131049668) (lf 972867685371379720) (lf 129756131049668) (lf 129756131049668)) (lf 16980549813) (lf 1080969471201927232)) (node (node (lf 93089501971846011145191444) (lf 139650191573046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728667) (lf 8707601874500905631764) (lf 1728667) (lf 1728667)) (lf 1148555359906676926) (lf 8855211860285916020764))) (node (node (node (lf 13355901063) (lf 9297978755151535980574) (lf 13355901063) (lf 13355901063)) (node (lf 4362575901) (lf 9372026971011221946454) (lf 4362575901) (lf 4362575901)) (node (lf 7986864231) (lf 9002893914660080746552) (lf 7986864231) (lf 7986864231)) (lf 3391835)) (node (node (lf 1286173) (lf 139649520484396) (lf 1286173) (lf 1286173)) (node (lf 15503794375) (lf 1130537658029604902) (lf 15503794375) (lf 15503794375)) (lf 69826572574767) (lf 1144001175226966046)) (node (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 1513271052884082760) (lf 972885277557686280) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 17114783959) (lf 1144026466477916236)) (node (node (lf 9002857884217955877012) (lf 9371846814931498893376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338135) (lf 8707601875600417259542) (lf 6510338135) (lf 6510338135)) (lf 3318163) (lf 7896026204447548293148))) (node (node (node (lf 12013723795) (lf 7896125284738862252062) (lf 12013723795) (lf 12013723795)) (node (lf 9298023808193998979228) (lf 108862053597192) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1908841) (lf 1044943972181082182) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 1843393) (lf 9297969756748374245422) (lf 1843393) (lf 1843393)) (node (lf 57729796874309) (lf 1044953871208480856) (lf 57729796874309) (lf 57729796874309)) (lf 17114718383) (lf 1008901984982138926)) (node (node (lf 61026049777679) (lf 123157382692916) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 1099009158747635720) (lf 119311441649815) (lf 119311441649815)) (lf 16577667257) (lf 1080981565829988419)) (node (node (lf 100617327796375) (lf 9298167925027583557696) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338129) (lf 8560181045397803286550) (lf 6510338129) (lf 6510338129)) (lf 3440927) (lf 9298059818845317169180))) (node (node (node (lf 100615985488019) (lf 9372080983420424912926) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325175) (lf 137998642053140) (lf 17114325175) (lf 17114325175)) (lf 16040943819) (lf 3359103)) (node (node (lf 1026919682161262724) (lf 109962840309806) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127557845983430) (lf 81369229328392) (lf 127557845983430) (lf 127557845983430)) (lf 7986913395) (lf 963877534855512118)) (node (node (lf 16174817453) (lf 8265006136212335362102) (lf 16174817453) (lf 16174817453)) (node (lf 14564384969) (lf 1062968266563715084) (lf 14564384969) (lf 14564384969)) (lf 2072701) (lf 1135039060579942512)) (node (node (lf 466999) (lf 9371954905720602493000) (lf 466999) (lf 466999)) (node (lf 1990887) (lf 7969822192339821985828) (lf 1990887) (lf 1990887)) (lf 3359031) (lf 9371954881531346681884))))))
set_option maxRecDepth 524288 in
private def p19472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19720ebcbfd02ce304c1678c0705ee02845cc416f8d02181410f41679826059c0b7803f177a2c740eb85670cc1075e58e803f07d505be60981670c9e30345508a9f163a19945f784470ace15742b18c11183630640eb834f09fe18ac32186750a6214ac0e185930b2a305c22484f901462e641488211034e06b4240816f02d208da240c4e1030a120423c81588cdf094c0df466b879a0fa2249c5810925199658e803d177a19842b3864f963a2ff41f5803d023e2fba2ebc41f08f213d425a416782ce2c72296c0e7190913062a381ec888316fc28a443f8a8e0daa158c29b05611066181832e87df16541f7441188ee175a1f6c4010806006a0eac1d5046d0fae6838bfc8573305c2208cd682cf304c0b383eb07da10443278c1b0832305415c8bfd0ace158c21f8c1118322fbc20e8033180e14b42268449181a305c67d834f0b2a1302296c4fb006611cc179852d1819130631584c10a55194e29b840e8833106460c85610ac633f20ebc03519f5059e6098167083e193c60d82b917fa159c2b18c11183213fc21f8bef01c6111427d81d7180e1994606844d0c470bcc23941d795422a7c149802106da19bc04e86230afe2ef432186530cd60fc428a8475033212cc0ab8151052208440ea81d7046d19960b3864f05722ff421f8bef183611140198563183213fc2b38c110a5b33ec1a7862b0c52190c33886750b9214c40e18105038e2ef45c280570196028c680443f8ace340c60842b98c9e306c20f811f17de039c227811509f6070c2398b85005e343467c8c17087e0bd42b08c0d18320a5415c859509fe18ac260852c8c9f156c2ae8cfc8a6b19ec32783f08a5f110c14a81ef06a618ac29a84c18c8619d221ac0e70229059e5508c15086a11340b38c1b0a5e2fbc222811f17fa158c60c84ff0b0219bc60382f3084611cc3328ce709f2041460b84c10b2a241a337c02106da14442dfc5bf0c45199627f829d058a0d3428885310cca19b633c866c8a5f33fc21a44c1889a05ec2394167889a0a74550855d17fa047c5f780e7022a044c67c85470a76059c162846f0a5e103a21acc15181a0a542608435089e11242258bef182e306c071811f08ee2ff42b38563182230641a7859509fe19ba260c035098230440538bfd0aba158c60d8c1919f613fc2c086270cf6199c28844c1806a0a542ad856718362ff4221811f17de039c0898cf902b6305c15c84770981198604e8c1085ef108c17b44c18c56190c33084e70981344623c84b49a13076c08a42f785360bda67fcd09182211346878cff17f9343e6848d0d814e3042685c5d10bb914ce09d82368a5f0c1c24143ef8a660fbc2974d099a12159c5fe4d09889a0a7417a82c506be341e04d8bbc85ef00ac17b4d05889e32b217bc2f70561340e2278cfe9a03325c5cc4cff995a02745de4cfd9822029c5fe4cfb852a110c1a782ba99f305b46544cf7800a003c0d9806e99eb0e5c18d4cf3880a13821b6c293083a0a921b5c36b072a0db2678c501085a103a30bc29b0c2d07be2218353057507b60f6822903dd33be01b8047000533b60048005011133ae002808a838314fc2a0808c837b070411181bc99d30f4415e8364990b0104642466f87e214ac327867b0cdd339e1eb84cd0b3132461418c90911b090411d823d111902461c8838b04fe1672046c091001e0232672c541195512ee181832a896f12ec1fa84b68bd7198c2f5410188620402671c059011533861f983f509c1337e2148c7e99bb31f411b8509032d045e22c811699b70a6c1d982b28c0319dc3004cd98022103a66bc295057119a632f866899ab00ac0354cd381ce11542074cd1879a0caa318c6430c611896312862c999f103c2bd85070749333601582b085470a4c15146258cf21892665c39307460c72281c57b0a053326149841705be0a8a281c5030749331e02c806a8b3f0f6c142859e998b15e41e985510b39330e05a826d00ee033a660c2790af214dc2ce4cbf8af209e42cf435986b232f62e085de997732ec4f089dd0b46277a65dccbb148a169c5214cbb8b5616c4523458f8772163a65cc3070afa0f5c269859f0456120a65bc5770b1a163c2808427081d01b6036800900e132d601582ac996715e429b859d072a14322e5c6770b9532c614185a0995f108c1554cad81ce076408a4cab84fe166a654c0e7089e044a653c18f03d13296015806e8b4315e42d04ca385360394016801a8b7f16fc33542af886200b41574049817a01220b5c16b02ce08da650c3b319270c0c18e45db9926176a64fc5790b3d32762bc811708aa11642d04c9b88b2045264cc05f0111325e02c8088992b16bc47d4c938d021912648c57907ae137c2cf4c8f81ce116c08b4c8d87660c72645c485028d322612b8c878aee163a30ec67b0c39321622d811499071914319c6810c6518e62e886468bd319f42f446378c9218e22e0c5c10c6d0c8e1dc8322990317e433b85d28baf0fc42eb861a8b3715e42cd4c7f88f212ca63ec0e901d608da326c2630c9931ee30785d18cfa174263cc60f0bef19f42fb4c77853e0a841d24c75848208fc3ef4c7381660ec4061464d8312073230bc42d056117162e286168b7316e432683f08be7198c2f945ef8d0217ba638c60d18df1a042ed467f8d0219fa2ebc6790c99170e2e185d698db02d41e18267019d) (ReplayFast.packedGroup 6 0x146c291840e829b0efc1e089da8293053410a8148806b0f4401a83329a1f315c5a882cf18bd343612e8480998b0ef46624d09847a3322683cb231846048c5fa4d058a7e0f4c2744d038a7e16320ebc53f03ad0c6e253831a99ff133c67f4d01879e33fe1418c9e88b311640884cfd84a2321a67dc133020a058a67bc5c7034133ce12582490fbd33c621580fc99df0ffc67945e782de179c0a34ce787ae32fa66bc42b01f533362a084e8999304cc0a54cc584ba321a252c4d1065d0c2628f848080930c240244499894a12642074cad84b632b265ac397064132c621482b0995f18042ef4cad876a323a64ec4550221326e161840e839704140e54c8f8952321a642c03f192d16460c481050b2217cc0b14c7b80ca030a60dc491100130660c4816e982f11242394c15885e03ea609caf516da04945ba4c11884a03ea311c4230c4530361e784e8803f007c172865a973310c45cc4b6b80522daa282c505032d301e1eb84e897fb10c401682b297df04f411b4bbd84fe13a25ccc02d05612e16015861696d7109458ec1af01fd2a862268472953f063c0f5498988b6044a19fc59f067d241e0c7827b03d521561c58368906b109407e4733886203fa192c43101f90c7e18f838f06491a0628b840e8197032c07045bb89fe0db429885bb0c4119f60c781b68cf711640894679849e06e233bc521056518963128cd68ceb0e6c1d1832a8ce70ff4258467187b20342333c3dd01c119961d983e88cc713c419f4661876a0d2a32fc52f0cd5196620984ef08c9189e01186268ca3194442a80771311194603d80791069193e1ec864d84fa0342324c22103e1190e0c781b88c8310a402a463f87b6034231ec3cf07d118be20f84f508e518ae22982c4868718941a14627861e332230cc395073a0caa305c16d08aa044a297c38b0a5d18261e684ba8c0f116c1624605889a0b12297c38f065500ee01d852e8c07039c64e45ff853633c20f7c29503dd030e05980c2819b02d406640c581660312060c0b3018117e60fa864c819f02d406745978aea165a03ac2e300e9179630c86028bc718642f145d98c3217622e6c6490b99172633185e48b8f19dc2fc45998cfa16622c7c67d0b1d1676340859c8b7b1a042ff45bb8cbe19ca2cfc6710c5d0fc632883f0871319041c4459d8c7a0e222ccc63f0711087e304821e8b23182c10f458f8c0e087a001c5bd0005101620284b282030394080458d8af2339a2c5c5770b1d162614d8cb48a570a6c657450d8af6143209ec0e90279144e2bc859889d315e42ce411381ce044a088c0e70221032605b80c881ff039407f40fb81ca03ea07ec0e501f9043e073810e855b0a6c15642b385360aca241c57d090512062bb858c887715dc2c5434b8aee1622162c29d0589065e075819685430a841a540f981ca03e2068c0b901a110562bb859085570a6c1554043807a010a0ebc3d703ad0fbe22b848086a700f468242bb84fe331215cc5790b3d0abe0208c8e854b0a6c15741e5845e08ac0f44167871e0cba08ac5ad12e9031e272846480eb0094152407188f212c202bc0dd00d90156181832080a313a4232404788a211e4207404381ce079464d4035873a0dba018c167163a04ac5fe8043006a00c46064043963a059c0958bfd153e2a840918bef0086010422d811500662ef404a8b99018e06b4036404382ce2c740918bef01ce04ac5fe8c0d052a10ec16d8043069a0aec31486710b9201445cc8047182202745de81d9007a325c08780cb170a056c02b4047963a059c0958bfd00a22e64606843b052a0b6c021834d057618ac32186750cb2189c33d86670abe306c023800f000a33dc0378c190332105427f851308ca168c2954047963a059c606843b052a0b6c021834d057618a433885c90c56190c33a8b8500e2056c02a804716d501c658e816702562ff40918bef0abe306c0738113021e11540e183ef182d014658e816702462fbc0958bfd0cca193c5de404382ce2c7460682db02462fbc073812b17fa010c0ec803d021e0ae431486710b92059c58e812317de00f4073812b17fa07640878b8502b60234065805680872c745de866102ce2c740918bef00ea2e14002800f177a19945cc8c0d05b610ec14a812b17fa2a8454f8cf71832105402182910abe306c0f786270c5619ec32185c70cb21194037806b00e2138c0d380bf02d606145b5813f008e01420e9c0e703b611640884075977a2c743308167163a048c5f78a9f154204ac5fe86651732303414a82db088e306c0f786270cf6010c22f83530b7601d417e802b00e2181408ac0e7022a044c0e9816a80e306b4063807080eb1ccc1c180d9170a2dac42a807519dd199604a8b1c888f039c22342a58526105c152465d98f60a2a32dc2930549193e01e8cad0c0b11541964117807a039c0f28116857305b415c45158876335a019c0e70a2900c6019803101ce2fba018c03300622fbc5de851583b23212223c4591a11075e26f8cb082cf2c7460984470ace30440b382c703ae0a741728c07084633340518b9889030a7401f83630589111e5fe81d7163a111c58e8bfd1826343c0eb4447807e341a1a7c4f908e50cc633d865a83af30340b38c1303ae159c1a741d7981a075c1a7816683af30340eb8b1c865b0cb41cb833087d7107428a434f98220b6458e42f78ce2)) (q (ReplayFast.packedGroup 6 0xea192c02d06490e7e1de8d0c873701043034101805a0402023c279197e011c2744359875e345a1a9c3af0cba345a1a8c3cf17790c6614080d0862f190418e42f780ee31b217ac0850c9d0bce1ac80ce84670cbc1c783e884630f1c03c80ce844f0f6c14284e8842f147c21d41ef899a0ae20eec3b10189076626c853d0a2507461e781cf8a7e144a0e2c02b19610676257858a82e3134c20741618506133c2cd415b8a7a194a063c2850c7d02f610e8263051607140b040bb862e0c641d2407583a2085c0e7405180b6141201dc02b056500de20980c68027004c66c403381120da2013c39b045a13a200fc20b01190076535801f006600ec54c8563017a009c019803b153208b41cd8037003a12f42d084fb044e0e4c24083f500a20e6c1c983e307d234fa028cab502362a8a01dc4fb044e0e4c0aa809300a2120401d4051883e055407d809309f6147c01dcccb096d00de019855d1532155455c802900a1007601984fb083e0e8c113839b0726007423c84491a6600dc54c8563090212c419582f3192500de224847909f6107c113823101ca2ae40aa8029001a03ec2598d27066606ea00ec033004e107c05e8abd15622b8c576811f157205540498ac9003a03ec5688d1903320b945758d2f09fe16fa019c033007602f45718027006e2aa4092809d15222b2201dc44f0c1605b4009803d1a56044201bc41f089e2ae40aa800501f633e421a820b15c6029c5644033873612f45634027883e08c41cf802701ce1bfc2278a4d058e00cc2ae83530ac629d4528850d006e00ec0e1852d086a044452f80131a6e056c22181ef081e29bc31484750b2a0bdc261403b8066157453a80270ac629cc27f835314a21bfc1638075008234dc52f8a6f0b2a00ea019c0270066294401e807599f234e2019c0bd14b2027c5324027817a29940138a511a6a009c5288a55017a299427d8233073608b4118839f01762a642ae836903e229d422281c706a2268c01986fd1a6e29bc2d089a7097e05c447340338aba29d400e802b14b600cc0ee402794aa01d40138a99017700a455c4027817a02ec05c855d16d629d45298445033a070c0ec8a5b1a4600cc013800501160d340eec5630b7629ca0ecc0bb016e00ac1058068833b0e6c1cf80b9192e023401f836480eb13ec113839b045a0e4c1188a4f00ea024c54c8a530aba158c0df8a73033a2584274848112ca168c4b14093805a2ae203aca4f017a299452d80750ac6029452c40758066293c012829314aa038c27d841f14e610741b6861b0c4219a4028855d14ea111427f83eb0a2216e40ce857f08ea2aac5294051844e08c454c81bb02aa3042019c0bd14ca0b1c1658aa114bd007e53580bd017602e4028807501da10ac55c815500523464002801d01f6066400f80331a36299c5328a4f14e6105c171865b0c4219a404c83eb14a213fc0ee8a74806700cc04980a31505024e09180a314f500ce56f81231569007e53580750856055407d819900a2346405e8ab9005a00a40028033088e024c0ec8a8d151229e45458a951526105c00f84ff0881076604e80951501024e5328a4f0132294203ac3a307362a945538a84806702ec1cd839f017200f402181d900660d94049405180a201d455b8cf080eb29646a08a6680a32a7405e80ed157200a4002860b05ea346c5278a6f14ce299420b8075086e0b8c30e865500a10bd617a8adf014e2b1217ac12b14fa028c56140bd844e08c405e82f508562ae40aa802901f606ec2b08ca3153b2a745338a5502422962651c3a305ea2ae4002839b15090bd605e83a307362a646518a591a820bd45334ca3817a2a641d1839b19460bd46784ca3817a2a641d1839b156e0bd637f82f506552a6654c8a5314aa046452c40bd8ace02f40028ab9154f0e8c1cd8aa715492ac655e811b15510fd6018811b156102f605d8227072602f41fa8d4302aa328c68c8ccb1a76347a6a1c567154a182c69c4ac787460cba1fac3f307ea10a420f842b19962a94089817b02ea2b1a552caa51a8a299a2a8c55103e116fe2df83ea955705542594a9d9a86351a54cca9d024a047c54c4a9d9556046c54e4cf1958a04a454e4ab7825633c2552cd49156e046c5524d49824604a454c4d47958a048c5554d4594aa04745294d438256047c55b4d41824e04ac5294cf194ce049455246ff89f6113c69946fd817602f437e86ff00352b9627d841f09692a8627d841f15412b8603581be958f089c1c984b7096a109c2404ab982aa33c20eec1dd01112a16305832e94d72a145354aa780820caa542ca8507460e6c19783a3073605b44c4832a950b2ae408f8ae502362b1c5538b6b150a159c5704d3f852232ea572cab902462b924c4c041131134f6307828a9a7713dc69cc3a307360cba69bc011002611246934d358132293a695c47908aa08b4118841f1a56334c29d81ea9a67107c2394d31853a0ca2697cad115920db468c8aea95230d4c5484d2d8a2e1432695c0e71a4d34a62a381ea9a4f107c118839f08f2103c2b1855d0a19349628b84809a4702ec05b806a87db02ec05e83ec9a430ff425c4d1f890212da68ec95300ca1f8a570c0a315c1346e52d802d14a534660d880fa9a2f013c0624d1584ba0ef46868c870a2e146a689c6010c2111fe2be847f0749148e1d68c7a8a37128424a840e8667) (ReplayFast.packedGroup 6 0x9bc2ba8d6d02661a0c2ee85f0996729143fd887512da290c13a83c91ab2173c6378231019e348c65945f18be2165c6b781629b1709cc2ba85cf0ba2040c0b74d89831235b266ec007001204f466e4a67883e109c2b5463f816e299a07bc0f70c7d299e1de8a66952709b45494d87883e31fa603c279180d2b160cb823683c30a1405b857904ba2b120cbc1e1032d36162768b5296c72bcc5bc80a316c5360e1318d3a9b0331142768c4298ef0f4c64f450798ee141c1d24d7f895a35f628e843a9af708842404ccd982a335c1a54509817215e463e8ccc832f017c28481969af302cc05a879099f309bc67c4d7780ca1fba6bac0ef119135ce60a8cd7087502a613783c900ee02a40674d71826616426b7c1c7019d14e629c834706c9333e22b8cce82071a0c2f885970a4e040a549c5df0c022a4a6b6c1330486163a549c18903f22a4a2e6c5cd034535ae0fc81a2833717a42c7819b028d356e63f84791ab5346e30d8a1911961234521461b9a36122430d4d1b9a362322692c25b1a4935a60fa853c9ac7096c11b4d3b83ea34ea2d0c27f07ae358c26985a09acf342c20e4d6583f207326a1c065048a02cc63c819f070a350a63cc24500ca31e420e4d6387ae103c26384d90b4135860c981e882cf0e2c0b34d5f869214326acc2451ab2290a67cc3c519f1357615e82fe834306240fa81a0833b096c0ce4d2f8a8e15ba68bcd170edd25be697896e820708740c381029ab70fcc2704d5980ca31ca6abc4a70695355613182691359354e03c80ac9aa3352c0ad4d4f8b561ffa6a6c5ab143533de67b821e9a970ee425586818a3a0d2a2c5c3b90b16120424d84ab0d013526226840e9a8f0ee425380549a8b332433483589a87171c10f4d41890a12342c587e4962f2c5c474826f124932ce51b85a31475239e13f88e68bfb32cc2e9410383d2040c0b145cd8b9a17f269fc267051503fe21280fe9a77344c2fc4d3987621072689cd13051534de27c82b8888f09b42234733805a1cca63cc5d30b8e067a0d0c28b18f2068269ac5c70bbd34c60ff8205126534be4b885a7128534ae6958933040225fa695c1f703f6250a26dc23d028d135626a84da9a53331c07e41bb837600a40dc4d278c5210ea234c3c904ea033a15fc469057e0bf2691c0731a51347e10381ff12fd346e2488a169a330f6c26fc30309be0cba436c263051503de03d807710d9019e03380f70379345e38c85a70ee9343609c8048995f32bc0e440fd836e31ec07e4d09885612ca67cc5290b2d33c60c785210a321112299c57d0a65137626b84dd081d33661fe84b280ff020c03f801a99a7095c1844ac598fa0ef405b8cc5158a11e415c4ccd8772162c24d8ac48dfb0eec12a86fc99970c0c266832e996b177c659c5cb0159326e197832d060e326a651c27f199931ee0db842f037531b613e81e8977b00fc0474b7d913e2dc646585a7119918a60dc842b0c5102a62ef85cb01512dae23884fc829719a40a54b2d885631fa593c54103d529365268922963312345be4b1784d609cc4d64ac39586339a576c66902892bae138827310f12b8e13c854e95bf2c9c58c812716592b46264859a959317542f581488897112422542f3878e0bca561c4d315852b1e08d8b70958b15dc11382b907b611445334ac389b20cca55ec7fb097e1e9a555caab0bbd2ae61268c72956f0d1c29c8519032116fe24c85bf081d2ad6294807b162d2ac60218504859b0b345a34aab8b9602ba225c44b0b412aa61e883288843107c21085b8954f01ac0db417187ae07640b88c9e8ef3168c3bc4aa58b022ce20d4c1a9046d2a8e2de85ce9543063c2a081e8953b327422c859a953315041134a9580e60342549c07703992a2664e8a8895230f246614a8d877601521b5c459055e043c01e836a951701dc0574a89855e0cb2301c3db050a180a52aca5513552a1612b8a58950708fc11e879c950312a410b4215842a0a2a53ec47105fd29ee2a08091090129e628f839e827704ec2df4a75860e134c2414a7389523312537c2bd05f5299e63b8cb694cb08ac0ac4a5f8a4e163252dc3d708312966253858a94ab04144914a53857a0cb2268c3d909a21062528c3151875293e1c58cb4949b169c49249a784a603cc29081b893430f4420c48e78a82301a459c48b0266051a3b6c3d7193d1bfe26f82b88dfb019c06446cf9a1219a62f585d48ca709fc2a7c3d7099a327a089c03d0225004e13f818f08e2181c67285410a9e0aec26284c9044e07a40f5801319a6006404546038c0600f406846418b62188231fc9a100f220ea0c8c1910a1918a60dc81bb005203f2311c6cd0d9e103a310c7690eda103a30dc48b1165181e0c88519196516fe18384828a9f14842b544c78a9e131a2ddc26504c623a22dcc22f037d151614f8d308a7b31c414545078a0e103a29dcc9111ed144610e81628a0b0f6c14285a089b7136c20744c78a96103a23ac47512dd130e26684fc88eb16c44b6444780fa0f1c0674445881e110c08581e8845f08bc0ac44438a7615142074441898e132c2074435879a08ca18bc303062d00de21b8036883b091463d441384920d621fac3cd08310fae1e68664842f095c10b41dd849a07720ecc3d703b10e8e1d9805486db10bc68c4319889a188a012c02506d906ae1ec831880a306ac028403b885a))) (q (q (ReplayFast.packedGroup 6 0x12fa4a8c61b08de26d42aa846f083e0dcc4d385b512a216ac552898f0a8228124a8c55508de107c1b989a712a216d44fd8aa586960ed44f849fb93f616ac50249fb84c608ec293853f13f601ec69d49518b6a2a944a88661129d2a9610b89f4934f0dcc30d846f0b6226d2456c18f134d0fbe5528c09024a2d0a1b9c46d0c360dcc10389d086e70dcc237846d13e50dce2aa855d0846156c1b983ee8bf301ec2fc43738ab615542ae841f08de109423684230c360dcc4568b450b0230f416e8c4496bf30fc2c08c3c968b35bc62443ef989630fc16e8c4686e7331410b85230876352c1a583b513a227cc1b9820103f625b449a854102290dce1b982630fe222ec1a98a0a86e70dcc5ff899b0a8228cc2d68d7512d90dce4cd854707de2d145af896706e625b25afc0ef11750fbe110822307de0e6c0f348ad88da28c230dc423083e11b4212846f0aba15542ad861b11592d165fc82cb17f52ce659e8b2905960e6c5a3490582322ca2456cd5102fa2ce450088ad02f2241406d831f19e61f7c05489ec9673354459c8b4501be0c7c5a6833b066e28625a6c031169e04946204b459aa2037c1bc8a2c967335445184aa58b022d146058125187d190e321867902322a9233cc5811649190e2c08b4516620b2c1cd8b4c8c37186c236864301be28aa321c6430c3611b4212846f0aba15542ad89f306f235bc0ff8205133625840c78678912b22ec2488a0a8c87186c211841f08da10942ae85550ab6190a445c031188a04945a947c38b4a28ca321c31f02fa037c06d828f18262ce410281ff0f862d7c027888b0c8622525afc9570c86264a3e1c7b50c861f0a59ccc49187a31145ba83e3061e285a453c8a716462cdc08c8b2e914f229c092811f17e9229e601811b1859186e20f84250aba30846af861b1842108c20f846f0ab6122c0be8cf5114e0de445c44e78b02139c59c8b2516be04640b68b308c3711b46b080df0b5e05f430d4d618aba109420f8c211abf319c6af80a71805357e092811b185a010c04e8bd698cf2c8c59b8119165e010c6af4c218aaa156c6338d6096b335bc610812516b130862c08c209adf16046254d61883e10942ae85550ab6307e60f8b5898cf16042788c66983f307c0928c489abf027c58a4b5996ae16045ac46398c720f9267ac3b319ea0fa26a8c2510875351655c8d0b019d350e20e8d0b046135061288a589a6b09140614aa184162a82009c20b0025148e12d8d7e89af09142914195832a357a09dc4d70275164613585909a630de44da4d2384de238a690c54706c923be134826504c623ba59fcb3f05be2d525c2c1b9170a06da062c24901893376209889099670f041e183bf10e5322e1cc832a98e710b41594c5d84ce08c2626c39907420cba1b3c3d106cd30d601f82c49857116c20744338a4210ca016c02d055910ce07984328b7f103c09b85be98530fcc1624c1d877a1052600c2e718a92fce1d489c092130ea44844bf1885612e25e9c48500392e0e15282ab0b1210b40de4b6988460ac259ac37513992cae5e98c4d038e30a22dcc3ad07521f8a016c02d0b710d4e12483528be30e2c2f840fd80d603f2590c4a1094e0aca58fc11706c92c5e0c7827f03cd2b7e1fd840909712b261f98d20958b0eac1d683a90fd129465288c4486b3092c1ac4abd98ba318c16d8b4e950f10a4155454b84fe152c6b048b38bb6033a3cec79d148a22cc08e812915bd29163ce812b02422b7a459cb1b02462fb23cec79d116604640928ade916730ac08d8b348f3b30045f9811f16411d9e3b3879d023a04a4595479d963e048c5f84767983a2d5408d8c348b73094c01585b88cd3041461345f1871e0ca20e5c26b03950d561df83548a230e34286415d84e202d40ae4509850a142225fc04f091a2b24209410383b20f5c081849b1971062e134826710f1040e2c58d5101f3088427440a9809e12346a2400382fa000c64883d7197e134c06b827901522a7427485791a0a0a3c04680f71a620a445438bc31616337408d80f91775034613882308153239c001405381722b14068400381b6000a026ca910bc217cc25f81050a22348a001c00312bd012e25f8cfa8007000c06b817d02f2012c58b8d31009a1ffc4668925135a03bc09981891a85013602687910f821e742f887a6809b014c026881e80a709142ba8d79097e014c08180a91125040e12281330b222662029c80d1ae220ea026c0a911d1012e52287fb10ea26a40fb80a88007257c102817902fa000c52289250ffe233412280ef00ca012c52382511ae634d2025c8b30cd231ca001c17902fa09dc06b8d790aea000c02587910f4e1e7455e8275079204cc07782430b461ff41288d41028e179c2f4820d0205012e025817d00ca09446b988b901de34d2025c0d702fa05e4001804b079209d413b8d79052209142d18923119604cc25f80ef1b16350c20e835902060e9c50c85e919160152025c5a310ed000e0bc817d01ae1d9c3b587fb10ea35d449088c904ea04cc6a18187031632cc1288d7305222da40188b83009e012c02680530682167c0014d35841a35ba659c277041a32ca054c18900ca34d4691811b015134d60c4824500ca2a4469a819e9a4709d403b8d229adf01b45cb4d5998de330a691ccaf1521057663785bd02de03340ae81c88be312fc1e480b50312) (ReplayFast.packedGroup 6 0x1372222c00d09a9110e0068c9a888300342204171801a05c220dc00d1585103e00684c682b700340ad4407801a12621b5c00d08890d0e0068442808f0034023433f801a3452199c00d0a350c360068332854b003465b41cf801a103a00dc00d003505fe1e981ce80730b4c1a1803882e719ec0f5810e829335b43074035858600d2071c0ef0291010659a89ce801300246754037806e01045bc830d16ed0106189831518a900de6328b7f061e316a00ccc6f18b900360bf80e306d61d2401b82a5001a0dac0bf8040801b0064006825d077a29e419f40e38a4a05cc071817f0a690fe61e7851282ff05cc673836b0e9205fc2d4875a82ff05fc3a7431b84ee0c6a0d8c209194d05fe0bf81b08637082454f429d84ea08c20edc2790b3506c60d8840707f2060c25a836b02e60a7418d852503b50c6e2f88cfc853f0b4c1768b3a82e705cc1b5874885372d841878b8c808301040704173863616b414f8173006e13dc0c1818102f60a9438786c50db6331410b829b02661a4437385d5009e092420d4401877a0cfe03780c8864714f462e431b82e600dc3ad42a5854a1e242d9872c854b16b4152429f82e600dc14f85a50eb50a7e18d875485370a7c14d83230d221b14209870e82e714940b981b1853a0a7c14d852f063905ce14e829f19a2076c2038401067e0f343a4838b09c206c420383f919fa05cc25a453583621d22054c249015114b61ee8a7901c114961eb833e85b70b6c59e451585120382277c37509de317227fc2851a0913be2ed83e489cf09c46a144e583fe03bc0c48c78892701940564037853a0a7c1eb803688ef129c662446584b612a421d443d84b6323a18dc3b9063510e6110854e8863317403c8cb4885f175420dc5eb01de051220bc2791a0910461dd80c88817097406443a18772334a1ccc18f04fe2c9a1b9c27f15410c6e14f829b06350db61da866a86d70f3419fc29d053e0caa198c3af1a850ca61da863c859b0edc1f442a58b4a1c9a151c3b505270f2c1f441b183621c842d68782836316d40d8423587a60e920edc40708020fe420581db0c421de43b941db83b616a42d2877e83b71e0c2d78788836316a439640e3879a1512049c2e70599010614e829f07b20caa01bc4cd065100a65dc80a11891009601d80c88047321c66283b501c1008605f80e0800300040498bfc80031454000804101c50006014851506e6009400082a500462b3c010841b061a0a8c30f859f0cc5008e012802302462aba011c00100520094218830d024604ac5568023006d00a628a8373004a156c573802902462aea014c55b0a2a06c40148ae8836312f46264025804a14941b98a60804b14945308431004a0dac53640e38c16313201bc643157d00960128001054a29a45388a5d09de0c3401b833f0cb100de534843d14ae00a6020860a804b00041528a6914ba10dc52586270c3a195432c40238af615dc21781b0800310c4000836b15ad00060008ac10a4a2b4c1b9861b15a900062928ad306e62b542738adb159a0a940118ab30a5a01040ed8add0002182c56c4001887213fc20b829308ee00dc32a861d0a6a000432d40238a4a2b4c1b98ad509ce2b6c1b6813f159a105c152802507e6008c56c847709ca00dc32a83310925008e1b98ad5082e0a9401486550c3a008c53b4029887a15f42bc846509c605d4270402586e62b5421e80e3082e0a4c14e82a50afa0e842bd823507320e440728ccf0052103c56e8a7f08a613fc012841115b1139e2928ad306e62b542bd857701ca10bc27381b115660484560436d8a4a2b4c1b98ad5086229dc4458ad70cae0db456d488b8afa15dc5f84657959a0c54321c5810aee28321b6c36d1582186e0958a628ab710c41b54525856a14561d08c8a86d715f42bb842b02aa12e201cc0390a29008e011836a836306c429243ef99060f92014c02916390a96163855b054a0fbc30d82d5059e2b3230dca63059229721f7c2c70ab60a941f78a6115960b84569455b858e2e64218c3a107220c721f7c55b07de0dcc1638431159e0a94049c3a10722024c190443187de0bb40918acd01ca10c42738ab28ab70fbc1638b9914b90fbe1f782df05ce298a1f7c37307de29a21b9c0e5084a0dca273c57d0af60a74615433f867e195a1f7c2e115a90dce2be857b053a35221b5c31505450576133823b03120a2c0ae860c8613095c1da8308859709e427441fb80ee330c0fc8cb4823325441b98423083e1094237855d0aaa156c0fd82cb07de186c1728c670c8619e42a381190b02139c1b58b308c372d6460f42cb8aaa157420f842303f6156c5a2895116be0b746228581188d07ee4d3895106e6186c211841f084a15742ad81fb0596222c45642cb83f6269c4a883730c36108c20f842508de15742ad888b05962d32445c33b066e277c67a89c8859700c40928119167a2ce459482cb0a8e14b45a341fb9116269c4a883730846107c212855d0ab622f42da81fb154a22b65a68c3b05ca2cca0fdc20103f6258c456899c91170dcc4d389510846107c212855d0ab6222c2468a050b6a28b2445c88b06762a9619b8a2d140b33d450649fb8b5625da4d3c3730c36107c212855d0aaa331410b85231a960d2c1da89a713f628142da895e940b08040778c03091a16d450449fb8b6a22e24d3c89b127e27043e5898f81de)) (q (ReplayFast.packedGroup 6 0x155c3ce83e30aca1d9a019c06900660c7c074828d051e0e4467e40e981d212bc1ce40e981d20394200439d998a085c1ce871d0e161b043ab876116310e76204840307f61034311839d19221564310c7750b561882311c7390b6a1cea1cec6230dc21da4132855911ce0e72311c40908060fec20685b50dbe1a640548622873b1b4434e86f1073a1c02019c06901d2039418f86410cb61d540d98c9101ba01ac0198779115a1dca320c28f02fa037c363843914d603aa21cc7510812100c1fd840d0eea1d6c3b741b38812100c1fd840d036501a620483fb00d205f40c08439096212bc034818102fa1c443a285b50e9510e6204840307f61034650843903671d5438c86410edd01a620483fb01ce03943bd8ae509721e740d9840915ca0fec25a84f702ce0cb40c180690971190e34c86cd06a61ce2034ccd301ca039c3ce84030016004400b8069042212bc07082f5058a0c041b886430e9106ce1cf825d0366102a367c04f0d9e104a3bdc40907f6324c1dc816709ee12ca3bcc70b00d61ce23b9c71d0d1a1b0405486d68ec31c7438c83390e151d5e360868d009e1c2a3aac7550b661dca3aac7230b6a1dea394c7291a2d1d463a887850b521dea3a8c5af0b4a1e021c8c391072631f239ec4cd14b51ca63bc87830e511cb664e84590a251c2612e8c1c869f1124212834e8e0b1cb40f546e780fe06aa21fc2bd087d068611d81a0898f082c2634327872e0c9a07cc0f90065024e16f80928873096c21c44f589ea361a0d8c27703610e6610583988337090c0cd404d84d6013231fc5770c7d02f610980bc8343098c0d044c784f6131a221c3d1088500b6543802c801b1104006404b84d6012a371c23b1b051b4e0f98a448d77094413c82a5854a32fa358c527180d1a4e12a841081d703a4075857904f208da337c5771ac5196e35887548b17099c6b48446887303a407284388803096c0ac439d83ea0d4a193c39d064e0d920d9c1b3080115663bf87290b521c722abc0e701ca2bcc56380308aa70af42c5452984d2099437144af861200ca21cc4af02b10da611f83af01850226032865a80d710e41be806b08720f2c34980330dce0884129808906d21b4c332873d0a521c142a8c1fd06a514a607380eb0a8e07a2044c03300d61b9c12982210872341404485a70da90226019806b0dce094c110843907961a4c2d38d050cca1cfc56f8491009e081c5ba406b80d602221b4c26704d2098c35d87850aa21c12044c4390796004400b803304160364044836880d707cc21c86930066082c29f85590aa61c14131843907961a4c00580170cca22cc03585288aa707cc1e5800b002e169c384866504c61cfc03583530daa14a607580e50cdd10e62a984390b621d2a07cc3cf0a5203e43a845298016005c0728556887314a421c87568aaf01ac2ab47578066002c00b80eb01ca1b9c03581bf0ab216323a8c6e70016005c07580e50aca2b820dbc1bf0aca06da2abc55f0aae06f22a9c5290ec21a4c11f83510e0a098c0fe80d9117914a6019840301ce004400b840d01d614a42a9820b0dce08840f380d9011514a6019801700221d4404780e701ca1d5c38287610f0a14a403d8bc1179e046c55a47578b4e1d5a45ec3230d7522ce36983530e791d46073820b0ea207b2456c25302b1222e1e18cc28aa309f407380eb010a15423c4c3b91aad1e0e2d287228eff16d42d687808ef316cc2d6878488170ef420544018016005c20047738b5e1c723adc5a30c41163e0c4858f0bba330a363c75b0da61b4424486c68eb71d6c3bd848d0e791d6e248848b0e751c9e0ff87268e93039c072875b15ee2be4580811d0e911d6e07380e50ee62e545cd81230eb51dce08d8129174e159c5d2475b8ace2e723a8c0e70022005c075808b18da023a358c6b10ea21e123aac7230e3a168c39447518b561dea3a0c4cd08691ba629486c48d63169c2d887808c871a4c03286e88067037434980df0c861ba438880d90d621d4413380d90b4e0ec46a187410022005c1e5837d07d20e343ab83510a7e00ca3a7c0790c391d262b38b02859f1d241678bb305c22eb2167c2cf05aa2eba3a4cafd15f60b2457f464386da0df432180d90d61190e3a086e906e20f1c03c80dd01be1a4c38880650c851cb603984688e4f01dc390c10517851c3e2c78d3c8dcf002c00b80eb01ca2a9a36dc3cf19fd1b160c48d64844b12543628c9f07160e5c643822509051b16110822b190e0e3c241440f881e32aa2a6c54d0c4d1a4611d82010515026e01f852e812f025c5878bd101422e3a04bc09715fe026c5d44097812e0254599466387a20af425d465b8bfa2ae232cc26904ca187c4d8465782221e72152c2a509d115262a68549039d19561e6836986d20e341f4464384061872317c53f0a2e176c313c3d30a25187e64888ea8c3b099c30dccb5019d17c61e783b509d20a9464f45db89b2134c0e745bf87ae33022d0c48107160e4c2748c7d02b5162e30c8ce887fb147c693436b87fa082c0c783ff07e60daa2adc25b1a4a148c643849d039d0a962288c8708f20a921a8c54106a11516224862e8a7b11e422981ce8a6b0c7c292c1010061146e1e188b307c90c1e1eb830709a60cba20ac42d0829003600685be82070034081407f801a01fa26ec00d0b411356006858a898f00346784499801a) (q (ReplayFast.packedGroup 6 0x128424a85a102b608a42868513099203a21abc3e109aa1d643a683570abe16621f0c75902fe13343a643b1890a01521d5cd7b0a9d0d762628224854b0af41818aa881ab0ec406a8746839b01f42238cbd06b9035634a81cd054a0f841bc873106ae0f042ba83710b5a1c4c06a86b304ea141c0398077087e1bea1abc3750e850a96152875885f311dc238803b05f10a961ab875305430f5c1de8577016e0e7c66281d90a2e14741528401074a0a8402e840a86af16940e683570d6603542d285f103de16bc3a643578b660f0c2b983ab016a110c2ee80db0e560dd4661871505761bda153c53905f20a9c14741cd86ae036c0e684d50b5a1c4a26ac3b10e8d10be1de842e839b0d5c0e683b10b3a17fc30a862109aa1d7420b871a89ab135438a8ae30b5e1d7a26ac4170b5e1352310c763082e1c9230ac3b10c2a1dc43b18d030b6a1df230ac3b10c2a16cc3ae46158b620ec42d98d030ed517fe0e683b10eee0d5c2ce878701b617c62d9872a8bb7018c2084429873e10a4662459d998a0e7c3ac87430853109c20043c5899205fa1abc1cd0d2e0ec434d83570d1e105c35285a903061a7a1abc3b10d3616b42da86a51a061a7a0e6c1cd00f20d5c03d80730b390d5e0e6807906ad086e3a985a50eb1073610d8428817b02f40e6421b84361a541abc0d30d65002e1ed800a84370a5414c83bf06ae18ec2f180b50be2033c10d83c507520eac23487130eb21cd43a9858b87ae002a217c3d7085d10a61d8869b076210a406986b688530ec42f8858a8077102c015803b056610a438445658aca12022cec6870c9e1a2a03ac10500e9162e06d871a895f12bc31d85e3046209c464886d88763037c1d887128a9313fc35644d59a061c7a1e2c299052a13521d8c3c50e6a0ec41d985490526157e2f887428a93036435943b1878a0ec41d9873487630ec41e5837107d10ec61b883c507620fac39783770e6d0f162a4874d0abe0f143a0455f81b215243a687590d66157c06e86948abf0f2405a857505320a5c1d7859d0b9e104c3648cad0b4e1d4a1e2c37d078a157c3b283710be2162a2afc37d0e86157c1b885f10b3307bc359455f8a920dc41be875f01b217c435c455b855a0aac0028c28878b156c2d3859906fa0f1406c855e878b15d414c829701660ebc20985cf01b216741e286b48b3315243a9874d195a0364353455b86e217c41be87428a9316ac06e85db076a15242cc830b0ab60dc413385f10ab20df466986ec8be30f1c2578cbd18b9176e2d887528b331a942a4830b0ab616642d886a08b330f3c1da8cd319460df4344868b00221a5a2a4c0d90a92157e06e86868a93157c2a4458b81b21afa2afc0d90b621af418483510d521aac13185588ab716c439a85ab04ce156c3c386a50612156437a455b86521d4a2acc3af0aaf08fc101865d0839152606c85ab0d7d14f631b8614876303641d886b289ab110c31a835687630ec41da84c6876314f426a83810ea615243a18573078e01e43ac86950762141c13683510df515261db83e9079e1d6226ac53d09aa01e43a144d5879209d41c087530ae61354283453d87020f2c1f48529857a14ba283c0b505320a5c1c485e3019d137629f8ce889ab0e9c33544c7870219aa25cc299052a01f41ab863b0bc6111a257c299052a01e41ab449984d215d4099823d0e1d0a4e1be8292888b107455186c488870a5c14c859888830ed42b2855f09020884606400b84f209441dc800a8873252c03287d6854b109c23d806a8017002c152442f80161aea20dc00b0dcd103e005840e881b002c29e44098016176a203c00b0a91100e005855a8803002c31743fb801617c21b5c00b06d50036005800c8727002c2834391801618fa081c00b020501fe005807e8687002c26e433f80161352199c00b098d0c360058498858b002c22242b18016110a147c00b088105c60058170839f002c20d415b8016056a0d9c00b080d03e60058342808f002c02340eb80160cfa074c00b0665039e005830c81cb002c2ff406b8016073a00dc00b003501a6141827f022100ce1038352803b341c00e8c3702362d6a00ec129023a2cba00bc0ef0349004611d858a801710241fd803300d2002c25884b302fa06cc32d83eb01ba03e2005c0690aee002c008801d095e005a00ec28d051e31f200bc40908060fec20685590c421c62008cbd30065002e008803300d615dc24283fb0016005c20683d70562198c150801d017501a6019801100162c8401984f70306060420483fb09721cf41fa8728806700cc035805507260ee403481b308720a3c0754069801600441fd806b00aa0ac41dc803300d101ae00883fb00160aca034c1830e5213345b5403380220fec0058cdb00aa0aca008c069006606040c180e9072200441ee80e701ca037403587790e461b043ab849116da2dcc08d8af4802303a4019818300d2100c0088729099a340c27e8471058a0cb21c8c069063d03a60348cc50066060c0c0817b063e03a4110823904ae153c20084af07211006385868d0d821d5c36b86e5082604cc21743918a520e442d6873f0d461b54379839d84020d4a1c8c6ef0402190a074c069063e331401981830302039c072843b190e0ed40b38391099a13e413080e9073a16b43698642873b039c072873f0d461b54369835281d3039c07287190eae) (ReplayFast.packedGroup 6 0x1a7c3334035806a1a0401a800d02ee0f7419a8339137603841bf803b14dd05de34083d5066a0ce44dd82bd0642294c195845106fe0c9a01ac4ff07220034682822102ee271c19a8035137505de682822106760ce44d98035880210fa006c03502ee16b42d985b5001a24ac6818926801b05dc2d68035123205dc2da8035001a0aec4848429078624541e283e101d623943d2862711b110a6681882082ef23cc01ac00d006a05dc34b81770b6a16cc6818a3082ef16d42d68177146610a41b88615086711c46ae442982ee21ac51985d904ca146c0398667086603aa0bbc1771a0610a2313cd67198510a668282210a7e0aec132862708520dc41bc89f3080219a467446278752282a214c51b00ee266a0bbc3dd02ee219a01ac0350852150a2ffc9850b4a260a2a1c63513a910a601a817f099a0be64e985af13a100d64e08627085227542d482710bfe0e7c28e8517006a0dc43468d31057a0be201ac3a90a3601cc4e880eb051e150c01a465d88262292214c62717e6270413884291a0a088415d865d071a1204200c51d0801197634483c30a360f9403b86470ba20a5434c4627801a211a2ffc00d0ccd153655b806a87230f740bbc4cd06ba0f4c313817718ed06ce661897882ef1534110839101c1003600684ff0d2e003427f868f001a13fc26c8177036616942ff80d30fa917fe45284910496104c02785d50bd633220d9c00d13a505de00684ff03020dba016cab7005a06ca006c69f09fe00342d68918801b13fc34f85b50b5a099406982f5001a1a8c2ec86870bfe05dc11f865d0d291a8e1328803136223442a88a1e801b0034519469f91e61a7c06982f509fe1a343438bf30f962704059869b0b9e27542ba827311361a864bd893f0266092460c469f89fe0034346468b8d16252234ec9810b52261234dc413083a221a34cccdd0f751a5e2d685b314691a5620e89648d1f23ec2d288fc8d1b27442d489d48d1716a44a2468986e213746984687842e2adc66984a1051e059a340c9c70b52272a33ac8d10912234a339cab70a4201aa206cce108190d9e1578367055e2c7a190c2bd0cea0af41e88a530a5218641904669871a120211ac5790469196e4ac85af12ad193e018864f1666046c613464f824a24121b2c3650f8628c2321c3f30ce5138648b85a5123111fe6588c9286cb16bc2d48a34812b2ed45a7809517c10c8623f84e082130e341908c8506c9021e08480870981190612382450fa518fe0c480651ad518de4a485a5128d13664e485a513950b8e17782e3167911961bc851a852b3414114817f0a7e0a521b7c36f0b6a16b42d98a48887b13642a6436f86de16942d489e286df27942d789e6852b148c14a81cc854f33b4663402d855610b401642a584d2098c420417789fe1fca087c3ad0f9502161bf82a4801b05dc1e8843d0a4611941c68517001a0a3c2a18467058611741b7803d010a043a152c3d1057a11c415382a48c6b16944e9442388460aca317c0870102006a241c5b314390c861c68854838b120c03541a9863a07141904001800206a216dcd0f01260b6c628462384d209cc691462188d611bc035461586f227da2ffc1fd040624e22f8c3470a1910ce2a184cb006906ce0d9800d08da10ca2ecc3a9141d072608281c88a6f21442d2884e82cb003c002806e819b28942d48a2880b7005402d8bee817b099403b80bd019a178463785270be618340b28512844b13342a7858d03b20894110853702b603a46be459d8a46056a2cccc9111e912be1de81cc858b14dc162406180c22ef2256c4ad093a01aa202c4af0b6a16b451f43f787ee10122afc3eb1385085613482148a931fd42d487f88a7316bc3fa414f829e054c11b405d80ba32920b2c4bd02c902f613381fd00ee03342f085df18de17cc300860d01790b06160801a87e309a413388728017002c1f845118b62169c51f450784ce099440e44d580ca2572264c5190a420a3a10ac265123d059610a8164897316bc2d989d6895f276c2d489d6888707fc33443fb918e16a446143ef8b4a16cc4ed438993b216b4520435586aa29021abcd0b09ad0d562d78a3e853316a42d28a3c852f096c1fd421b89221b3a0efc523011f0f5c04741719526330a047c4e90a6e05c202fc1df00be00f404741cd83b2100a06ac58d099a14dc0ec81b3001a11b427e400b8016035410d84d481ab002c0e685d90eb2035426a83ad01660a6414b857507820e220e6c1cd0016035426a83ad0eb216a43a68d410e6a104c3648a81083a1baa0e6c3570e25002e1ab84d501aa07342d7800b069a105c682817f0a7e188411482830db20764081870d01521b0c2918403052b1004288840880171d0c1ab81cd09aa16bc1ba83ef0016135414a833906aa1af425c88e70e0d0d5647381030d5e12e437c429586aa002c358829486ab0fbc00587150d5a12bc1aa871487df035c389435586ea135214ac0d509aa0eb414c829507de0d52005c4d501aa0efc1e1862108861ad438a8285001616fc64881710e6e1b7429180a90d95110e20b8548839b1d34221835703de340c571858d0e2a1ab429384d5077e0a6414a81cc8887239c1ab86f715c61c0a048c54119460e54221809119ca132426280e90d0201aa221c1931a590d5e26a85b50b5a0d5a21fc52909010f862bb8cd3042e095c28f838d0716))))) (q (q (q (ReplayFast.packedGroup 6 0xd66672837308aa0e6203ac8e700e90d5603c8375077e0ea41f2851b0c8e09c42e883550b5e0d64209817911090d66648853286ab0dd41d483bf07ca239c3404075877e0ce419685df0c0217742e8899b192207fc03c863f07ae0b2c2938074865b330c11882710c3d031614c817d065a0ea41aa85af0fee231402780c486ab28f43fa835911850cb62e78c6f0273239c09c429990de16bc43841398786330c09c4087810e0a6406d89d48533009404385a9019b036c4e84087801a00940b88cb3010e033414c833914660ce4433829d0bba0ce4193c7f10ba20c8620988ba85330ea414c83e50c8a191c63785d10cba0c9c118827102f2246214cc3a90d0e01e413a851a810f00340128171010e0ce40be89d084fb01942fe417186ea0332043c0870d120ea403c851b04ea05f44ea408782fa1012040c4910496052a01ac29906a9009601281ef004a324400680250102021c0b88375077e036c1ee8013006a153c2c6816104c2149c15a835b0c76178c2f282311066196440b417181b6194c4be817b01b6212403b888b0bbe180447a858d0a4e1962043c00d004a020406d80870ca6036c01a8375077e153c2c682610a4e058415a835b0c76178c2f28231104e1b144194161899a0cb2043c84912820f0c329897d14be05c2040c02507ba2b8c070403580f601e44194013831e09fc2a08013041605841c18066804b00d4069803501b6009453c8542804b00340c0803501b6273404383bd04ba03ac662839f02f61214012884713aa0ea403c8275053a0c842ee85e91136020415f893a8103090c04088f2810f115c01a404183fe1c8201ac1810d7e035c2a180350082334c31487cb13aa02b4341897b010e33e2056c5d10826226a020c03503021afc06b87cb0752010434d85cf015a22944a484e5130902b62de80b30aea02b413e82730d4109f613e85d902f6235213ec17b11c502b644885d9110d01061ba827d07521a6c2e985cb127e019410283d9152a02b201ac00d03021afc06b8543029a276c3e6889d0826173c33f8041042e334c31484a1092a0e344be826f02ce12f4265828f0b2e149c01a4041801a060435f80d70f9a227420985d10c8e174c2e5814d0752250402083e307b20194272820512fa1934056404187520f7402083e48d8303bc1028b968d7f060c333462984ae147c10b820b031e18a231ac63510211af615a852e8c9b01cc326450181ae150a044c07b0111115e06d8542811307e404443ab84ba0ef426683ab190e163428080e908ae0cb235dc2890ccd19f6104867c8d73228c2d788a08d6f093c0468009031e082469446b3912a28c226ac4d50fd9072613581c88d5f094c2bc851f042e148c24e85a08d3f01cc06345338f5616bc3d4421d847603bc26d821d033d07260ff81c886d70dd46a94139934a16bc4d14087897a059a040c1330d5d019e2b781eb03d2119c089401b84061aca000c54704f602dc12a820b06d6063c55b869f010e14cc0358081066631ec033801b037204e400046b58b5a283a359c1fd125d1ac62d48a0a8d5f03bc0a34363883a254a1afc36306be15a2356c6ad114a16cc46946ad8b5a169445146ab891a278a353c6a7114a16d446846a78b5a16a445046698d4616cc402400d801a075c33486a70d1a1aa62d685b514651a9e0bd800c8d4b1a942d685b510f91a9642685a910a114de29b85ad0b6621fa351c7d30b4a1f5234fc20b120d197632e87d48d33104c45f468990d61a1e2d488668d0319146378cc3133519a60bc800c89b31074209888e841b09ac67d400d801a105c106446587520f0c1f286450c8e31bc2e88cc309b108361068669123216a448a420d841a003406d85b8881b123460d43c189222922106c00d082e0834507800d082e19a4106800d0782036c3f943c182fa28cc05488be8297104c027814a841b08342d4866914150c8619a8464841b19a42c98321001a19a42d480d701b6103410683c1066a27ca1e0c3c107ca1914637899b1522219a106c40d04e60f042ba82770a8e08340be8681066a22ac3ee8859026602cc20982490b9e05bc63781870e091a061f286470ba2039c28d8073012e0c6c03646698306003232cc1ff00e9190613985751b1118fe46e84d70f5118d6209879488ab115408944d98f46104c44044838a2e01aa1bcc37911fd10361bc89f2864f204c209879681cf203c2098792806b039c0c8400d801a00d419385b50b5a16cc50e8d0314410cee2da8482864f13641938035001a1364681833b0d0e16e42d6895b0aae1faa006c30b00190916677840c836b091431f4001836a000226ec37f09b9176613785d88c4f0dbc65d461584761902152c26705490dae13d836a82bb07d40ae404d83fe01322ecc07b0dd113be1e384ee89b3003401a82bd8b6a282a14ac26504ce2062006c00d06720cd401a85ad0b660af414a8d0313ed0a564818a031402099414a82bb080222ac4c6839f03fa0d4c3ee42bd857a0dfc53e832b06430dfc529832108a2154a21fc26504d2099c412442984ca099c41043ff84c619621c8c241047e1fa219dc26504d2244201ac00d006a0e441ff89b30676271c68184d887ff00341c88035066a0ce44de89bb1a0616944df439186fe10cc01a836f06570dfc29f855282ef01946a24035806a05dc193c0eb07fe0fcc26582b082ef) (ReplayFast.packedGroup 6 0x7e212cc1f90f81087e51d85ab146d072e0c485750b22087c2ca8601039508561f9842b083e195a09bc13714e908363e7889f015214ea09ac135009107e644980a911d1077e291825b03b2077c0e6822903f232e4241843a83f30e3424e84ad0b0a1674286404f913e013c3e741c19972056a003c007027906ce0278aed0825052613281f5031205240af416186f629ba075cc5718c60b945a840d5884a06fa056c37d0a7e1952043c0470066009406d81b2808f00cc020c03b075600ec0f78025015a05840068041077e011c04385df0b8203541ba81c1007500ce012803301d60af44e041b3867627242d789c68323270c2da8a1081d703ac0f7803a82e307f4689865881d700cc333408798ba06ca023c8630b662112020ca130b66270a019c0410076009400680d70b722b8c0438a0706ea011c01987e2808f09e46698217041e181c1c58047083e10ac0bc872d0f3900ce06a817103ba20ac0198446810f05f41ab404181ae00ec13c8025001a03ac043820f030605e41ac8a9d011a03540c881f90b5e010448741f9808224320c8c9930b5e2652043c00d004a00ec0758375158a064403d81f90fd216bc04341f983ba2b8c32d41dd83f205320c8c00d004a03ac1ba8ac502c203540b8c92f0f7a059e102814c82c3239c01d414d84fa1072075ca130b5e060c50840d580f601e441b40ad95c600ea043cae30fcd00ee0128a0f00760094358403b8076009435a403b804a060c4e040338bba17441b140258076034c01d802500661aa4150802500660034354803b0b6616d45128375077e0a241d4887b18ba13bc03c85df18de18043068c9107ae239c493899b011a07f40af88cf04b2077201dc02500661aa42da803b050a089c2938087015a03343578cd306420dd41df85cf0c661a7c35e835a819b16d405ec5b3146102b63f88a99044e149c1d4869f07fe02b42228960815b155c49a4087801a009401986a90076089c29382850b6a16cc51e87f51532268c1ff81fd010e1abc1a988c2810f1fd41d489670d3e111201dc6bb004900ce05e8033075600cc0568024806700ec069803b017a00942d683a9001a00cc1df8375030205ec0438cd30a3e085c31484a111de03543d087c7047a07f4066853d0515035634c85cf0c6603361c681670a5e0a3c15a81910a4e0d6c03d899e810f081c3f984d90ba617442e5860f019a021c039867104c2155a066c88f02be2382019c5ad0ff205ec10a8181006500ee05e80250b5a0ea400680cd01d600ec514837501aa0cd4103814d057e216a0a6c43100c6102a06ac4ef10d5033600680bd004a16b41d48181019a035462e8797102605340bd8824829b099436784850aae085c41840d5875217742e880d50d3205ec3d640d598de18342ee85d1029a18a434c87c701aa1e820a6cc6f0c1a17742e884d90f421ee4101815e819b0fc43fc80338066231a05ec0cd03de02f206ac1fd02bd02f606680250b6600341ee80bd07be0f8c06a8171041a20440a6858d1922239c0b08527104620fc15a815f00f614f41ad420d801a00942d980cd017a03540b883e307be317403c85df0b8207062c6852706b60ad40b0417190e2231464888e7123a26940fe82f718e2057a05ec3a907ba035405e83bf06ea13bc1f288110c9608f42e2814d02be208c2678ce510da20fa0afc23d04ca0a2a0a6c20303fa20bc009883e817b05ec438891d099a16341eb88e702c207044d282af03fa01dc05e8bc702be2f9a066c697004902b60f786ba810f080c2494025804a034c03a4025810e009400682f3019a16a419c814d0f960ce41d4820d077e0dd41f280ad0c8d05361d48171029a18e432e42f385e6021c03a80cd0b52275414281de85e7021c01283a9001a03141df8375064e0bcc35c84130ba2191c1f2833913a10c9e3e885af0fa50bce03a8087004a0f7431382270a4e00340628375077e2a641d480cd067216bc1f289830c8a01ec2de81750cb223ea066c087004a2742043c0d700eb021c03a80cd085e211c012808700ea03342178cc5073e109c12e83bd016e15e41d4800d064e12d423e847b08f20bcc19c89cd06ea01e428d8261046e102c672805085e715e44eb837500f20f5c3b68513074a0984293834505e50c9e0438075095e033603a8087004a0ea400680db018a039c1ba8079019a0ce42d7851b04e2324447d40cd804a033403a41dd84da07fc08281c90e5a186c5e48bc316ca061c0318211061e06dc5fe8bc480eb021c01283dd00ea0774070420d913a02a42cc41dd801a077410688670f1a0ce41d48327077e0dd41f286470ba2104c4044327901602a4648881c841b07741d4820d06ea01e419383390a3609c41ab8c9108c90c9e10683c303ba0d5c19683270bb90c8619087f0841b00340ee827906aa0ce41ab820d19a6083c10b860702f20e2c0238a9d0856193a106c20d0fd90d5e1288ca314f633941c5851d1a2233f21aac3c30fea230c20985cf18de330c47389a2841b265c4ae83571115077613c81de81cf21342d7884e80eb009404380750ccd031625c89d880eb05f425b800d018a0dd41df83a900ea039c2e8864707ca0ce443340e781ce16bc31a4075818a0efc03c8355067201d4107817906b2023419685dd0bc217442f9899b03ba1ea43cf8ce7097a08320eec413119e07740ff831317ad)) (q (ReplayFast.packedGroup 6 0x4740948b30824330e408d8b5c820304c4080812102562cba080cc37023e2d6a07ec0fd020204940938b5a82032cdc0948c4e80b3016407fc183000503f66018c2302562c8a07bc15b0b1902de05b82e301d502de16e82e905d62d0202ccc91016e040407e8059030a03dc654844f02260014088806901fe15040f58223045d03de07e8185016e040402c80f704fe15042a581e503d2088c0ac8425068503de00380fd003602dc065805901ee0514278848914aa309a00dc9dd124221d44b68a43135201dc00d40f781962dd459b88a701ee31140228733065630f418789ea828b28642d889c48203239c0808175151203f405b80cb00b2001c0a2879d01da067c4ee896d148626a42c081a0833f13c46c0419b96a22af416b8b4682bf2cfc5a7414b9a3605160658131966e313c0918c2c81ef34ac07b808d17ad0406648818501fb03f402c846d0382163207ec0590985038e27e85630aba119c236859b0a2608a41158395072e14340e2405980b202de473821080b3001c02c8181016e107c18384b0816f001c02c81750302190c05b88e7022102de05b8058819708141038942816f05543ce4059800e12dc56484f702f613ec66b8ce502fe347c088808d01ee2f0c5dd811d17a9006e2b9815c800f001c0ce801a80a3016466a401b80a2035c003801b1502077c4e780fd145d0146003817d01c229e400dc00702fa006c0ba80068037273c4af80e3000e096c00d84a914e6321c21d83a70a1e1fbc20e85d30b8e06d44cc401b800e077c02880fd0035014606580070816038c1cf8051077a034c05b81cd050e19bc0988007077a073408080b5047616ec0a285750b560f242c789a8828b001c1de81cd145d0406080801a81c7038c0c080068203034c2d5887481c7273c07180fd8b5628aa00dca1b12e2249443c826501a6006a071c8e7145d006e2ac87fe800f006c003825714b2038a072c60f0bd208d2071c8b90036060c50480e301ca09bc07e8551139d03f60038a790fdd039600d800719a60e3c1c58217090a29e4314897f0f821b3c25288e881c7006c00383e1145d03261dc84a70696145c52c82211a960d740ad8ad100d502fe080831e80df04cc030c2490295016e307815e809f293c18f80e509d1001e00d8183000d005e64081b4800f22e44af89cf002e080c4cc80c10036005c00389990312080c6bb804f02f61e9a027c24302be183c2fb80ef033d001e00d817b01a6006c6628495073e09741de80b7002e15dc11282870192014402d8237000e01ba00bc01b0306006c0bd89cf1172013c103895f0036024400b869102be068a00bca830036183c2fb80610772129c1a58d770a1e005a030c0ef0c1e17dc2f485d1150601b407e8d770f4e1f9410e8133028a0c4c18a8525175d013e0698207003602440c58cc5090a22e411e828b0c1e17a42fb840b00c608744af401b803628aa025c925020a26b200dc01b01ae013a010c28101720f640d583030336018200dc01b0042012c44f880d017e05e400d889f0352224c466804d110502fe00d80be8097013c0bc804b103e038c53c8cd30f220ee405488608097013c0bc80e30042073c53c8cd3077208240fc8a910bba17842e885f301fa012c3d34209924a1ffc0548a1a83f309644c841cf809e038c0d4c18f041209441fe40fd88262822071c003009d01762e4812e804322e4071858b01c60174010827904ae15dc67381cf1922134c21d820f0b42175c64e842b0f39038e010801b01c623dc07e821f138903f600d8a790419038e0108103003627140548a790f9d01760108257031e013c10480db05761adc0bc8b17063619ec007c00f000a03f2027c01b139d008602780030041013e001801b009e0ee42bb87cf016e097420883d706060c7402e83a4809f006c02780bf8006227a027c1a90036013c0018942809f000c05f89c5091a013c20985d50bd6038a0d4c01b0542000c3e7401b803628aa060c263047a0a2c060860e8037006c15f82bc803706a454181f90aee0ad405c826900360bcc6a683b905ca322425582f70aee0ee4140806085ef0f5418189a1074a0d1c18642e5877235546a782e50c1e26640fe80c112bd0bce15a801b03f2346450440c18166030200dc269056a06a454181f9057e35341dc801b19120f64179401b8b76006c1dc805485e7106412284ba80371f94059801a857f0afc1dc8269056a15dc013828500c10afe0fc8a0884d30ad40fc826907720afc154c2f507b206ac181832f010612ec3158d0d19260aa420d42bf856a07e413483b9057e01561ec830300aa0cba15fca99056909a654c8d4c818301940c480c080371f944aa801b13220194348818904d10ad60d4851484d3030430742358762136a0d1c2691249066e1d28361097501861ec8060829324940a489ac80c302e41818671074a018430c414187a2268402ac4bb048a0152060c5f70ba2030c060819f03460e140a181410335009e1e983b90606106418383170812101c1a380270469087e1eb84de83530a8415f80d3056a0ef412e84110352034c0c583bd05ca18346378231043d0b9634885ab19a625c215fc2a103f235320d4c3030cc606a20fcca2b03f222e215ec5ab119909f630683871ab107e60fc827c856b16ac43c427d8b5628ba0fcc8e70542123411e87ef029608641a981fd1922) (ReplayFast.packedGroup 6 0x34c065803280d3035c021805b0d16035c021805b0076351c31b40438086016c034407d8a421022034c0d30066035c08181ef05f101761b783b90109010e02d80430a01016e03e806900ba011c065806900fa016a05fc5b5022901a603e80bf0b6601a40128958817f02fc03e80e30b6a03244b040e3817e01f42da85b312e6032e1ed8cca817f00ec05f807d0b6a16b42d989750f72031e23b8976817f08fc1d6826500fa16b434a85d10c1e081c14540538b6a014a042ccd306dd020e1ba891280ff16b42d9892a80fb01f403f82570a1201a203fc1ef019901f6021869680d300cc0f0803a80bb16d446e405b8b5a2382029c5b3124d013e2d685b312ed010e1d0803a8073147c669839f077200ca00eca6718fd006e54c8626800703fc00140198062335c29a401183120414223807d195d000e4e78003000e11d400380030c4e00440638227153201cc29380190dc626aa00cc5b10dc626a2008c011000e28b2008c0110006001c31385b1119205d447385b1000e006a008c003000e189c2bc813f030a0a0c00883db0572089c069816900a5004600180070c4e04fc0c281d70402004443b8a3904ce31746388690802308ec00185b1146e21d4005c2670645000e003801112de0604021889f01de00444f0857502f623dc09982730486001c4ef87170032000c271830b007202fc01880d301961f3c0598065009e1604243848f034a33dc2fa85fb031a17bc2e4801d0015013e0368b9e80730604021889f01de05ec47b81330486006424281470bda170c00389df01a600e2021c0110302001c5b880070302223400c801102f6000c10080ef149a0994099804301a61ff42ab83a701ca0a2a021c00702f60044526826501de08040c0888d0032169c0958583024d00e669c87ce803300644e7400b8682167c005401d820e058c21b812c80330804008818b000e0604446817b0006138c1858b7d00fe03bc0e1801d148e248c43b80b50792006405f8031007212f4021834d09320a2c1a0818d0c1a0214316867f01f60174336859708c214c2021c181000e004443b818b111a0c8c51c40398302001c0088b7d02f6248c00c84fd08be11c402e401d800e00440c08b7d01de05ec100818b111a000c2d3892502660074145860f0bd22a3411a87ff074e155a00ec007002206045be817b124a0066099888d090a016a008c8e70006004400c8d2b003a13340bd88db126604140c0888909fa038c2338111185a050c5b7401d82f6236c49981050006060400c80bf099a13f4071846702222fb200cc4a3092e03da008c01111ce34aa008c0030302006424280bf000e004444f89df01de160401c8285018e089c69b82b900861144262804f003a19e201cc00713be15cc0bd88f70302227c099824301de212c05a8271007233da008c0070022060446580ef0032164c0018181090a02fc01884e3061616dc34286310681004600181810032121405f858100220a1406382271a6e0ae40218451098a013c02cc121164a0076612812317ed004600c85810ae60604001848502f601a400e8059002101a6242888301de06844748059949e328a008c4cd00210076329813301de09940038181111a000c05f817b003a20ec082818919ee2a6c54b8c9d01c500760018181017e00c40998265000e223405a8cf70312133407184fd180a11c458d856113160bac5ff4019819605ec0c080070032277c4658923111a04c200cc003003a05ec0c08573048e006444f88f7109603bc09980b504e2179c01cc1890ca625fa00cc247000600740c08059017e00e41328117101a01a414582bb0c1a0064460403982f6060444180ef007200c202cc003003a05ec0a28059103d00760bd8181018e089c0928d370106074c05f801c80d305ec0c08893020a133407184fd185a119c0348a9c822f03bc0018181017e045a0a2c181000613dc2518497081e0514008c80d112605fc00888c0828b091c098c0ef025704cc02dc1470bd2016a02cc17b09ee339402c88e8822f00c40bd803989c6300c07184f9007101660bd84f702fe004448d4003822e016400380030c4d014e12f80528073308c00e8989181e00e45c341278aae034c3ff40fb81f626e203fcd2b00fd01764b7818b111a2dc407d80ef0516011402e8612817302dc0af407f92de02e4152888d16e201fc2b985a710f202d40a4407f948e21dc491807f135502e644f82430171045e02c8183139e001c51785a7145903ee4ff85a713f903d611186488173227c47b89e11286212c4bf8aeb00ff04cc05a81ca80b3016406b807e8107040407e811307e603ea03fc0591532001c02c812700fe031c098808302ea0f6c142844b0226089c0ba8059024e04ac0638073050a02e42bc8527032e053c453864f09e2034c50b89dd12da1fec4d483110b761112041c285017215e40ab8151083e08dc258819708f2141203fc059026205d409580c7028a020c03f81170c16141203fc059018e04ac0988145050a02e42bc879d0a96053c0cb8135068603d403f414582ea031c14280b90af2180c3ce814f032e089a098c059024e04ac0638007096e346c0c2813102963044453413182da2ac2095c059025605f454c82108257016406b8059024e031c14280b90af2001c15c818502d2034c108825f03a9049e0f78058824b13dc15c41218242))) (q (q (ReplayFast.packedGroup 6 0x14c3c4806d0a1e30541088017112204ac3604017821e1f2c09280171a69014e2ff86ad019a18540c481330166135c2e7816f0aea15cc4f34041803604840088069003a00340c08477009e17fc35680d30a6e02d444581270bb900861d68556803b0044010801b1a8e0072010c01b007500761f78388803708946818011004a006c2d9801c8037009400d401d8e7a284a00dc73d138500460088179003600742da80c70d19007602080c70036007401c805309ae173c637836f00760ee42bb801100fe317401086a480a702fc4a2401d900616b43e8401b99220046008801d018e006c4b085a912c9006e020801b0022014c2d480d70fe60eb443584e71231014e00d80c70082016c06b87f110ce139c48a401191ce007406380410022014c49a85af0066040c49b405380220d34021808d003601ec0298279153a04140ff82911785004602081410022015440a87a306ea01e41d6816680ab01543d24011808204fc0a080c7008204c400885af021601561d6805c8023007402a8011011221ea098c1430b5e1f14098883e828700741df883d00aa26bc138807902ed050606b801a81130dd4044410b8f2a00443e240558f521ed44cd80110f25006e06380410036007408585b50b5205041d68143007623f44a483b909ce01544284143808204fc00d4141827e1f52085c01d0036031c020807f0b5a042c1d6813f125202fc1328556827f040c019405d86ea0172085c01d0f52200c3da82650476080c348800b0c1a1e4c2de8a99044e266c29385f880ff031c4e8401b818e01041ee813f075a00741ba807f021616d4493897300ba139c00d89ae821701fc1ba83ad07ba23ec085805d09ce006c4c1407f86ea0eb41ee85af0b6623e44a2805d09ce260400dc01b00fd00460fb8010827f0c9c2da85b3100104c61d684e6818f060c063401184e20042092c12b127d031e0928d47018d013e0278636824b0494071412b80ca1f2a092c73d018f0104019405d80f60772020c0db0082049412e805d077e0074095803b01a610441ba86a500c603ec03c861b0d1a080c063412b85420492020c12508ee0102092c12501b60312093c12713ce23ec3208982824f15cc2d288fd1b122612092c04701b6038a023c73d008d0176648805c8217251c2d7894480bb036c092805d0216049a02ec03b01b6017423b812b0b4a00e44a4412b8072251a02ec05d0d15042e0cc812500760dd406980db077e0d3412e8477033a0e7c662840b0d4a1a9c287851d0936018c19f824302ca07ec671869d04f603e408581ed03e207cc0c385cd06d5049601d80d301b600e40638203024a049e0bd836e818f16cc2d680c7017d049601d8375077e11dc20586a500c61d3a090c62311fa09ac4c2411784ce0e7208ac2490365004e1a88012816f0dc405b40fb84ce03ea00ec199003901a60cc8068804b0c2c012410987160422083c4910d5503fe2458a2081f709d413888fc81ef31a462b831516f5039e33a88b481c71a5c2a14039807206640bd801c807300e40cc801d01c632441b740e381b6038a072c3050c41038e0cc801d01c605e433340e38332007407186ff0075038e0cc801d09a2035c68c805c819b19a42d686a281930b5463040878ac206f203ac249075a030a010c2a90041007603a8039003a239c0c18364803b01d40348183003a00e41b2401d95c609e401c8087041e05f400e834d010e0f741eb80e3011d00760ed82cb003a293a03ac07500d2014c02180c907ba038406685ad0b66011c1ba869300c610c40fe8047150a0f7451a8013133903362d98047150a21a2064c3dd01c2211c13882310bbe172c1ee80470d26018c1b58a850a86004c0ff897a80eb01d4062c0cd05f101fe03f85b501cd01d6021852c80d301d40c1806880eb010c03480c506160a2403a40c58086014c03480c5007203242d780e5142503260648a3d0b4a28fc107827906b22a740468727134503961ee85af0b522904673820f11ce16fc1eb84090596038e29081190ae212ec10a838305e20c7a064c0c9004a217a064c3a1053103160348183082e00341d0836480d30314012804300d2031406480e301ca16cc50940e587c216b450a40e380ea270a064c00d018b01a406283a1019216cc2d6873d148103261d089d90e7a0fba062c069150a03142d985ad1a0628d2062ca851a06150a05ec3bb08fe2a32042c20b1a5d020e55b853f078a05fc262867300d611b42b4406980a601a404189d70b6600e451e4083801a0e8405e89d080ff039c2d9887a80d316d40348405018a29e41d087cd032202a40ef889c80d300342d785b50742274a02dc3ad0fe1009e1dc80270281014e029805b00d2237c2d785a5010901a6034805300b6350446e85a902062382034c05b0512014c021807511ad016e02988d50b6a16b42d988dd11c2237c064804680a7014c02d803915c6138202dc05b0b5e245202dc039122d014e021805300760e8403f868e80a7014c1ee88f30b6603841f0882311e60f7400988ed03fa01dc1e1804704aa020c2ed861c80a7016c01c805280b701a402d40cb950218a2041c37101060de429f83c502fe11c426286730ad1004e15d8012810b237457188e080d323e41d08c9480b70094478404381ae01a4021805b010a251406581030b5e251a042c08500d1032e012893c810b) (ReplayFast.packedGroup 6 0x8fc00585ab144e01c451a4035806a008c00880390296036406e818102ea05f402187ca80e30df4038404380860df42d885ab100a01c6682817f0a7e10f407f80710aa634cc21385688087010c2d887948087081c13385b10f561fdc2d5823100f2002c40285df04260d4430081c90f8900d60a583b50526052c06c817d0046037418480350f1a1f2c02185ab03b21fe2021c207001608ec3d940238296036406e818102fa008c1da80430f261f4410382930fea0c24005823b12c1010e0c0817d13a200e40c08a0b075e008c0a580d902ea10a42ab830912c1008e0c0814b01b2219c0c0814b01ba1fc40be802303022742011c0390302282c1d781750296037406c891504e200442ab896104a6008c021406b840e002a021c23f040e002c51240239462169c519837d015a07641a8863d060e0a9c04d8c990ce606fa008c039030200440a98155029603640be89d1004628c402182070482219c0058bfd144a10d40b0811f13e5010e4338a310482081c005837d144900460a981550072052c06c80dd030205d40be80230262010c10380ed04ca16c443485ab17fa28d41a881230f8a04d409b81d900221edc07880f302b601ac1fc8ab7028a1fdc07b814918ea002a091c23f075e002c2ab8963144e04dc0ec80f30a9903b62d8891680870e4414a80ed040e0a2c30985c9029e04bc0218123025905462d58a0e824716c42d5890f144204141a889948087048c276845f09e630cc2d88989008627b2097c12f09e636120a7c04508c604ba098c14b01b2054c0be8155004600e44e98131070226d402289c109120cdc5a940f788c603da098c03917fa052c21a811f01b2054c0be8155004606044da89d30602009c098411f858e0d3c0124101820213b42788b511862047c621412781920b4c5aa402f805e189409340c9828e02ec17482d1169502ee17682eb019100e60a583b301ba06040ba817d0c120fd465083a3062e05440aa8157093e0914204831906060f3401c822d011d00e62298039076602ec1c985030a160d2411b8cd504fe06fc108856a829705f40c0800702250526159815b00d60bf428c8195058102f637e80bc822703ac08980e2828f066c55e82ef05b2317a093c2d5024d05160138c1681ff0884532409381fe0b6c049829e82872bec57f82df160504c64e8812b8b462752089c5b100fd04464798271108d03de19b80f681ff0b6c07f82e105922d2a07fcb4105aa314a07ec37d0545033e06c800700d216c406b80c6816b16ac45d40b3915e0a7445440af879209d455580ce802301dc008827d02b902262e58045015d016e0bc828d052205f4098814300b6036c0c18003000e02cc04480fd01da0c9425f80b5063e2cb46848c9f08f60e2c18e40fd811204c4003812b091603fc07e88a7089e044207fc00701fe044c27a8ce682271e74088c11102260e620a1c143030602220a1c0070b4604aa07fc3f319b1039e0738143091a03fa0a1c3c1143d05063cc848b0fd104fe3cf840d0fcd012e1298420801b00340254003801a000a003c00d000d04e60068d1e82630034441412b801a248a093c00d067904860068a22822b00344d5410f801a26b2085c00d13e1040e006886481d700344e740e3801a28b2070c00d145d034e00689f8819b003442b40c7801a26e2062c00d119502fe006889e8173003446440b7801a1f6a05ac00d121502ce00687a681130034490407f801a28aa03ac00d10ed01a600689fc80bb0034523405b801a249202ac00d1199014e00689fe809f00344a74047801a2402021cbfd05f9010620f8070807727642d189d6807315ec2be806a804f11bc235838106a2009c088866b011e0e34142827909ba010401d8039011a25ec08281ff178601dc03d8848807311bc1c0866b071a01041db832906a211ac0138111071a1374237808f050a08a4238808d040e00e4021883f0f8a269411f800a808716c44cd4039840e00e201dc46f070219ac1c68041011e0a1411483b7004e0d4426e808d08d6044401d88e48083023c114855d0ac60fe42868408807707fc01cc30708de11ac035815b0a1a2cac28c806d00722eac5d181c7171500e604c80a3161500ce12082071a7d009e0138032806b0ed4201403385063032013c2c51a01009605c80b7004a03ac1708c58804b0bb46004021912a122c24488b0803b122c2448898802f15940f6401183ea08ec436400d802e0074008800d004205e4013401d804200741b24011803a005c0088021006a094401c80250076036c1dc854909aa120426b850f0ba6171c0ce83fb048603bc10281a4804b259c2d4896a8043060c00b401d8042040c0238017082e004401c80250022005c20b804701b6007426b85cf18de035c09c8298804b259c2d789688043005c06d8032803b14e43fb40178042005c00e86a88043005c346801d80420074081800c8043004400b8405003a00940818190803b031400bc17b002d006e1ce80ef0432045200bc01b002e16b448c801b002201a400e800d0042351c02740218082005c00e800d0036351c13280210199005e020801d002e0f7417a80e08083006c00e800d08ee038a00bc8f3002201a40c08041002e010c41387af125a221c44581251a1601d2021c0410036048400e800d0302351c02940178082006c090801100d2007400681810086)) (q (ReplayFast.packedGroup 6 0x54434821b0e7a2172033c01500cd01ce0818067195a01a62d5886680cf169c434404b8276012a021c617037900e6126824b0f35000e021800d03de000c00681830272010c01b8011007202fc075810300160482021c00d0306010a001c039001a05ec0c1800306b203ac2d380e080cb13dc66f401385ce004a031c2e10025018616f801280bf0bac009405d86ee004a02dc2d50025015e169801280ab0adc009405185da004a027c2e9002500be16a802e800f0c24003404d83fa0302020c511147900f643780370fea268c01e89d6806f013c1e9837d059a013c27f81d703a20df41a8804d07a6105c29f80ad07d6340c028840107d20e341b38ce90136325c0098ced18e608442b78041023e01540318d1d066e00dc5b180a514a1015602a8ba51602046c5cd405580aa2ea40538afe80ab0bac16e8afa80a70b740094051809e0df41a8804d082e14fc108856c809f340c006404d9a06003429f837d009a13fc1a883d302120fa2026c53f06fa020c68282290442074455b804d004e1124239852101a9013603e8568807b004403f823f03fa09b400588bb144a0d4c1be83eb14150036006807e80470254011809901462c3a012c45b089e006a011cbb5171e027457f4017804a0c04009400f8026005c30282ce801b138c0038113001a09e40018179009d0036001820f02f2016c0088023001a083c1278179002209dc0c780db009a00f40078172807b262401e8ca900360c9402880c6809b063c13b820f049e06c40f38547001234a2006ca89009a0034029404d8046001c2d18115009a01d2029c4e3000e015402e810f091607fc2218c2d09d6356c617404f87ae13a404788e7041e046454e82150201012e1058333037901160228012808f0bfc05d801280370bf40498013802626d406f810a8027004c06e804f0036011c067801306a2012c184898706fa1104036843903fa02343288b8a809f02dc023404b8652004a023c01b13e6004c1a88987002a037463a8d03002607f44f7800b01b2214a00dc01b13ed00d61a9821900c1006e2d589f3002a169c4fa4013800e01a400d80530b6201fc0098d0301a5004e00d8053002632440234013800e01a4120801b00a616c403f8013130e01ec01a80cd0036014c113800700d216c403f85270482004c4c3826302e100d600380690482006c02985b100fe004c06b898680270a2415d8a990026034c066804b0015006e0038034802f050c00b8baf05da2ec200bc2e705c22eda00ac57f00720ed4335857f002a00e418483b5002e15941288210802f15fc00a8039070203f406c808d195a0c241da801b190e2964240804f0ac205ec66b805701ba1e74157809313d210e4328801680af15fc01c830900ad006e2bf8015007232b418480c9003613f42c3817b0ad6116466b879c803715fc01c856109f6198200bc29b171d005603384a1092a03e400383b501da03c400a84670ac2159c0748481032608840f481eb007a02e200ac067000e129c0788381150e0dc406584a919ae060c07683b5012205ec00b8073002a024c04581f30aca08e400d8847008a02bc4ea401b887e0a2c0448610802b001c065801701fa03b406e80f10702019c254807302f60dc466b84a70306128424a80f9012227a40328439075e006c07d805f03e615ac00a808b93121e7202fc61b029a0f241e3896a802b001c07e80ed002e0024064817b00ce128424a80f9095215dc28b858701d2117408681e300be022c1f68014802f001c065805700ce12a4065800702f6128424a80f9076a03c400b8989094e0e045438cd701fa060c04980dd00ca10e40598249047e225a00bc0f5002d03c61b68006802b08dc00a813c81db03640034067819205ec00380c50cc2321c27e856300cd0326064800680cf15842aa82230442019a064c0c909ee1982059c38106e232b418480d913d20ebc06185cf0ba631bc2e580b317222e2409480aa8167006c328809100f202cc4db81171299006e41488430036201a064c5170a3a0a3a05bc5b113e9019605b806501be1f22032c0c90f1601943ef80b706121ec411d8203001603f43ec40e397322e12032c0650f92037c05b406580ca02dc0718351130d038e03285b10fba15fc63a80c90f16035c68187d881af07f400540c981b202da063c24f0cf902fe120824b017d02ee0a380c90176049c5a440c5876a001a05cc5f1032a022a02ac0c50172168c02a407780220612038c07101460264578407196c2027457740658b4e1f82031c96100ca1fc2027c2ab150e1052025c04f0406031a021c0eb01c2169c01cc00701c500d62d380688047035c00384e30225004601a804302fa03c44e98023002200e40a580d9030205d4423812b079e0d4439689c111e604444bd848900ee0414038830701da273404683c7178e2f346a284f30962018c0258bca81e3010c01a8039029603640ba817d061203f4076c9c10222211c49f83311399010e01a8023002200e40a580d901ba05d411f804301da081c005885d01e608fc103800b075e155c07840ed81e608fc10380ed0516183c2e880f100ca0da442e40f384c20a5c21f40f1861220b2076c20704b608fc69f860f0ba203b41b4806301fa13542d58a2906520a5c11481b681db281c0a8837d0651010e01185b1007206040a580d90022008c01a8869040e) (q (ReplayFast.packedGroup 6 0x40028a250016001400085b1000e289a004c00b000a00b4000878f04ce003c3fa8011001a002400182070b620a2c3fb86110b960e041b88045000e1354058400f80160014000800906e2000c1c0801500e6004c3fb8207008a00cc007861106a2172c54587be8027002c103800b005a0004002817b0a0e004445b835300c2281a005c005000201044e64009800200140208011000601d400587cd002600246488005001600040208003002201d444e87cd0026275c01d83b5000e33344a0898f01de270c03f8018802700140088001008222740bd801511ea274c09980610102270a005c003001600543a0800f8002001451485a7144d002e01680050002010403a80110006002c1e783510cca00f445b87ed132e281c0fe803480170004002804100060db401d4009913a275c3e688f50152157a000c00300120a8c0098001001210cc00540018012000c005800109f210d2000c0030016002400082a302f6004400b8047064a16241558989085a0d7c011876700b201c42c0831314190006004800307960fa400480030016000427b8434800300240008c6516ae14a4028805f0a5631aa000c003001603740bd8041002200043e589c1113601bc47940018006002400580dd005a003c04f80a5014e2c5458282a700da00042388084801f002c0bd802d006e10fc008800301ba00341d3828b0a52019c0078b5300a6013c5a1852b16b5004e001801107660c0c015831c801f183c2e8860d18de028c04e80c308d21fca005c00b0012000c1e5804107d20ed401b800f0b6204aa007c04113a616ac51a400b801601044e8400b801e002c518400f80120a8c001400b806e169c519400986fa000a002c005005a004403a8067001a01aa002c00500c201cc002817b0082004400180dd11e603442ee85d10f96226c20989c0800b000c00280dd00490016001800b0702004401c8007000a12dc0398079069a00b403a80210012007c66382ad0092007400d803f001e02845a1801316b5007641a8056801700a4001802f000a002c01c800700e600b40208011004e007407385ab0d65009e00384b700f20d345358027162a2a3c05380a317ae2e4c0d781ad034e01dc5df816b02362f32013c007096e0234004801f004e00fc6718031002e19dc5fe81bc806320d40258076804f00240134029800600bc01c8007000a002c0398079069a00b402180090052009e0138423008d00a61a6802d007201cc03c80070016001400180dd0086007c00884b7007e338c012802916ad0096002800b0072001c0398011003a039c0128c5d016a17742e884130061010e00884b716ce2f845f48313003a039c018c5ab141500be1a6807300f2001402e802f0cbe000a017c55b002e113461a8bd917c2018c588402787020bea002c00300720374003807300f200b40088005004e00ae1d1806507e9009e1c0831f191a005c1fb80e4800b0c2c1a68ca117320014004801f198e010a002c05d069a2e640138b69000a00ac302803100ae2f745888b8100aa00ba02bc567010d00c65f08567012d009e0138031161e04a45f14027804e0114589402780ae01445838b0d07360474584400b8072001c008800301060d34016800306a202340398079002200e400384b7001600740208be50042009c5f584f313a1008658a8be500d2014402d855b0a562f7a005c0110072001c25b8075069a00b40018351011a01cc03c800d0042002c0f98b15014e2fa41c0807a8043003400581fd0042267203dcb8300d32f6c5f28063162900e600180dd00060044020807300d201ec01c806b0f9601040928079078e000c6a2827504da27541a8897a80d3022403e8075000601cc078838106e201040928079053a01a42ef408980fa0d3403a800300e601e401680410112022c1a8808d00da04945c584410651022e03e804113a9022603e8205008224fa03ec07500e60044006800b03fa080c4b085ab00fa000c1a8893080fb080c4b2407b93a6223400581fd040624dc4b0835113f501ce016806680c301cc001401380c2004c5a940498092311202fc06300be316a024cb3700c630f2016c0d90005009609f879b091a050200ec0410022274c00e88a10916041c505400d847e08f43cd40018416000c15d83e7018a00940008a350a8e15b42d5800d14610006012800307660aec000838f07160e342d385b100f6283c3f98a33058600b425288bf04362462012c00304160aec1f380df018a274c4ea85470ada168c4e8800d899201f2000c3b704aa063c1058001011602f4071800d011e06ec0248025005a2624044408f801a2adc29084c90561022e2a3837f0aa5022612a818f01c606e40dd8835003501262a384c103ca0124317408387660e8c18b8307096501ce1e6807280ff049403684f109d613cc5cf8ba1173a131c2a2407d879608ca03dc3cb06fa348203ac0dd0005010606f8002807701d401d85ab008101d6520851113b501ce20c84f7074501a62e58045015500d6246803480cf040c03d806702060d4441c807d108e00444048069105a040c06e804d0f1901a6003807280cf21ac033806880e721a4033886700fa16c44234067820601d44358067101201cc03d40678206037c033884680fb037c081407582060044404807500f7037c423406780ea019c435407582061b6c40d80dd0f1a) (ReplayFast.packedGroup 1 0xc06e8001000a0044001800b001e002400388b712ba01344cb8351144a16ac5144007801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19472 : (runProg 6 (evenMask 217) (s19472,get4 s19472 0) p19472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h12 h20 h42 h64 h72 h76 h80 h88 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19472 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5188,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1424 20),Z5784,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2513 113),Z7516,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩,⟨⟨Z554,Z5419,Z554,Z554⟩,⟨(R u93 Z1593 93),Z6206,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2720 113),Z3881⟩,⟨⟨Z934,Z5546,Z934,Z934⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6757 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u113 Z2921 113),Z4498⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5659,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u124 Z2285 124),(R Z7061 u71 71),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u64 Z3169 64),Z4718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5231,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1484 93),Z5816,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),Z7549,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩,⟨⟨(R u12 Z579 12),Z5460,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6372 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2771,Z4183⟩,⟨⟨(R u20 Z998 20),Z5577,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6800 u68 68),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R u124 Z2987 124),Z4540⟩,⟨⟨Z1329,Z5693,Z1329,Z1329⟩,⟨(R u109 Z2325 109),Z7211,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263,Z5101⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5257,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1504 29),Z5862,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),(R Z7705 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3741⟩,⟨⟨(R Z692 u16 16),Z5494,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 Z1798 103),(R Z6504 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2810 u39 39),Z4326⟩,⟨⟨Z1101,Z5602,Z1101,Z1101⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6842 u68 68),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R u124 Z3032 124),(R (R Z4650 u42 42) u106 106)⟩,⟨⟨Z1359,(R (R Z5718 u42 42) u106 106),Z1359,Z1359⟩,⟨(R u45 Z2385 45),Z7318,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3333,Z5133⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5280,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R Z5996 u68 68),Z1553,Z1553⟩,⟨(R u20 Z2638 20),Z7776,(R u20 Z2638 20),(R u20 Z2638 20)⟩,Z3824⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5520,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1831,Z6634,Z1831,Z1831⟩,Z2835,Z4406⟩,⟨⟨(R Z1169 u24 24),(R (R Z5634 u42 42) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2230,(R Z6901 u70 70),Z2230,Z2230⟩,(R u124 Z3092 124),Z4686⟩,⟨⟨Z1402,Z5746,Z1402,Z1402⟩,⟨(R u64 Z2447 64),(R Z7370 u104 104),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3464,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5215 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1440,(R (R Z5797 u42 42) u106 106),Z1440,Z1440⟩,⟨(R u113 Z2517 113),Z7526,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3593⟩,⟨⟨(R Z559 u76 76),Z5438,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1606,Z6254,Z1606,Z1606⟩,Z2748,Z4139⟩,⟨⟨Z979,(R (R Z5552 u42 42) u106 106),Z979,Z979⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6766 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113),Z4510⟩,⟨⟨(R u29 Z1255 29),Z5666,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2312 45),Z7174,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3205 u128 128),Z4732⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5237,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1489 93),(R (R Z5842 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2554 113),Z7581,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3645⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5467,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1751,Z6386,Z1751,Z1751⟩,Z2775,Z4203⟩,⟨⟨(R u20 Z1005 20),Z5583,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6810 u68 68) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3018,Z4550⟩,⟨⟨Z1341,Z5698,Z1341,Z1341⟩,⟨(R u45 Z2331 45),(R Z7240 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3272 64),Z5111⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5262,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1508 29),Z5871,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2602 113),Z7713,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨(R Z722 u70 70),Z5499,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1819,Z6518,Z1819,Z1819⟩,Z2818,(R (R Z4343 u42 42) u106 106)⟩,⟨⟨(R Z1118 u24 24),Z5607,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2128 109),(R Z6849 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3037,(R (R Z4656 u42 42) u106 106)⟩,⟨⟨Z1381,Z5723,Z1381,Z1381⟩,⟨(R u45 Z2398 45),Z7325,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3385,Z5138⟩⟩,⟨⟨⟨(R Z506 u76 76),(R (R Z5296 u42 42) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1557 29),(R Z6008 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2660,(R Z7803 u104 104),Z2660,Z2660⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5527,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1835,Z6676,Z1835,Z1835⟩,(R u64 Z2845 64),(R (R Z4442 u42 42) u106 106)⟩,⟨⟨(R u88 Z1178 88),Z5641,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2238,(R Z6948 u70 70),Z2238,Z2238⟩,(R (R u124 Z3099 124) u128 128),Z4694⟩,⟨⟨Z1408,(R (R Z5754 u42 42) u106 106),Z1408,Z1408⟩,⟨(R (R Z2482 u104 104) u128 128),Z7378,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3528,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5220,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5803,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2522,(R Z7539 u104 104),Z2522,Z2522⟩,Z3616⟩,⟨⟨(R Z563 u76 76),Z5443,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6278,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,Z2754,Z4148⟩,⟨⟨(R Z984 u84 84),Z5558,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1938,(R Z6772 u68 68),Z1938,Z1938⟩,(R (R Z2967 u42 42) u60 60),(R (R Z4526 u42 42) u106 106)⟩,⟨⟨(R u93 Z1287 93),Z5675,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2316 109),Z7182,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3209,Z5068⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5246,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1494 93),(R (R Z5848 u42 42) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2558 113),(R Z7606 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3694⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5474 u42 42) u106 106),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1762 u106 106),(R Z6418 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2781,(R (R Z4226 u42 42) u106 106)⟩,⟨⟨Z1042,(R (R Z5591 u42 42) u106 106),Z1042,Z1042⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R Z6815 u68 68),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,(R Z3023 u60 60),(R (R Z4563 u42 42) u106 106)⟩,⟨⟨Z1348,Z5704,Z1348,Z1348⟩,⟨(R u45 Z2339 45),Z7251,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3279 64),Z5117⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5267,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1530 93),(R Z5966 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2612 113),(R Z7733 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3769⟩,⟨⟨(R Z776 u71 71),Z5505,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1823,Z6554,Z1823,Z1823⟩,(R u103 Z2823 103),Z4354⟩,⟨⟨(R u88 Z1125 88),Z5615,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2199,(R (R Z6857 u68 68) u104 104),Z2199,Z2199⟩,Z3044,(R (R Z4666 u42 42) u106 106)⟩,⟨⟨Z1385,(R (R Z5734 u42 42) u106 106),Z1385,Z1385⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7345 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3452,Z5144⟩⟩,⟨⟨⟨(R (R Z511 u76 76) u106 106),Z5301,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1567 29),(R Z6016 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 Z2671 124),Z3854⟩,⟨⟨Z926,Z5533,Z926,Z926⟩,⟨Z1846,(R (R Z6715 u68 68) u70 70),Z1846,Z1846⟩,(R u64 Z2854 64),Z4454⟩,⟨⟨(R Z1200 u71 71),Z5646,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2242,(R (R Z6963 u70 70) u104 104),Z2242,Z2242⟩,(R (R u124 Z3104 124) u128 128),Z4703⟩,⟨⟨Z1412,(R (R Z5769 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u49 Z2505 49),Z7494,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3538,(R (R Z5174 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5226,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1474 29),Z5809,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2527 49),(R Z7543 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩,⟨⟨(R u12 Z569 12),Z5455,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2764,Z4170⟩,⟨⟨(R u20 Z991 20),(R (R Z5571 u42 42) u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1967,(R Z6793 u68 68),Z1967,Z1967⟩,(R u124 Z2976 124),Z4534⟩,⟨⟨Z1307,(R (R Z5688 u42 42) u106 106),Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R Z7207 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3258 u128 128),Z5093⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5251 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1500,Z5855,Z1500,Z1500⟩,⟨(R u49 Z2577 49),Z7620,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3722⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5489 u42 42) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1788 u39 39),Z6430,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2785,Z4239⟩,⟨⟨(R u93 Z1082 93),Z5597,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2044,(R Z6836 u68 68),Z2044,Z2044⟩,(R u124 Z3028 124),Z4602⟩,⟨⟨Z1355,Z5712,Z1355,Z1355⟩,⟨(R u109 Z2363 109),Z7273,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318,Z5126⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5273,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1534 93),(R Z5986 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2616 113),Z7748,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5514 u42 42) u106 106),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1827,(R Z6616 u104 104),Z1827,Z1827⟩,(R u103 Z2830 103),Z4379⟩,⟨⟨(R Z1146 u70 70),Z5623,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2212,(R Z6866 u68 68),Z2212,Z2212⟩,(R u124 Z3082 124),(R (R Z4671 u42 42) u106 106)⟩,⟨⟨Z1394,Z5741,Z1394,Z1394⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7355,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3458,Z5151⟩⟩,⟨⟨⟨(R u12 Z519 12),Z5306,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1583 93),Z6170,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2708 113),Z3866⟩,⟨⟨(R Z930 u84 84),Z5538,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1865 u104 104),(R Z6751 u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u88 Z2873 88),Z4479⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5654,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u12 Z2260 12),(R (R Z7009 u70 70) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u109 (R u93 Z3147 93) 109),Z4708⟩,⟨⟨(R u12 Z1416 12),Z5774,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2509 113),Z7512,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566,Z5182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5189,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u12 Z1425 12),Z5785,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2514 113),Z7517,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3579⟩,⟨⟨Z555,Z5426,Z555,Z555⟩,⟨(R u93 Z1594 93),Z6210,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2731,Z3882⟩,⟨⟨Z936,Z5547,Z936,Z936⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6758 u68 68),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2927 113),Z4499⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5661,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7084 u71 71),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u64 Z3172 64),Z4720⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5233,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1485 93),(R (R Z5838 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),Z7552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨(R u12 Z580 12),Z5462,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1735,Z6374,Z1735,Z1735⟩,Z2772,Z4186⟩,⟨⟨(R u20 Z999 20),Z5579,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1975 u70 70),(R Z6801 u68 68),(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2990,Z4546⟩,⟨⟨Z1330,Z5694,Z1330,Z1330⟩,⟨(R u109 Z2326 109),Z7216,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3266 64),Z5103⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z5258,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u29 Z1505 29),Z5864,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2589 49),(R Z7706 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩,⟨⟨(R Z694 u16 16),Z5495,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1808 103),Z6506,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2813 u39 39),Z4327⟩,⟨⟨Z1114,Z5603,Z1114,Z1114⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6843 u68 68),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u124 Z3033 124),(R (R Z4651 u42 42) u106 106)⟩,⟨⟨Z1360,Z5719,Z1360,Z1360⟩,⟨(R u45 Z2386 45),Z7321,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3337,Z5134⟩⟩,⟨⟨⟨Z459,Z5283,Z459,Z459⟩,⟨(R u29 Z1554 29),(R (R Z6000 u68 68) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u20 Z2647 20),(R Z7797 u104 104),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5521,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,Z6638,Z1832,Z1832⟩,Z2840,Z4418⟩,⟨⟨(R Z1170 u24 24),(R (R Z5636 u42 42) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2235,(R (R Z6909 u70 70) u104 104),Z2235,Z2235⟩,(R u124 Z3093 124),Z4687⟩,⟨⟨Z1403,Z5748,Z1403,Z1403⟩,⟨(R u64 Z2452 64),(R Z7371 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3467,(R (R Z5158 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5216,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u124 Z1443 124),(R (R Z5798 u42 42) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2518 113),Z7528,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3594⟩,⟨⟨(R Z560 u76 76),Z5439,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6266,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2749,Z4143⟩,⟨⟨Z980,Z5554,Z980,Z980⟩,⟨Z1924,(R Z6768 u68 68),Z1924,Z1924⟩,(R u113 Z2939 113),Z4518⟩,⟨⟨(R u29 Z1260 29),Z5667,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2313 109),Z7177,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3206 u128 128),Z5063⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5238,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1490 93),(R (R Z5843 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2555 113),Z7582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3649⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5469,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1759 u106 106),Z6406,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2777,Z4207⟩,⟨⟨(R u20 Z1009 20),Z5586,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R Z6811 u68 68),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,(R Z3020 u60 60),Z4551⟩,⟨⟨Z1343,Z5700,Z1343,Z1343⟩,⟨(R u45 Z2332 45),Z7246,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3273 64),Z5113⟩⟩,⟨⟨⟨Z255,Z5263,Z255,Z255⟩,⟨(R u29 Z1509 29),(R (R Z5956 u68 68) u70 70),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2603 113),Z7715,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3764⟩,⟨⟨Z724,Z5501,Z724,Z724⟩,⟨Z1820,Z6536,Z1820,Z1820⟩,(R u103 Z2819 103),Z4347⟩,⟨⟨(R Z1119 u24 24),(R (R Z5610 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2133 u106 106),(R Z6850 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3038,(R (R Z4658 u42 42) u106 106)⟩,⟨⟨Z1382,Z5724,Z1382,Z1382⟩,⟨(R u109 Z2409 109),Z7326,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3434,(R (R Z5141 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5297 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1564 29),(R Z6010 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2662 124),Z7818,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5528,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1836,Z6690,Z1836,Z1836⟩,(R u64 Z2848 64),(R (R Z4443 u42 42) u106 106)⟩,⟨⟨(R u88 Z1179 88),Z5642,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2239,(R (R Z6951 u70 70) u104 104),Z2239,Z2239⟩,(R (R u124 Z3100 124) u128 128),Z4695⟩,⟨⟨Z1409,Z5756,Z1409,Z1409⟩,⟨(R u49 Z2490 49),Z7383,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5221,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1469 29),Z5805,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2523 49),(R Z7540 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨Z564,Z5449,Z564,Z564⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6282,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2756,(R (R Z4162 u42 42) u106 106)⟩,⟨⟨(R Z985 u84 84),(R (R Z5566 u42 42) u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1940,(R Z6773 u68 68),Z1940,Z1940⟩,(R Z2968 u60 60),(R (R Z4527 u42 42) u106 106)⟩,⟨⟨(R u93 Z1293 93),Z5676,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2317 109),Z7183,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211,Z5069⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5247,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1496 93),(R (R Z5849 u42 42) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2574,(R Z7607 u104 104),Z2574,Z2574⟩,Z3716⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5476,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1763 u106 106),(R Z6420 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2782,(R (R Z4227 u42 42) u106 106)⟩,⟨⟨(R u29 Z1044 29),Z5593,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R (R Z6831 u68 68) u104 104),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,(R Z3024 u60 60),Z4565⟩,⟨⟨Z1349,Z5708,Z1349,Z1349⟩,⟨(R u109 Z2357 109),(R Z7257 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3280 64),(R (R Z5120 u42 42) u106 106)⟩⟩,⟨⟨⟨Z317,(R (R Z5270 u42 42) u106 106),Z317,Z317⟩,⟨(R u93 Z1531 93),(R Z5974 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2613 113),Z7735,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3773⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5508,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1824,(R Z6572 u104 104),Z1824,Z1824⟩,(R u103 Z2827 103),Z4362⟩,⟨⟨(R u88 Z1132 88),(R (R Z5618 u42 42) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2209,(R (R Z6858 u68 68) u104 104),Z2209,Z2209⟩,Z3051,(R (R Z4667 u42 42) u106 106)⟩,⟨⟨Z1388,(R (R Z5736 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u109 Z2420 109),Z7346,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3454,Z5146⟩⟩,⟨⟨⟨Z512,Z5302,Z512,Z512⟩,⟨(R u29 Z1568 29),(R Z6018 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2677 u84 84),Z3855⟩,⟨⟨Z927,(R (R Z5535 u42 42) u106 106),Z927,Z927⟩,⟨Z1847,(R (R (R Z6723 u68 68) u70 70) u104 104),Z1847,Z1847⟩,(R u64 Z2857 64),Z4466⟩,⟨⟨(R u88 Z1229 88),Z5648,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2247,(R Z6966 u70 70),Z2247,Z2247⟩,(R u45 (R u29 Z3115 29) 45),Z4704⟩,⟨⟨Z1413,(R (R Z5770 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u113 Z2506 113),Z7495,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540,(R (R Z5177 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5228 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1476 29),Z5810,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2528 49),(R Z7544 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨(R u12 Z573 12),(R (R Z5457 u42 42) u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6357,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2768,Z4171⟩,⟨⟨(R u20 Z992 20),Z5572,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1971 u104 104),(R Z6795 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2979,Z4535⟩,⟨⟨Z1316,(R (R Z5689 u42 42) u106 106),Z1316,Z1316⟩,⟨(R u109 Z2321 109),Z7208,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3259 u128 128),(R (R Z5095 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5253,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1501 29),Z5856,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),(R Z7689 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3724⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5490 u42 42) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z6432,Z1789,Z1789⟩,Z2786,Z4246⟩,⟨⟨(R u93 Z1083 93),Z5598,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2047,(R Z6839 u68 68),Z2047,Z2047⟩,(R u124 Z3029 124),Z4606⟩,⟨⟨Z1356,Z5713,Z1356,Z1356⟩,⟨(R u109 Z2364 109),Z7309,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319,Z5127⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5276,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),(R Z5990 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2617 113),Z7749,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3811⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5516,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1828,(R Z6620 u104 104),Z1828,Z1828⟩,Z2831,Z4380⟩,⟨⟨Z1148,Z5624,Z1148,Z1148⟩,⟨Z2214,(R Z6869 u68 68),Z2214,Z2214⟩,(R u124 Z3086 124),(R (R Z4672 u42 42) u106 106)⟩,⟨⟨Z1395,Z5742,Z1395,Z1395⟩,⟨(R u109 Z2424 109),Z7357,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3460,Z5152⟩⟩,⟨⟨⟨(R u12 Z522 12),Z5308,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1590 93),Z6182,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2713 113),Z3868⟩,⟨⟨(R Z931 u84 84),Z5540,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6754 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u88 Z2879 88),(R (R Z4487 u42 42) u106 106)⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5656 u42 42) u106 106),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2273,(R (R Z7010 u70 70) u104 104),Z2273,Z2273⟩,(R u109 (R u93 Z3150 93) 109),Z4714⟩,⟨⟨(R u20 Z1418 20),Z5777,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2510 113),Z7513,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3568,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5192,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5788,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u113 Z2515 113),Z7519,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩,⟨⟨Z557,Z5429,Z557,Z557⟩,⟨(R u93 Z1595 93),Z6214,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2734,Z3891⟩,⟨⟨(R u20 Z941 20),Z5549,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u109 Z1905 109),(R Z6759 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2928 113),Z4506⟩,⟨⟨(R u88 (R Z1249 u84 84) 88),Z5662,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u45 Z2300 45),(R (R Z7087 u71 71) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3201,Z4730⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5234,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1486 93),(R (R Z5839 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),Z7554,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩,⟨⟨(R u12 Z581 12),Z5463,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1736 u42 42),Z6378,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2773,Z4187⟩,⟨⟨(R u20 Z1003 20),Z5580,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6803 u68 68),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,(R Z2997 u106 106),Z4547⟩,⟨⟨Z1333,Z5696,Z1333,Z1333⟩,⟨(R u109 Z2328 109),Z7220,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3267 64),(R (R Z5108 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5259,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u29 Z1506 29),Z5865,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2590 49),(R Z7707 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3758⟩,⟨⟨(R Z695 u16 16),Z5497,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1815,Z6510,Z1815,Z1815⟩,Z2815,Z4328⟩,⟨⟨(R Z1116 u24 24),Z5604,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2083,(R Z6845 u68 68),Z2083,Z2083⟩,(R u124 Z3034 124),(R (R Z4654 u42 42) u106 106)⟩,⟨⟨Z1362,Z5720,Z1362,Z1362⟩,⟨(R u45 Z2394 45),Z7322,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3339,Z5136⟩⟩,⟨⟨⟨(R u12 Z471 12),(R (R Z5293 u42 42) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1555 29),(R Z6002 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2649 u60 60),(R Z7798 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5525 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z6654,Z1833,Z1833⟩,Z2841,Z4426⟩,⟨⟨(R Z1172 u24 24),(R (R Z5637 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2236,(R Z6919 u70 70),Z2236,Z2236⟩,(R u124 Z3094 124),Z4691⟩,⟨⟨Z1406,Z5749,Z1406,Z1406⟩,⟨(R Z2457 u16 16),(R Z7372 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3512,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5217,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u124 Z1446 124),(R (R Z5800 u42 42) u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2519 113),(R Z7531 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨(R Z561 u76 76),Z5441,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6270,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2750,Z4146⟩,⟨⟨Z982,Z5555,Z982,Z982⟩,⟨Z1936,(R Z6770 u68 68),Z1936,Z1936⟩,Z2942,Z4519⟩,⟨⟨(R u29 Z1261 29),Z5668,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2314 109),Z7178,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3207 u128 128),(R (R Z5066 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5240 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1491 93),(R (R Z5845 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2556 113),Z7583,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3689⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5471,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1760 u106 106),Z6408,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2778,Z4211⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z5587,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R Z6812 u68 68),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,(R Z3021 u60 60),Z4552⟩,⟨⟨Z1345,Z5701,Z1345,Z1345⟩,⟨(R u45 Z2333 45),Z7248,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3274 64),Z5114⟩⟩,⟨⟨⟨Z264,Z5264,Z264,Z264⟩,⟨(R u29 Z1510 29),(R (R Z5958 u68 68) u71 71),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2604 113),Z7716,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩,⟨⟨(R Z745 u16 16),Z5502,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1821,(R Z6540 u104 104),Z1821,Z1821⟩,(R u103 Z2821 103),Z4350⟩,⟨⟨(R Z1121 u24 24),Z5611,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2189,(R Z6853 u68 68),Z2189,Z2189⟩,Z3042,(R (R Z4659 u42 42) u106 106)⟩,⟨⟨Z1383,(R (R Z5732 u42 42) u106 106),Z1383,Z1383⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7327,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3437,Z5142⟩⟩,⟨⟨⟨(R (R Z508 u76 76) u106 106),Z5298,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1565 29),(R Z6012 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u124 Z2665 124),Z3850⟩,⟨⟨Z883,Z5530,Z883,Z883⟩,⟨Z1837,Z6694,Z1837,Z1837⟩,(R u64 Z2851 64),Z4447⟩,⟨⟨(R u88 Z1181 88),Z5643,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2240,(R Z6954 u70 70),Z2240,Z2240⟩,(R (R u124 Z3101 124) u128 128),Z4696⟩,⟨⟨Z1410,Z5759,Z1410,Z1410⟩,⟨(R u49 Z2492 49),Z7490,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3533,(R (R Z5172 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5223,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1470 29),Z5806,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2524 49),(R Z7541 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨(R u12 Z567 12),Z5450,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6286,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2762,(R (R Z4163 u42 42) u106 106)⟩,⟨⟨(R Z986 u84 84),(R (R Z5568 u42 42) u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1943,(R Z6774 u68 68),Z1943,Z1943⟩,(R (R Z2970 u42 42) u60 60),Z4531⟩,⟨⟨(R u93 Z1299 93),Z5678,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2318 109),Z7202,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3216 64),Z5071⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5248,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1498 93),(R (R Z5852 u42 42) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2575,Z7612,Z2575,Z2575⟩,Z3718⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5480,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,Z2783,Z4231⟩,⟨⟨(R u93 Z1076 93),Z5594,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2041,(R Z6833 u68 68),Z2041,Z2041⟩,Z3025,(R (R Z4595 u42 42) u106 106)⟩,⟨⟨Z1350,(R (R Z5710 u42 42) u106 106),Z1350,Z1350⟩,⟨(R u109 Z2358 109),(R Z7265 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3284 64),Z5123⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z5271,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1532 93),(R Z5978 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2614 113),(R Z7741 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3794⟩,⟨⟨(R u80 Z806 80),Z5510,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1825,(R Z6608 u104 104),Z1825,Z1825⟩,Z2828,Z4366⟩,⟨⟨(R u88 Z1134 88),Z5620,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2210,(R Z6863 u68 68),Z2210,Z2210⟩,(R u124 Z3080 124),(R (R Z4668 u42 42) u106 106)⟩,⟨⟨Z1389,(R (R Z5737 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u109 Z2421 109),Z7347,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3455,Z5147⟩⟩,⟨⟨⟨(R u12 Z513 12),Z5303,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1569 29),(R Z6022 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2681,Z3856⟩,⟨⟨Z928,Z5536,Z928,Z928⟩,⟨Z1852,(R (R Z6726 u68 68) u70 70),Z1852,Z1852⟩,Z2867,Z4467⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5649,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u12 Z2249 12),(R Z6987 u70 70),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u45 (R u29 Z3121 29) 45),Z4706⟩,⟨⟨Z1414,(R (R Z5772 u42 42) u106 106),Z1414,Z1414⟩,⟨(R u113 Z2507 113),Z7496,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563,Z5179⟩⟩⟩,⟨⟨⟨⟨Z35,Z5229,Z35,Z35⟩,⟨(R u29 Z1477 29),Z5812,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2530 49),Z7546,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩,⟨⟨(R u12 Z574 12),Z5458,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2769,Z4174⟩,⟨⟨(R u20 Z993 20),Z5575,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z6798 u68 68) u104 104),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u124 Z2983 124),Z4538⟩,⟨⟨Z1327,(R (R Z5691 u42 42) u106 106),Z1327,Z1327⟩,⟨(R u109 Z2322 109),Z7209,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3260 u128 128),Z5097⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5254,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1502 29),Z5858,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),Z7692,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5492 u42 42) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1796 103),Z6434,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2787,Z4247⟩,⟨⟨Z1091,Z5599,Z1091,Z1091⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z6840 u68 68) u104 104),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u124 Z3030 124),Z4614⟩,⟨⟨Z1357,Z5715,Z1357,Z1357⟩,⟨(R u109 Z2365 109),(R Z7312 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3321,Z5129⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z5278 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1536 93),(R Z5992 u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2626,(R Z7769 u104 104),Z2626,Z2626⟩,Z3821⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5517,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1829,(R Z6624 u104 104),Z1829,Z1829⟩,(R u103 Z2832 103),Z4399⟩,⟨⟨Z1160,(R (R Z5632 u42 42) u106 106),Z1160,Z1160⟩,⟨Z2215,(R Z6871 u68 68),Z2215,Z2215⟩,(R u124 Z3087 124),Z4675⟩,⟨⟨Z1396,Z5743,Z1396,Z1396⟩,⟨Z2435,Z7363,Z2435,Z2435⟩,Z3462,Z5153⟩⟩,⟨⟨⟨Z531,Z5309,Z531,Z531⟩,⟨(R u93 Z1591 93),Z6190,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2714 113),Z3875⟩,⟨⟨(R Z932 u84 84),Z5541,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6755 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R (R Z2887 u104 104) u128 128),Z4490⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5657,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u124 Z2274 124),(R (R Z7011 u70 70) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u109 (R u93 Z3151 93) 109),Z4715⟩,⟨⟨(R u12 Z1419 12),Z5781,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2511 113),(R Z7514 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5212,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z5796 u42 42) u106 106),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u113 Z2516 113),(R Z7523 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩,⟨⟨Z558,Z5432,Z558,Z558⟩,⟨Z1604,Z6250,Z1604,Z1604⟩,Z2743,Z4123⟩,⟨⟨(R u20 Z943 20),Z5550,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6765 u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2933 113),Z4507⟩,⟨⟨Z1254,(R (R Z5665 u42 42) u106 106),Z1254,Z1254⟩,⟨(R u45 Z2304 45),(R Z7090 u71 71),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3202,Z4731⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1487 93),(R (R Z5841 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2553 113),(R Z7580 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3644⟩,⟨⟨(R u12 Z585 12),(R (R Z5466 u42 42) u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1750,Z6382,Z1750,Z1750⟩,Z2774,Z4195⟩,⟨⟨(R u20 Z1004 20),Z5582,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z2015 103),(R Z6807 u68 68),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2999,Z4548⟩,⟨⟨Z1336,Z5697,Z1336,Z1336⟩,⟨Z2329,Z7221,Z2329,Z2329⟩,(R u64 Z3268 64),Z5110⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5261 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1507 29),Z5868,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2591 49),(R Z7709 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3759⟩,⟨⟨(R u80 Z709 80),Z5498,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1818,Z6514,Z1818,Z1818⟩,(R u103 Z2816 103),Z4334⟩,⟨⟨(R Z1117 u24 24),Z5606,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z6848 u68 68) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3035 124),(R (R Z4655 u42 42) u106 106)⟩,⟨⟨Z1380,Z5721,Z1380,Z1380⟩,⟨(R u45 Z2395 45),(R Z7324 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3373,Z5137⟩⟩,⟨⟨⟨Z502,(R (R Z5294 u42 42) u106 106),Z502,Z502⟩,⟨(R u29 Z1556 29),(R Z6006 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2659 124),(R Z7800 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5526,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,Z6656,Z1834,Z1834⟩,(R u64 Z2842 64),Z4428⟩,⟨⟨(R u88 Z1175 88),Z5639,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2237,(R Z6925 u70 70),Z2237,Z2237⟩,(R u124 Z3098 124),Z4693⟩,⟨⟨Z1407,Z5752,Z1407,Z1407⟩,⟨(R u80 Z2474 80),(R Z7373 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3527,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u124 Z1452 124),(R (R Z5801 u42 42) u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2521 113),Z7534,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R Z562 u76 76),Z5442,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6276,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,Z2752,Z4147⟩,⟨⟨(R Z983 u84 84),Z5557,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1937,(R (R Z6771 u68 68) u104 104),Z1937,Z1937⟩,Z2946,Z4520⟩,⟨⟨(R u93 Z1281 93),Z5670,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2315 109),(R Z7180 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3208 u128 128),Z5067⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5245,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1493 93),(R (R Z5846 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),Z7584,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3691⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5472,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1761,Z6412,Z1761,Z1761⟩,Z2780,Z4219⟩,⟨⟨(R (R u20 Z1015 20) u24 24),Z5589,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R Z6813 u68 68),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,(R Z3022 u60 60),Z4555⟩,⟨⟨Z1347,Z5703,Z1347,Z1347⟩,⟨(R u45 Z2338 45),(R Z7249 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3278 64),Z5116⟩⟩,⟨⟨⟨Z267,Z5266,Z267,Z267⟩,⟨(R u93 Z1527 93),(R Z5962 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2605 113),Z7718,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3767⟩,⟨⟨(R Z747 u16 16),Z5504,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1822,Z6548,Z1822,Z1822⟩,Z2822,Z4352⟩,⟨⟨(R u88 Z1122 88),Z5612,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2197,(R (R Z6856 u68 68) u104 104),Z2197,Z2197⟩,Z3043,(R (R Z4660 u42 42) u106 106)⟩,⟨⟨Z1384,(R (R Z5733 u42 42) u106 106),Z1384,Z1384⟩,⟨(R u109 Z2411 109),Z7330,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3451,Z5143⟩⟩,⟨⟨⟨(R (R Z509 u76 76) u106 106),Z5299,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1566 29),(R Z6014 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 Z2668 124),Z3852⟩,⟨⟨(R u20 Z894 20),Z5531,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1838,(R (R Z6714 u68 68) u70 70),Z1838,Z1838⟩,Z2852,Z4450⟩,⟨⟨(R u88 Z1183 88),Z5645,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2241,(R Z6960 u70 70),Z2241,Z2241⟩,(R (R u124 Z3103 124) u128 128),Z4702⟩,⟨⟨Z1411,(R (R Z5768 u42 42) u106 106),Z1411,Z1411⟩,⟨(R u49 Z2496 49),(R Z7493 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3536,(R (R Z5173 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5224,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1473 29),Z5807,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2525 49),(R Z7542 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R u12 Z568 12),Z5454,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6349,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2763,Z4167⟩,⟨⟨Z988,(R (R Z5570 u42 42) u106 106),Z988,Z988⟩,⟨Z1956,(R Z6777 u68 68),Z1956,Z1956⟩,(R u124 Z2973 124),Z4533⟩,⟨⟨Z1304,(R (R Z5687 u42 42) u106 106),Z1304,Z1304⟩,⟨(R u109 Z2319 109),Z7204,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237,Z5072⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5249,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1499 93),Z5853,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2576 49),Z7618,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5488 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1773,Z6426,Z1773,Z1773⟩,Z2784,Z4235⟩,⟨⟨(R u93 Z1077 93),Z5596,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2042,(R Z6834 u68 68),Z2042,Z2042⟩,(R u124 Z3026 124),Z4599⟩,⟨⟨Z1354,Z5711,Z1354,Z1354⟩,⟨(R u109 Z2359 109),(R Z7266 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 (R Z3285 u60 60) 64),Z5125⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z5272,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1533 93),(R Z5980 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2615 113),(R Z7742 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3795⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5512,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1826,(R Z6612 u104 104),Z1826,Z1826⟩,(R u103 Z2829 103),Z4378⟩,⟨⟨(R u88 Z1136 88),Z5621,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2211,(R Z6864 u68 68),Z2211,Z2211⟩,(R u124 Z3081 124),(R (R Z4670 u42 42) u106 106)⟩,⟨⟨Z1392,Z5739,Z1392,Z1392⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7348,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3456,(R (R Z5150 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 Z518 12),Z5305,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1580 93),(R (R Z6072 u70 70) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2682 49),Z3861⟩,⟨⟨Z929,Z5537,Z929,Z929⟩,⟨Z1858,(R Z6750 u68 68),Z1858,Z1858⟩,(R u88 Z2870 88),Z4471⟩,⟨⟨(R u88 Z1231 88),Z5652,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u12 Z2251 12),(R Z6994 u70 70),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u109 (R u93 Z3141 93) 109),Z4707⟩,⟨⟨(R u20 Z1415 20),(R (R Z5773 u42 42) u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u113 Z2508 113),Z7498,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5230,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1483 29),Z5813,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2549 113),Z7547,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨(R u12 Z575 12),Z5459,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6370 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2770,Z4175⟩,⟨⟨(R u20 Z997 20),Z5576,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6799 u68 68),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,(R u124 Z2985 124),Z4539⟩,⟨⟨Z1328,(R (R Z5692 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u109 Z2324 109),Z7210,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3261 u128 128),Z5098⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1503 29),Z5859,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2586 49),Z7694,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3735⟩,⟨⟨Z671,(R (R Z5493 u42 42) u106 106),Z671,Z671⟩,⟨(R u103 Z1797 103),Z6440,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2796,Z4251⟩,⟨⟨Z1095,(R (R Z5601 u42 42) u106 106),Z1095,Z1095⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6841 u68 68),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u124 Z3031 124),Z4618⟩,⟨⟨Z1358,Z5716,Z1358,Z1358⟩,⟨(R u45 Z2383 45),Z7315,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3326,Z5132⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5279,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1552,(R Z5994 u68 68),Z1552,Z1552⟩,⟨Z2628,(R Z7770 u104 104),Z2628,Z2628⟩,Z3823⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5519,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1830,Z6630,Z1830,Z1830⟩,(R u103 Z2833 103),Z4402⟩,⟨⟨Z1167,(R (R Z5633 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2224,(R Z6878 u68 68),Z2224,Z2224⟩,(R u124 Z3088 124),Z4679⟩,⟨⟨Z1400,Z5745,Z1400,Z1400⟩,⟨(R u64 Z2443 64),Z7364,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3463,Z5155⟩⟩,⟨⟨⟨Z550,Z5312,Z550,Z550⟩,⟨(R u93 Z1592 93),(R Z6204 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2719 113),Z3880⟩,⟨⟨(R Z933 u84 84),(R (R Z5544 u42 42) u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z6756 u68 68) u104 104),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R u49 Z2895 49),Z4492⟩,⟨⟨(R u88 Z1242 88),Z5658,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u124 Z2276 124),(R Z7017 u70 70),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3158,Z4716⟩,⟨⟨(R u20 (R u12 Z1421 12) 20),Z5782,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u113 Z2512 113),Z7515,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572,Z5186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19472 ok19472)
