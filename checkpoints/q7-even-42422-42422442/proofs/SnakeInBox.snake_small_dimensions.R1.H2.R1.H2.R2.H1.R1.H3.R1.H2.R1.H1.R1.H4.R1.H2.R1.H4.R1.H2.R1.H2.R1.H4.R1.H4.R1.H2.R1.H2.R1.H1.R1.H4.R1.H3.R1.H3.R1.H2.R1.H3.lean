import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s19311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756690509505986584) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 138001997414448) (lf 61026049777679) (lf 61026049777679)) (lf 103366625961301253300994070) (lf 69826975227999)) (node (node (lf 112711552966797) (lf 918833285130780702) (lf 112711552966797) (lf 112711552966797)) (node (lf 1405158271937331252) (lf 1130537662861443182) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 16980353181) (lf 3244337)) (node (node (lf 963870385950048390) (lf 8265006131814288850990) (lf 963870385950048390) (lf 963870385950048390)) (lf 8523341855) (lf 197919140266084) (lf 3228009)) (node (node (lf 417827) (lf 1130522263121756172) (lf 417827) (lf 417827)) (lf 59929625468997) (lf 16980549813) (lf 116553870237726))) (node (node (node (lf 4630618117) (lf 954855490180513816) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 1130534360702631992) (lf 3691421747) (lf 3691421747)) (lf 53332287348821) (lf 17249067261)) (node (node (lf 3288457225) (lf 1144037459110920222) (lf 3288457225) (lf 3288457225)) (node (lf 106115288604825) (lf 7969930266636251168782) (lf 106115288604825) (lf 106115288604825)) (lf 6510288977) (lf 3178821)) (node (node (lf 101715094462613) (lf 8265096213702441074752) (lf 101715094462613) (lf 101715094462613)) (lf 140750441922748) (lf 15906726061) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 1130533258372415502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449698375) (lf 16577880247) (lf 139649252048931))) (node (node (node (lf 4764917767) (lf 9298077831044803428376) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 1130517868967493702) (lf 64325255864341) (lf 64325255864341)) (lf 1777817) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 918839888374759488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2056383) (lf 1990891) (lf 3359055)) (node (node (lf 221195) (lf 137999849668635) (lf 221195) (lf 221195)) (lf 14295867589) (lf 16040943791) (lf 702645109250031640)) (node (node (lf 101716168335525) (lf 1130534358286712852) (lf 101716168335525) (lf 101716168335525)) (lf 16309215443) (lf 17248985305) (lf 918834384642531382))) (node (node (node (lf 10268778631) (lf 8265060165114212745244) (lf 10268778631) (lf 10268778631)) (node (lf 65424767508503) (lf 1153059507275825232) (lf 65424767508503) (lf 65424767508503)) (lf 2056395) (lf 3490079)) (node (node (lf 1237015) (lf 1144052855092527228) (lf 1237015) (lf 1237015)) (lf 16980123837) (lf 7449944167) (lf 3440987)) (node (node (lf 4362330137) (lf 137997836943368) (lf 4362330137) (lf 4362330137)) (lf 14564237449) (lf 16577880275) (lf 85766403506204)) (node (node (lf 59926672416781) (lf 1130538756467507222) (lf 59926672416781) (lf 59926672416781)) (lf 8117540287063797563540) (lf 2056427) (lf 954875276826345539)))) (node (node (node (node (lf 548871) (lf 92369177526296) (lf 548871) (lf 548871)) (node (lf 855780147877691534) (lf 138004547862576) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311441649815) (lf 115457101795695841518534718)) (node (node (lf 3154370575) (lf 864791188308672542) (lf 3154370575) (lf 3154370575)) (node (lf 106115288719541) (lf 1153059509825962102) (lf 106115288719541) (lf 106115288719541)) (lf 6510338079) (lf 3359031)) (node (node (lf 31337759301641) (lf 7527136372163099492404) (lf 31337759301641) (lf 31337759301641)) (lf 12819292335) (lf 7449976939) (lf 3195245)) (node (node (lf 1466531) (lf 1130537656284774412) (lf 1466531) (lf 1466531)) (lf 100344827885064449117683724) (lf 9298262528114529304756) (lf 123158389325854))) (node (node (node (lf 10000375941) (lf 6641611576436974796824) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 891820486613844036) (lf 12148170899) (lf 12148170899)) (lf 1549287205854937112) (lf 17249067201)) (node (node (lf 106505) (lf 918829992770109486) (lf 106505) (lf 106505)) (node (lf 499763) (lf 9445624760937472376854) (lf 499763) (lf 499763)) (lf 141302345441489) (lf 3293509)) (node (node (lf 119309428007063) (lf 9371909865326282195008) (lf 119309428007063) (lf 119309428007063)) (lf 581699) (lf 16980484301) (lf 3391869)) (node (node (lf 10847144907794593103878) (lf 1152999578523361294) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12322920488879004368910) (lf 16577781975) (lf 963864884029186092))) (node (node (node (lf 11208302727) (lf 810733698323562524) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 1130533262130511942) (lf 134702322573461) (lf 134702322573461)) (lf 104576584825608356753915930) (lf 3449251)) (node (node (lf 86321931657363) (lf 1144019869743693888) (lf 86321931657363) (lf 86321931657363)) (lf 2056363) (lf 7852597349) (lf 3375445)) (node (node (lf 1286173) (lf 138005219033115) (lf 1286173) (lf 1286173)) (lf 12027736550504384708614) (lf 140203773452463) (lf 819738699561877528)) (node (node (lf 101166412513444) (lf 1130494776001740822) (lf 101166412513444) (lf 101166412513444)) (lf 64327403610181) (lf 140753999134936) (lf 954870336271843392))) (node (node (node (lf 756688309476966532) (lf 123156577386526) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101717107859607) (lf 1130537661385048152) (lf 101717107859607) (lf 101717107859607)) (lf 6510321741) (lf 3260711)) (node (node (lf 47832447049751) (lf 8265006130714777223212) (lf 47832447049751) (lf 47832447049751)) (lf 12684992669) (lf 7449927719) (lf 3318163)) (node (node (lf 6510092319) (lf 1130538755527983112) (lf 6510092319) (lf 6510092319)) (lf 114362498449544) (lf 2007157) (lf 954848888547205148)) (node (node (lf 95119232770189) (lf 1130511269750145062) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834291348) (lf 68727329366077) (lf 1144026463994478659)))) (node (node (node (node (lf 1138823) (lf 864774695634059288) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 140754333728816) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804116066455) (lf 9445881521099197104318)) (node (node (lf 95667109314694) (lf 963875879145439262) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953526455) (lf 7305793433487435923464) (lf 12953526455) (lf 12953526455)) (lf 1040479) (lf 3359035)) (node (node (lf 31337759285257) (lf 8265006136212335362102) (lf 31337759285257) (lf 31337759285257)) (lf 1581121) (lf 1941613) (lf 3482023)) (node (node (lf 99517145063557) (lf 137998239137806) (lf 99517145063557) (lf 99517145063557)) (lf 130306155323533) (lf 65428660084791) (lf 112161460944931))) (node (node (node (lf 13221666949) (lf 9371756720948718764056) (lf 13221666949) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 1130522266879852612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1777879) (lf 17249050849)) (node (node (lf 663565) (lf 918833291304992820) (lf 663565) (lf 663565)) (node (lf 417819) (lf 1108015258624950320) (lf 417819) (lf 417819)) (lf 1153045214430691536) (lf 3260743)) (node (node (lf 828746454143238280) (lf 8265096220299510841420) (lf 828746454143238280) (lf 828746454143238280)) (lf 1630403) (lf 139104127590573) (lf 3506557)) (node (node (lf 127005338443943) (lf 137998641790996) (lf 127005338443943) (lf 127005338443943)) (lf 794705) (lf 140204310323415) (lf 878307492130979886))) (node (node (node (lf 13355835527) (lf 864783497901375516) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 1153059506604736582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056413) (lf 3293449)) (node (node (lf 86321931657349) (lf 963886879764824148) (lf 86321931657349) (lf 86321931657349)) (lf 4362575917) (lf 7852564549) (lf 3539285)) (node (node (lf 990895282651873428) (lf 1130485978969063432) (lf 990895282651873428) (lf 990895282651873428)) (lf 14027382981) (lf 17248919761) (lf 918817891968114712)) (node (node (lf 3154485291) (lf 1130511268676403222) (lf 3154485291) (lf 3154485291)) (lf 102762974726248130400632900) (lf 140753998905528) (lf 1008911880586788928))) (node (node (node (lf 13624270987) (lf 864785690750451742) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 138004547862632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369933) (lf 3391789)) (node (node (lf 100615582834823) (lf 7084360467899201519662) (lf 100615582834823) (lf 100615582834823)) (lf 4362592303) (lf 16577847527) (lf 3490145)) (node (node (lf 794653) (lf 1130485979237498892) (lf 794653) (lf 794653)) (lf 1663051) (lf 13724936101522781798484) (lf 11275624478)) (node (node (lf 1062952877763674276) (lf 137999850209318) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 65426915254343) (lf 114852565098911132447113276) (lf 1144030862041055299)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134990677302820888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 1130517868027969592) (lf 4362477615) (lf 4362477615)) (lf 9076770979996205891734) (lf 70927023841345)) (node (node (lf 11678113926) (lf 1008918473160097822) (lf 11678113926) (lf 11678113926)) (node (lf 12953526453) (lf 6789068429939049660430) (lf 12953526453) (lf 12953526453)) (lf 17114603743) (lf 3375425)) (node (node (lf 5972893705) (lf 7822338327135587500096) (lf 5972893705) (lf 5972893705)) (lf 96718788228421268288241712) (lf 13429788191944845590604) (lf 3162487)) (node (node (lf 125905692565637) (lf 1130517865209397262) (lf 125905692565637) (lf 125905692565637)) (lf 8707854107422429315212) (lf 13798732086116386390070) (lf 117660831776854))) (node (node (node (lf 4764803079) (lf 7896071238244798824472) (lf 4764803079) (lf 4764803079)) (node (lf 29140480991253) (lf 1130537660042870852) (lf 29140480991253) (lf 29140480991253)) (lf 14564368537) (lf 2105569)) (node (node (lf 5436219401) (lf 963870387090407478) (lf 5436219401) (lf 5436219401)) (node (lf 1548459) (lf 9076689904751377694788) (lf 1548459) (lf 1548459)) (lf 942187) (lf 3391821)) (node (node (lf 972878684850667656) (lf 9372081019704308629600) (lf 972878684850667656) (lf 972878684850667656)) (lf 46734412128261) (lf 7449960495) (lf 3441023)) (node (node (lf 8486322024707362447522) (lf 1130517865612050452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1843409) (lf 16577896665) (lf 918833285130903604))) (node (node (node (lf 7305658333200028598407) (lf 8264925057125391384604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424645268) (lf 1130533262801600592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 3359007)) (node (node (lf 99516339626117) (lf 1135024765116842070) (lf 99516339626117) (lf 99516339626117)) (lf 8389107757) (lf 16443547845) (lf 3211609)) (node (node (lf 2080612377) (lf 1130511267736879112) (lf 2080612377) (lf 2080612377)) (lf 14027382921) (lf 17181802704) (lf 1008889885857701912)) (node (node (lf 15772016811) (lf 137998776467478) (lf 15772016811) (lf 15772016811)) (lf 134704738771141) (lf 1040507) (lf 1135014321366990912))) (node (node (node (lf 95118293049483) (lf 1008901980485435422) (lf 95118293049483) (lf 95118293049483)) (node (lf 1515577) (lf 140754333728872) (lf 1515577) (lf 1515577)) (lf 16980353237) (lf 3359023)) (node (node (lf 819738705199775878) (lf 9371756733043346669614) (lf 819738705199775878) (lf 819738705199775878)) (lf 4228309023) (lf 16577781927) (lf 3309923)) (node (node (lf 6510092313) (lf 1130511268005314572) (lf 6510092313) (lf 6510092313)) (lf 1679437) (lf 16443662549) (lf 105564055535646)) (node (node (lf 26941189316623) (lf 1130538757541249062) (lf 26941189316623) (lf 26941189316623)) (lf 65426781003799) (lf 9445872513899808129212) (lf 1135030259721961539))))) (node (node (node (node (node (lf 155653) (lf 7084252369413516525592) (lf 155653) (lf 155653)) (node (lf 91276186993368266130636814) (lf 138002668585008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 103367511432038939215151126) (lf 69826975227967)) (node (node (lf 918820095354028164) (lf 1008905279020367902) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1405154423445291032) (lf 1130538762373087342) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 6510338135) (lf 3391797)) (node (node (lf 1253401) (lf 9298023799943902789678) (lf 1253401) (lf 1253401)) (lf 12953575607) (lf 197919140266084) (lf 3260777)) (node (node (lf 1351843) (lf 137998105378828) (lf 1351843) (lf 1351843)) (lf 59928551661581) (lf 16443547861) (lf 117653516083230))) (node (node (node (lf 4630683653) (lf 1008898685709058072) (lf 4630683653) (lf 4630683653)) (node (lf 3557187603) (lf 1130537659237564472) (lf 3557187603) (lf 3557187603)) (lf 48934106603545) (lf 141304359002305)) (node (node (lf 401423) (lf 1144052852273938462) (lf 401423) (lf 401423)) (node (lf 12953526441) (lf 9002983963562884136974) (lf 12953526441) (lf 12953526441)) (lf 8657838169) (lf 3195205)) (node (node (lf 119307280507029) (lf 9298113881832055013440) (lf 119307280507029) (lf 119307280507029)) (lf 140750441922744) (lf 139104127639725) (lf 3187075)) (node (node (lf 1368103) (lf 1071941932995690510) (lf 1368103) (lf 1368103)) (lf 7449665551) (lf 17114783975) (lf 810742495423397932))) (node (node (node (lf 4765048839) (lf 8265105198911463276568) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 972886377069330459) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 761931) (lf 3285391)) (node (node (lf 1220629) (lf 954868685393788992) (lf 1220629) (lf 1220629)) (lf 1466539) (lf 8929278100447367282850) (lf 3408207)) (node (node (lf 1286299) (lf 138001863180315) (lf 1286299) (lf 1286299)) (lf 15369609413) (lf 17114718439) (lf 89620398456856)) (node (node (lf 92919941079177) (lf 1130537656821645332) (lf 92919941079177) (lf 92919941079177)) (lf 14430134419) (lf 17248985273) (lf 1008906378532118582))) (node (node (node (lf 92919001325701) (lf 9298167905236374257692) (lf 92919001325701) (lf 92919001325701)) (node (lf 65424633159703) (lf 138003205652568) (lf 65424633159703) (lf 65424633159703)) (lf 9224371956932425629850) (lf 3522847)) (node (node (lf 30238650343447) (lf 8264925065921484406828) (lf 30238650343447) (lf 30238650343447)) (lf 12685058221) (lf 7986815079) (lf 3473755)) (node (node (lf 6509813785) (lf 1130533257969762312) (lf 6509813785) (lf 6509813785)) (lf 14564335753) (lf 16577880243) (lf 819740898585133084)) (node (node (lf 90671650296583557193433100) (lf 1153003976569872406) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 9003002018649834406036) (lf 2072701) (lf 963882476215304259)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702701744472088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 138004682096688) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804250415255) (lf 9445881521099734106334)) (node (node (lf 253967) (lf 1008906378532012062) (lf 253967) (lf 253967)) (node (lf 101717107974297) (lf 630578717843881992) (lf 101717107974297) (lf 101717107974297)) (lf 778327) (lf 3424567)) (node (node (lf 48932092846103) (lf 8265006135112823734324) (lf 48932092846103) (lf 48932092846103)) (lf 17114325175) (lf 16040960235) (lf 3244397)) (node (node (lf 1351717) (lf 1153059502712422412) (lf 1351717) (lf 1351717)) (lf 100344827939109294114947084) (lf 2023543) (lf 138546787147806))) (node (node (node (lf 11074117765) (lf 6715398552731947221016) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 1130512371275055172) (lf 16308936883) (lf 16308936883)) (lf 1549291054346977304) (lf 17249067201)) (node (node (lf 3288440841) (lf 963865989043896366) (lf 3288440841) (lf 3288440841)) (node (lf 499739) (lf 9445669796933746163734) (lf 499739) (lf 499739)) (lf 1013431976714764496) (lf 3342661)) (node (node (lf 101715094446217) (lf 9298167925027583557696) (lf 101715094446217) (lf 101715094446217)) (lf 614467) (lf 16980484269) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 1153059502846640142) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1712209) (lf 16577781943) (lf 1008900880973979692))) (node (node (node (lf 13355786375) (lf 864776894657314844) (lf 13355786375) (lf 13355786375)) (node (lf 101716973625493) (lf 1130534361642156102) (lf 101716973625493) (lf 101716973625493)) (lf 1827037) (lf 3482023)) (node (node (lf 99516071190675) (lf 954875282463555660) (lf 99516071190675) (lf 99516071190675)) (lf 2056347) (lf 7047258181) (lf 3391829)) (node (node (lf 1946329101) (lf 1130480481410842632) (lf 1946329101) (lf 1946329101)) (lf 15503909063) (lf 1144045712696983726) (lf 864780748853870616)) (node (node (lf 828755251310133384) (lf 137998776008726) (lf 828755251310133384) (lf 828755251310133384)) (lf 48933972254741) (lf 140753999134904) (lf 963875879145463872))) (node (node (node (lf 1138699) (lf 139649252048926) (lf 1138699) (lf 1138699)) (node (lf 135802102669479) (lf 1130538760896692312) (lf 135802102669479) (lf 135802102669479)) (lf 8389402717) (lf 3309863)) (node (node (lf 84023517546404981246148614) (lf 9298023798844391161900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16980091053) (lf 7986798663) (lf 3375457)) (node (node (lf 237593) (lf 1153059502443986952) (lf 237593) (lf 237593)) (lf 118760544960648) (lf 68727329415253) (lf 1008892084880957468)) (node (node (lf 130303739125901) (lf 1130512369261789222) (lf 130303739125901) (lf 130303739125901)) (lf 1761367) (lf 114852675792889672658419772) (lf 963886874261880899)))) (node (node (node (node (lf 1204359) (lf 918817891967811608) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 882806690289319992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (node (lf 9597698182) (lf 1008911876090232862) (lf 9597698182) (lf 9597698182)) (node (lf 101717107875993) (lf 9076861008551869251592) (lf 101717107875993) (lf 101717107875993)) (lf 778271) (lf 3391803)) (node (node (lf 48929945329673) (lf 9371810780636921724982) (lf 48929945329673) (lf 48929945329673)) (lf 4362543153) (lf 68726792478797) (lf 3195253)) (node (node (lf 125906229469349) (lf 1130504671069667342) (lf 125906229469349) (lf 125906229469349)) (lf 130305886822541) (lf 69826975162423) (lf 112163273637964))) (node (node (node (lf 13221798021) (lf 7084369463003828371480) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 138001863475268) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 17249050817)) (node (node (lf 5436219405) (lf 954862088324022324) (lf 5436219405) (lf 5436219405)) (node (lf 94905178124558540946620442) (lf 7305793459875714990136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 843877) (lf 3293511)) (node (node (lf 972861642219094152) (lf 9298113888429124780108) (lf 972861642219094152) (lf 972861642219094152)) (lf 1728707) (lf 9298226494919463764140) (lf 3359103)) (node (node (lf 127005875314855) (lf 1130504671472320532) (lf 127005875314855) (lf 127005875314855)) (lf 6510223437) (lf 140204310192311) (lf 954870335063883822))) (node (node (node (lf 11208417415) (lf 1008898685977493532) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 972891874627551259) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810587) (lf 3326217)) (node (node (lf 99516339658901) (lf 1008922876038611028) (lf 99516339658901) (lf 99516339658901)) (lf 8389140541) (lf 16443613413) (lf 3359063)) (node (node (lf 990895282651873420) (lf 1130494775062216712) (lf 990895282651873420) (lf 990895282651873420)) (lf 14564253893) (lf 17181819116) (lf 954846689523949592)) (node (node (lf 11745468587) (lf 1130512368188047382) (lf 11745468587) (lf 11745468587)) (lf 102762089264516544363790356) (lf 140753864687800) (lf 1008911876090257472))) (node (node (node (lf 7453250302387237781643) (lf 1008900880973791262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925142) (lf 138004682096744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980386013) (lf 3440941)) (node (node (lf 118207768879239) (lf 7527082325669036064814) (lf 118207768879239) (lf 118207768879239)) (lf 4362592287) (lf 16040911047) (lf 3514795)) (node (node (lf 6510092317) (lf 1130494775330652172) (lf 6510092317) (lf 6510092317)) (lf 630859) (lf 13724936101522781798452) (lf 94562496643102)) (node (node (lf 1062952877763674252) (lf 1130533259983028262) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 48934106488855) (lf 9445872513900345131228) (lf 1008923970718318659)))) (node (node (node (node (lf 1089541) (lf 1143997876691779608) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 1130522266074546232) (lf 4362477613) (lf 4362477613)) (lf 9076798002144061472918) (lf 70927023611969)) (node (node (lf 95667109314694) (lf 1008922871206674462) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973658265) (lf 9445408583757311688718) (lf 101716973658265) (lf 101716973658265)) (lf 17114587351) (lf 3408193)) (node (node (lf 5973155865) (lf 8265060184905422045248) (lf 5973155865) (lf 5973155865)) (lf 106115624304824) (lf 13429788191944845590572) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 972855590743400462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7449747527) (lf 13798700558169410289718) (lf 123156577386531))) (node (node (node (lf 2617368583) (lf 8265006119719660945432) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 1130538759554515012) (lf 64324987412517) (lf 64324987412517)) (lf 14564368537) (lf 2105537)) (node (node (lf 663601) (lf 1008906383364194358) (lf 663601) (lf 663601)) (node (lf 2056381) (lf 9445624786226239815748) (lf 2056381) (lf 2056381)) (lf 942147) (lf 3440973)) (node (node (lf 972878684850651272) (lf 137997836312584) (lf 972878684850651272) (lf 972878684850651272)) (lf 11953940565911115702338) (lf 69826438291503) (lf 3473791)) (node (node (lf 8486285992611741450374) (lf 1130522263658627092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839167571) (lf 17249001689) (lf 963869282075697204))) (node (node (node (lf 1122313) (lf 7822284264148849655836) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1130534362313244752) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 3408159)) (node (node (lf 117108525670533) (lf 1144031964371599446) (lf 117108525670533) (lf 117108525670533)) (lf 12953559221) (lf 16443547813) (lf 3277145)) (node (node (lf 253981) (lf 1130512367248523272) (lf 253981) (lf 253981)) (lf 14564253833) (lf 7986913395) (lf 1008913529116033048)) (node (node (lf 8633859947400709554314) (lf 1130533258909286422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 134704738771093) (lf 2072827) (lf 1144019866924613667))) (node (node (node (lf 112710479093899) (lf 1135002771930857502) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737953558581) (lf 1130534364192292972) (lf 35737953558581) (lf 35737953558581)) (lf 14832803997) (lf 3408175)) (node (node (lf 963870386017198226) (lf 7084369475098456277038) (lf 963870386017198226) (lf 963870386017198226)) (lf 8523341879) (lf 15503777959) (lf 3342691)) (node (node (lf 794689) (lf 1130512367516958732) (lf 794689) (lf 794689)) (lf 59928551710789) (lf 16443662517) (lf 105557613084702)) (node (node (lf 61026184060967) (lf 1153059504457252902) (lf 61026184060967) (lf 61026184060967)) (lf 65427317907527) (lf 9335178535360133824700) (lf 1144037459110920259))))) (node (node (node (node (node (lf 286725) (lf 8264843990133075312664) (lf 286725) (lf 286725)) (node (lf 91277957943850287122169870) (lf 138003205521456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 103367511432038389123694614) (lf 115457138711704186634616894)) (node (node (lf 918828891447050372) (lf 1135006070465789982) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405158271937331224) (lf 1153059509289091182) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 794719) (lf 3424565)) (node (node (lf 48929945346069) (lf 9371810776238875213870) (lf 48929945346069) (lf 48929945346069)) (lf 12953575599) (lf 24160051302) (lf 3309929)) (node (node (lf 1368227) (lf 1130533258238197772) (lf 1368227) (lf 1368227)) (lf 100344827939109294114947140) (lf 16443547829) (lf 123156241842206))) (node (node (node (lf 9463472261) (lf 1134999475275661336) (lf 9463472261) (lf 9463472261)) (node (lf 7717953587) (lf 1130538758749208632) (lf 7717953587) (lf 7717953587)) (lf 53332287348761) (lf 2105599)) (node (node (lf 663567) (lf 918828893258481708) (lf 663567) (lf 663567)) (node (lf 12953526425) (lf 9076861011850404134926) (lf 12953526425) (lf 12953526425)) (lf 8657838161) (lf 3227973)) (node (node (lf 101715094462601) (lf 9371900858127027437632) (lf 101715094462601) (lf 101715094462601)) (lf 140750441906360) (lf 16980484325) (lf 3219847)) (node (node (lf 10846928735012479320070) (lf 1130534357884059662) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12322848423588385046542) (lf 17114783959) (lf 864785690951942188))) (node (node (node (lf 9597689991) (lf 9372080980121890029592) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 1130522267014070342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761883) (lf 3293443)) (node (node (lf 46732801155093) (lf 1008911880922333248) (lf 46732801155093) (lf 46732801155093)) (lf 2056371) (lf 1876069) (lf 3457359)) (node (node (lf 1269907) (lf 138002668584987) (lf 1269907) (lf 1269907)) (lf 8412670172895966150788) (lf 16040911023) (lf 83567380250648)) (node (node (lf 101716168335497) (lf 1130538756333289492) (lf 101716168335497) (lf 101716168335497)) (lf 1744981) (lf 16443449529) (lf 918839882200670272))) (node (node (node (lf 10268778629) (lf 95668786282526) (lf 10268778629) (lf 10268778629)) (node (lf 93696104730989123407855638) (lf 1130533263338471512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810525) (lf 3162407)) (node (node (lf 47832447000599) (lf 7084360466799689891884) (lf 47832447000599) (lf 47832447000599)) (lf 12685058205) (lf 7047274567) (lf 3490139)) (node (node (lf 532511) (lf 1130534357481406472) (lf 532511) (lf 532511)) (lf 118761216065732) (lf 16309182643) (lf 864776894858919964)) (node (node (lf 90673421238059478307651620) (lf 137999849750566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9002984002601856041108) (lf 70926889558125) (lf 1008918473160097859)))) (node (node (node (node (lf 1106053) (lf 783709901133430808) (lf 1106053) (lf 1106053)) (node (lf 1071952929991475342) (lf 138005084799024) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 118211661586583) (lf 9445881521099734106302)) (node (node (lf 385039) (lf 918839882200645662) (lf 385039) (lf 385039)) (node (lf 12416639157) (lf 7674476113383164837896) (lf 12416639157) (lf 12416639157)) (lf 8523604055) (lf 3178809)) (node (node (lf 3825410069) (lf 9298023803242437673012) (lf 3825410069) (lf 3825410069)) (lf 17114325167) (lf 15906726059) (lf 3309933)) (node (node (lf 99517413531813) (lf 1130485979371716622) (lf 99517413531813) (lf 99517413531813)) (lf 100344827939107644646129676) (lf 69826975260759) (lf 139646432993310))) (node (node (node (lf 13221601413) (lf 7084333434206809341976) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 1130517868833275972) (lf 12282388627) (lf 12282388627)) (lf 14564384981) (lf 141304358772929)) (node (node (lf 5435924489) (lf 1135002774884286510) (lf 5435924489) (lf 5435924489)) (node (lf 1007677) (lf 7305793448880598712356) (lf 1007677) (lf 1007677)) (lf 1153045214564942040) (lf 3162439)) (node (node (lf 119307280490633) (lf 9371954901322555981888) (lf 119307280490633) (lf 119307280490633)) (lf 680003) (lf 15906480301) (lf 3441021)) (node (node (lf 100617059377319) (lf 1130485979774369812) (lf 100617059377319) (lf 100617059377319)) (lf 6510223437) (lf 16577650871) (lf 1144008871808360492))) (node (node (node (lf 10134610055) (lf 1008892084880654364) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025317) (lf 1130537660177088582) (lf 134702591025317) (lf 134702591025317)) (lf 1810643) (lf 3547567)) (node (node (lf 117108257235091) (lf 1008918477992099916) (lf 117108257235091) (lf 117108257235091)) (lf 9224227824150015983770) (lf 7852630117) (lf 3424597)) (node (node (lf 846763051944411276) (lf 1130481580922486792) (lf 846763051944411276) (lf 846763051944411276)) (lf 14430036103) (lf 16040960209) (lf 864774695835664408)) (node (node (lf 101166412513416) (lf 1130504671606538262) (lf 101166412513416) (lf 101166412513416)) (lf 64327403610133) (lf 1153056760913395896) (lf 963877535526600768))) (node (node (node (lf 9597722763) (lf 783720896249823262) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1153040260453589080) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3326247)) (node (node (lf 100615582834835) (lf 9371810775139363586092) (lf 100615582834835) (lf 100615582834835)) (lf 16980091037) (lf 7986798631) (lf 3408225)) (node (node (lf 6509797401) (lf 1130481581190922252) (lf 6509797401) (lf 6509797401)) (lf 118761216065672) (lf 68727329415221) (lf 1134992876326379548)) (node (node (lf 130303739076749) (lf 1130517866820010022) (lf 130303739076749) (lf 130303739076749)) (lf 48934106587207) (lf 114852675792889672658288700) (lf 1008922871206674499)))) (node (node (node (node (lf 1204363) (lf 963853888912605208) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 1130511270958104632) (lf 35737416622125) (lf 35737416622125)) (lf 8191327264458147414166) (lf 2105473)) (node (node (lf 95667109314694) (lf 1135012667535654942) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639129) (lf 936825693676109836) (lf 12416639129) (lf 12416639129)) (lf 8523603999) (lf 3506491)) (node (node (lf 48932092846101) (lf 9371954895824997842998) (lf 48932092846101) (lf 48932092846101)) (lf 70922862534705) (lf 68726792478765) (lf 3277173)) (node (node (lf 125905424130181) (lf 1130511268139532302) (lf 125905424130181) (lf 125905424130181)) (lf 8707854109071898132676) (lf 69826975031351) (lf 116559507521571))) (node (node (node (lf 1543577607) (lf 7896026202248525037592) (lf 1543577607) (lf 1543577607)) (node (lf 31339638579237) (lf 1130533261996294212) (lf 31339638579237) (lf 31339638579237)) (lf 14564384921) (lf 17249050849)) (node (node (lf 401417) (lf 1008905283852566580) (lf 401417) (lf 401417)) (node (lf 1564861) (lf 7969885260326791331908) (lf 1564861) (lf 1564861)) (lf 942183) (lf 3342663)) (node (node (lf 972878684850667668) (lf 9372081008709192351820) (lf 972878684850667668) (lf 972878684850667668)) (lf 1613893) (lf 1957999) (lf 3383707)) (node (node (lf 100617059360903) (lf 1130511268542185492) (lf 100617059360903) (lf 100617059360903)) (lf 1712333) (lf 9372058511608756486326) (lf 1008901980485607470))) (node (node (node (lf 13355901063) (lf 8264916049926136627228) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 1130522267685158992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827027) (lf 3195157)) (node (node (lf 117108525703317) (lf 1135023665605214292) (lf 117108525703317) (lf 117108525703317)) (lf 4094074925) (lf 15906676933) (lf 3408215)) (node (node (lf 8117414155484147122316) (lf 137997836484616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13356277897) (lf 15973843152) (lf 963853888912908312)) (node (node (lf 11611234443) (lf 1130517865746268182) (lf 11611234443) (lf 11611234443)) (lf 102762974726248130400632852) (lf 2056315) (lf 1008913531800387648))) (node (node (node (lf 1155085) (lf 810743593928343582) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 138005084799080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101304989) (lf 3457325)) (node (node (lf 118209782161559) (lf 7822230230848925761582) (lf 118209782161559) (lf 118209782161559)) (lf 8523358271) (lf 16040911015) (lf 3162467)) (node (node (lf 532505) (lf 137998104920076) (lf 532505) (lf 532505)) (lf 7181279307) (lf 13724904574675183108148) (lf 95662008287262)) (node (node (lf 8707709974640019669132) (lf 1130534359494672422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426915254295) (lf 9445872513900345131196) (lf 1135024762163740739)))) (node (node (node (node (lf 1409359877) (lf 783718704340123672) (lf 1409359877) (lf 1409359877)) (node (lf 1369129474381430828) (lf 138001058168888) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9076798001593970114710) (lf 70926889394241)) (node (node (lf 3288457229) (lf 1008923970718318622) (lf 3288457229) (lf 3288457229)) (node (lf 12416622761) (lf 828740400520232974) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 3522881)) (node (node (lf 48932092846089) (lf 9298077853035035983936) (lf 48932092846089) (lf 48932092846089)) (lf 1153027620231151800) (lf 13429720636300764741676) (lf 3277175)) (node (node (lf 8412490009117514285188) (lf 1130522263255973902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5436399631) (lf 17114783987) (lf 123156577935456))) (node (node (node (lf 4764852231) (lf 9298023787849274884120) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412501) (lf 1153029265336860699) (lf 64324987412501) (lf 64324987412501)) (lf 1843417) (lf 17248821441)) (node (node (lf 10134659219) (lf 1135007172930797622) (lf 10134659219) (lf 10134659219)) (lf 1564851) (lf 106994141370981130044981282) (lf 3457357)) (node (node (lf 253979) (lf 137998641618964) (lf 253979) (lf 253979)) (lf 11953940561512599404548) (lf 8523735087) (lf 3506559)) (node (node (lf 8486322021408760414342) (lf 137998642249748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14430150867) (lf 17249001657) (lf 1008905279020490804))) (node (node (node (lf 1188963496369373188) (lf 8265006121918684200988) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31339772698647) (lf 1130537660848177232) (lf 31339772698647) (lf 31339772698647)) (lf 2056403) (lf 3440927)) (node (node (lf 117110136348821) (lf 1135030262674980960) (lf 117110136348821) (lf 117110136348821)) (lf 12953559213) (lf 15369543845) (lf 3359067)) (node (node (lf 6509813789) (lf 1130517864806744072) (lf 6509813789) (lf 6509813789)) (lf 14564335813) (lf 16577896691) (lf 1134990677303123992)) (node (node (lf 1417261) (lf 1130534358420930582) (lf 1417261) (lf 1417261)) (lf 134704470204565) (lf 2089211) (lf 1144019866924638272))) (node (node (node (lf 95118293049477) (lf 1144009971319816222) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953558553) (lf 1130537662727225452) (lf 35737953558553) (lf 35737953558553)) (lf 16980353229) (lf 3457327)) (node (node (lf 7896026202252887867526) (lf 7896026214343152943150) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4228243487) (lf 197919140266084) (lf 3178857)) (node (node (lf 319523) (lf 1130517865075179532) (lf 319523) (lf 319523)) (lf 59928820162629) (lf 16980549861) (lf 107215269134366)) (node (node (lf 61026184060943) (lf 138001057775664) (lf 61026184060943) (lf 61026184060943)) (lf 65426780905495) (lf 2089087) (lf 1144052852273938499))))) (node (node (node (node (node (lf 155655) (lf 9297861658262689251352) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 16845176880) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415303) (lf 115457138711704186097745982)) (node (node (lf 1171471) (lf 1144013269854748702) (lf 1171471) (lf 1171471)) (node (lf 1405158271937314840) (lf 1130538762775740532) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 8523620447) (lf 3522869)) (node (node (lf 1677910025) (lf 7084369478396991160372) (lf 1677910025) (lf 1677910025)) (lf 17114341567) (lf 24160051300) (lf 3342697)) (node (node (lf 1400995) (lf 1130534357749841932) (lf 1400995) (lf 1400995)) (lf 100344237589254090412032012) (lf 16443416757) (lf 123151745310750))) (node (node (node (lf 11074084997) (lf 1144006674530418712) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 1153059505665212472) (lf 12282405043) (lf 12282405043)) (lf 53332287332377) (lf 17249067233)) (node (node (lf 5436219407) (lf 954857690277511212) (lf 5436219407) (lf 5436219407)) (node (lf 12416524441) (lf 9445615753738217619478) (lf 12416524441) (lf 12416524441)) (lf 106390194929471084095537232) (lf 3260741)) (node (node (lf 119307280507017) (lf 8265105220901695832128) (lf 119307280507017) (lf 119307280507017)) (lf 565315) (lf 15906676909) (lf 3375485)) (node (node (lf 10847144912193109418018) (lf 1130538755930636302) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 12322920488879407054862) (lf 17114783927) (lf 954857684640227372))) (node (node (node (lf 10134560903) (lf 92369445961756) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025196665124454420) (lf 138001997692998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 614427) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 1135012670488936512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1400987) (lf 7315726437) (lf 3539279)) (node (node (lf 1269899) (lf 138005084799003) (lf 1269899) (lf 1269899)) (lf 1630279) (lf 17114718383) (lf 107212584501272)) (node (node (lf 101716168319113) (lf 1153059503249293332) (lf 101716168319113) (lf 101716168319113)) (lf 64327135158341) (lf 17248755897) (lf 954868679756505152))) (node (node (node (lf 11342651529) (lf 105564391079966) (lf 11342651529) (lf 11342651529)) (node (lf 93696104730988573316399126) (lf 1130534362850115672) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510321749) (lf 3211559)) (node (node (lf 47830836371463) (lf 7527082324569524437036) (lf 47830836371463) (lf 47830836371463)) (lf 16980091061) (lf 7047274535) (lf 3539291)) (node (node (lf 794655) (lf 1130537656016338952) (lf 794655) (lf 794655)) (lf 972891882010476680) (lf 9224480056519836713138) (lf 918820090991370268)) (node (node (lf 90673421238059478307651596) (lf 1130504672680280102) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 9003002017000365523092) (lf 68727329366109) (lf 1135019264605519939)))) (node (node (node (node (lf 1204357) (lf 810731499300306968) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 138005219033136) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 122609976533143) (lf 9445881521099733975230)) (node (node (lf 3154370575) (lf 954868679756480542) (lf 3154370575) (lf 3154370575)) (node (lf 106115288719513) (lf 936823494652854280) (lf 106115288719513) (lf 106115288719513)) (lf 6376054815) (lf 3277113)) (node (node (lf 5972893717) (lf 9371810779537410097204) (lf 5972893717) (lf 5972893717)) (lf 1144019871287656622) (lf 9224444023324234301610) (lf 3285391)) (node (node (lf 125905692598437) (lf 1130494775464869902) (lf 125905692598437) (lf 125905692598437)) (lf 100344827939109294114897932) (lf 69826975260727) (lf 94569274638371))) (node (node (node (lf 11074183301) (lf 9297969744653746339864) (lf 11074183301) (lf 11074183301)) (node (lf 16308953267) (lf 972885277557686299) (lf 16308953267) (lf 16308953267)) (lf 119311441764505) (lf 2105597)) (node (node (lf 401421) (lf 1144009974139043886) (lf 401421) (lf 401421)) (node (lf 417835) (lf 7305793449980110340134) (lf 417835) (lf 417835)) (lf 1153045214564909264) (lf 3211591)) (node (node (lf 119309428007061) (lf 9372081002112122585152) (lf 119309428007061) (lf 119309428007061)) (lf 1614019) (lf 139104127590605) (lf 3473789)) (node (node (lf 96218610196615) (lf 1130494775867523092) (lf 96218610196615) (lf 96218610196615)) (lf 663629) (lf 140204310421719) (lf 864786790463569966))) (node (node (node (lf 11208351879) (lf 1144000075715035164) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 1130538759688732742) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3178761)) (node (node (lf 117108525670547) (lf 1135019267558703180) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 7315693637) (lf 3473749)) (node (node (lf 990878240020267148) (lf 1130484879457419272) (lf 990878240020267148) (lf 990878240020267148)) (lf 1035945575395639430) (lf 17248936145) (lf 878307490654584856)) (node (node (lf 101166412497032) (lf 882787998591647766) (lf 101166412497032) (lf 101166412497032)) (lf 64327135043605) (lf 135256306548920) (lf 1008911876090232867))) (node (node (node (lf 11476770955) (lf 810742494416699422) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 1153059507812696152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369941) (lf 3375405)) (node (node (lf 118207768879251) (lf 6715425586424339398702) (lf 118207768879251) (lf 118207768879251)) (lf 4362592311) (lf 6912794663) (lf 3473761)) (node (node (lf 532509) (lf 1130484879725854732) (lf 532509) (lf 532509)) (lf 118761216049288) (lf 68727329169461) (lf 1144000075715338268)) (node (node (lf 846771849111306380) (lf 1130522264866586662) (lf 846771849111306380) (lf 846771849111306380)) (lf 52232775721031) (lf 114852675792889672121417788) (lf 1135023662652096579)))) (node (node (node (node (lf 1597587) (lf 1008889885857398808) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 1130512370469748792) (lf 3288719405) (lf 3288719405)) (lf 9076798002144061571222) (lf 70927023841377)) (node (node (lf 11678113930) (lf 1144019866924613662) (lf 11678113930) (lf 11678113930)) (node (lf 106115288703129) (lf 9076861010750892507148) (lf 106115288703129) (lf 106115288703129)) (lf 15101321431) (lf 3350935)) (node (node (lf 3825410057) (lf 9372080996614564446262) (lf 3825410057) (lf 3825410057)) (lf 8657575993) (lf 68726792233005) (lf 3309941)) (node (node (lf 125906229502117) (lf 1130512367651176462) (lf 125906229502117) (lf 125906229502117)) (lf 8117504253868195217548) (lf 13798732086116386390102) (lf 117659019165731))) (node (node (node (lf 2617319431) (lf 8264961083723387158552) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 1130534361507938372) (lf 64325255864371) (lf 64325255864371)) (lf 1777877) (lf 17249050817)) (node (node (lf 663561) (lf 918834390816620598) (lf 663561) (lf 663561)) (node (lf 1548467) (lf 9002902928456405270596) (lf 1548467) (lf 1548467)) (lf 843843) (lf 3375437)) (node (node (lf 7969822186296669536392) (lf 9372081013107238862932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 55531042086981) (lf 8523735147) (lf 3408255)) (node (node (lf 127005875364007) (lf 1130512368053829652) (lf 127005875364007) (lf 127005875364007)) (lf 15101206733) (lf 17249001717) (lf 864790088998453300))) (node (node (node (lf 13356032135) (lf 7084333436405832597532) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 138002668781648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827019) (lf 3162391)) (node (node (lf 117110136316053) (lf 1144030864859971668) (lf 117110136316053) (lf 117110136316053)) (lf 8389107765) (lf 15906676901) (lf 3424599)) (node (node (lf 86441664369572064459407374) (lf 1130504670667014152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 14564335815) (lf 17181819088) (lf 1008895936929988632)) (node (node (lf 11745452171) (lf 1130522263792844822) (lf 11745452171) (lf 11745452171)) (lf 102762974726246480931749908) (lf 1024123) (lf 1135012667535679552))) (node (node (node (lf 5167751181) (lf 864786790262095902) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651826838) (lf 138005219033192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832804045) (lf 3506477)) (node (node (lf 118209782145171) (lf 9297969756748374245422) (lf 118209782145171) (lf 118209782145171)) (lf 4228309039) (lf 16577781959) (lf 3195235)) (node (node (lf 794649) (lf 1130504670935449612) (lf 794649) (lf 794649)) (lf 13758980235) (lf 16980549875) (lf 98960543219742)) (node (node (lf 1433647) (lf 1130537658029604902) (lf 1433647) (lf 1433647)) (lf 65426781003847) (lf 9445872513900345000124) (lf 1144031961552699459)))) (node (node (node (node (lf 4630585349) (lf 918826693161484312) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1130533261190987832) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 17249067261)) (node (node (lf 122889) (lf 1135030259721961502) (lf 122889) (lf 122889)) (node (lf 12416622745) (lf 7305793436785970806798) (lf 12416622745) (lf 12416622745)) (lf 6510338137) (lf 3547567)) (node (node (lf 84122774184073) (lf 9371864829330008408128) (lf 84122774184073) (lf 84122774184073)) (lf 1153027620231151800) (lf 16980484331) (lf 3342711)) (node (node (lf 8412526037914533249156) (lf 137998239596558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7449747471) (lf 16577880279) (lf 138549740404771))) (node (node (node (lf 2617434119) (lf 9371810764144247308312) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 1153059506470518852) (lf 64325255864357) (lf 64325255864357)) (lf 15101272217) (lf 17248821441)) (node (node (lf 12013707411) (lf 1144014372185554998) (lf 12013707411) (lf 12013707411)) (lf 1564843) (lf 1892581) (lf 3490125)) (node (node (lf 221203) (lf 137998775836694) (lf 221203) (lf 221203)) (lf 11953940565910645915652) (lf 17114718443) (lf 3539327)) (node (node (lf 8486322024707295297670) (lf 1130533258775068692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14295916691) (lf 16577667257) (lf 1144013269854871604))) (node (node (node (lf 92919001325703) (lf 9298023790048298139676) (lf 92919001325703) (lf 92919001325703)) (node (lf 65424767508519) (lf 1130538760359821392) (lf 65424767508519) (lf 65424767508519)) (lf 1728667) (lf 3473695)) (node (node (lf 7822230218758660702340) (lf 1144037461929738336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953559197) (lf 1892455) (lf 3391835)) (node (node (lf 253977) (lf 1130522262853320712) (lf 253977) (lf 253977)) (lf 14027366537) (lf 16443662515) (lf 1143997876692082712)) (node (node (lf 59926403964965) (lf 1130537656955863062) (lf 59926403964965) (lf 59926403964965)) (lf 9003002018649834406084) (lf 2056435) (lf 1144021520621748288))) (node (node (node (lf 112710479093893) (lf 864790088797028382) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737953542169) (lf 1153059509154873452) (lf 35737953542169) (lf 35737953542169)) (lf 14832738461) (lf 3522863)) (node (node (lf 963870386017198214) (lf 7896071250339426730030) (lf 963870386017198214) (lf 963870386017198214)) (lf 8523341871) (lf 197919140266084) (lf 3211625)) (node (node (lf 352291) (lf 972862741059141644) (lf 352291) (lf 352291)) (lf 44535388872717) (lf 16980549845) (lf 112155286855710)) (node (node (lf 61026049810471) (lf 138001863180336) (lf 61026049810471) (lf 61026049810471)) (lf 103367511432038939215151174) (lf 70927023792239) (lf 702645106767003672))))))
set_option maxRecDepth 524288 in
private def p19311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ea0a6c1430299053e0a1814e82ab050c0aa41a1830606820cfc183033d06760c1819c868b0cbc1a2450f8bc2143a2fbc5db0bed17d62ed85f48be7176c2f94231831208c20cdc183033517ee2ed85fa95f3014c57c45b3861616ca5c6c4f90aba16d20d5c4e702fa13fc0d54b8b8b5a173a5c4c4e70a012e1e0258af08d2b112415986950dc903ae01180ea8d2b1bcc34a4b858466037a0e2c049038a2d72336c6970cd92c660be8afb03f62c6258dc17d03f62c6a5c1c4c909f92c0e24d8b028daf008c5878adf01d5100e22486d708052e0627f8b2295f306141368af88373061413584f903712d760c28b5c96ff1bb4365c72b0d9503ae19384cb01d52dee1948b7a867f0c9c19f4b7d82fa06aa5b2c17d09ce2d920dfc053030a09b40df4b77830a2dda089c01d022601725bdc3f306911c1e0be870695d306141358ae896f3112436bc6d70e421b825bbc26915d12dd62738b5296e7132c5b8c4e10a012dbe2648b3896bb13e45ae4b6d95be2ce237dc66d097a1a5c37d472588ee0f8a384c7250e112dae26883cf0ae9199612f8665164507860f084cf0706147204dc01501351a4639a869105652da6183862b06412d9e08983cd08512d4e0be8b5287d3061457443e587ca11341f44b4f80862d3a391c47b029d195e391865696cb09740d54b4f96a22d3c591c17d16451476284851c958b14245624b6383ee0252131c32904c62d245aa8b4f969e1aca351c7250d46106a5b0c59d09851bde01c8b508d531c9437b84bc837b06140de46478c8e1aa238cc7230e312d7e0be8037164713b45914b5d84d606f25adc327003e0cfa347c1210d1d2d660ec82cc96af007c20d4b5582fa13bc0d54b5383f206a25a8c32909d60fc41a444ff89fe19b25a7c6e90cd52d362638502898313c42da84c10a952d2e28186ad0df91c1e0fd81a888370c9c26883c9067d106620c8455083503ae1e5833e800700d4075800300b90966131825889ff1a5c38384fe969313ac1fe83488ca32ce401c870500ba09de374865084eb09d415e8276968f0094596425982fa0962327c17d0352193c02e425989ce00fc0d5425784b20adc12b4ae980ae2ba25a2c0d508f60f8a5a1cb430c3a186c4704b4391ba186446f40ff88a2112c185860e81f703fc00980fa95fb169c57e459989c613242ad84fd0dfa1c8c38c85989683060c015819a967f0ee421e8b30967b175c2388077071e145c0f38b3b8e5e19d63888674967313942814b3783a2081259ac4dd03412cce184826e966318e42574acd840a17645664b2f817a037a048c06d01212cb60368084965706140dfc4f9037d20ee31e84ae900b0a8c19144b18ffe2012257c4b1089612ba132c2650e731ce4345c7210d15204619784d9068a11ec1ee8abe900b2044402815b102d20460af816b109905d60ba883b02f6059c408483b82ea205c0b2883a82eb057c0bb81751125054e0a1815296530a8c18d480382f605dc0b88802810701b404146af8d5e1c4e3928712964f01b40494b25830e075400c4b2384be06aa590c30506352c7e194804306911c563878714963b089c166471b830a13d4261464f8132193a340c71b0d012c6e2808b1983522c5e04c86fc962b0f44589c72d0d9b1c8436645618986177c2b08462867b0c9c19e46ad8e461ab22f5c5d70bd52a5605480b7016a2a52588c32709960cf2587c4cb0a05199614186650e461a32586c37308d20e1a585c47706820e5a2d9c5dd093616cc307438f85b2145c2f743898712110c1c74b098bb611e42bf85fa8fff05dc0b881670ffd17e623e85f8864b060c01384db049a071c0cf4323864a0ad4191434f802a004c049405580aa0d3a583c5dd0b3a183c22a8566960b1ccc375434f8662104427b834e96070c343094b01903a14f44134aff852a174257ec30b0c192bee27085048e2f00240008afa845f08bc16646db8b0e173a321c6430db610a2347c0bd01f9184e2ee8612818f1c3c3474007800e000406346478c8e1c5a4d1c9a51346118a32ac6e90d51031e06386550851051e05e802f049e037a039c14700e52bee265850315be0cfa569c70f0db51b1656986c495f313e40de4af7830a06fa07cc0bd01f12b0623a8ac095eb0ba40a840db81b6033c00c415188f60542579c47707c12bc6198834e95cf050c5734aef85be0c82572c6270c52187c495470b88822af236cc14315c91b0639a86c08d0f1c6c38546558db21952326c64d0d0d2bb62ed85f895d71c943514ae989f606f2369c7350da5192e32586c48ce31cac33846498c921b5a56ec14315b92b9e23f8ae585be054a36cc7250db12b0e23f8ac2958b12f456286a095bb120456e460d8bba1832571c0090002132c19e8ae18a062b7e35187250dfd2b76176815295b7074c1054ac7852e2b1a109c2c304252b660c3818905992b5e0e981f295ab0ddc231473f8e7e0c62341c72b0d051cfe394869a8deb0b940698abe81331c8c3324097812e004404c469d8e7e0c64326869c8cff193433f46418c821bd425e4acd959a181a569c7110e752b4602f8acf81e204e2566c73b0cfb1c4433e46798e6a19e2565c0bd00311ca639587288cb31cd432c4ac98e7a198637986608e671cd43994ac785b60c6a562c7230de92b0e0a1808115830ba40a94151828603540a84abf8286054255ec0670275) (ReplayFast.packedGroup 6 0xa9c0e44c8b806e1be2644c379162132160158c8496d717142e385f68c8f191c5b54c8781ea04d2642c4d703da06720ddc05703752d765ae841699071a443754c8189c22dea63fc61f0bed31f62bb85f682970c6c189814b10a131ee01c834898f3142c38d4c7789c6140a63ac11d00b91c3601b87068cab0e0c19e41e183c21c3432a833c98e7010c37c464387e2190c5a84c6582f63192638c1ad05260732637c62f05da12046158aed0aee31aa636cadd00520b42635c5250a3e130a566c1d1011a2b32634cadd09020bb455f8029068a204429285fa959b085c17f853d1599319e22d8457082d31960b88167109530ae17685f68bf3120461542d1890217e210ac2d1042a3172631c48105da18bc2fb4c6189020bb43178aec989f12046274c5f8b4a1742108c5a50936183a106c211057e0832391c0d50e4530f61728c3c98bb07440f34c5b87761b7262cc1ad04e9314e2a38c5298af03541f04c5581e604e2629c30d0c21314623a86f4989f034c2fcc2ed157d0e461768add072217e2626c53d0409312e31c84ac8dcf074410b86e6848b15bc12240c181920f0c0604c49854a311e319831e8c7b0a9431e831e986b0a9461a4c4585c22bb2304c495060216543044c4385b6310614b831e8a4f149c3964499893212b261fc3070c460c7a61ec0d3029930ee26b819c8cff081433f83a6958f0c145634ac9859a087c0e88bd88c1303a43048ac902ad30e614c831e986f030c0a64c3585be0c7a619c4db09ae17ea618c5290bf130be23c82e10c6e2fba616c51708e217c2615c2ed15d90e3e238838e98530bb40a84c278b7a1062612c4db0b9d308e312854715f930861b9838a983f10fc25745278d9a0f52290c5270a42130a60ec2f50c0907ae18181ea983718ec5f94c1985ae15bc2f64c178c660c8a239c2eb08e530560c6825098271cfc2f64c1197d20e1239cc7390c09303e06b83e2981711d40a28abf005201e4064801888e711cc6054c0d877e0302605c6350e612fe62498bf89813034c12a4c07831a094a602c2dd17d9300e31d8bfa8e3b0a9438e4c0186e60e9a5ffc04f00312ff602f81ce97f70a9419147318a562bb235fc7310d7e129a5fcc08f02ad1cee181829106351b1e1818291063d192e04784930bb214f41d386c30d8e192c32286630e76055c1fc860897ef12441b98bf48c0f14f43034bf58c0e1b141d3462d860e18b419040dd81ba2afa5f9c29906451a4e349873c97e31b341e84bef8afe17da5f6c30506412fae2ca86048cff19fc3634be98d2e1cc20cdc02f03352f9e23a815297cb0c0c147831e975b02f4091802917592f8e1f5809a959701345654be189de06a234ac3bb0d292f7e05f82308137013404d810097230f3c5c84bdd803e19425edc64b0dbd081e027820697b31a4433781e697af00ac0ce4bd588122bc22afc55f046109a6029826903792f4e01784db049e067a5e8c6d507fd2f3e26e803306892e5600f805c96ef09dc5ca4ab1817a092c06f4a9783822dda549ca97152602d4558420184021cd25e6c38b0d7a1b7a5e5c3eb15e11c1e27487069793092c0cf4bc7809a2d8a0ddc4fb03752f16022806d16c52f0e01f825d16f92f061ea8bbf8d9a1b825dec4db033d2ee62258416976f03bc0604aa587960cfa54bca97176e2a9254bcbb9152e2eee0228b26973b0c4c5ce4bb9815e2ac25dbc0a315612ed626e819e97670afc0f94bb189ba0672321c6430d612ebe023812500d12eb61ed80de9757034c172847f157d2c5e2738b16822700dc0894b9381322d8c59a801517252d8e277804301322d8c0d44b6d8a5a1552388c4cb16da1caa103c2070e212e76085828496f7132c5ce450d80822dea0f5c28f0635076e0f5850d03b52ea6113825083b307642614ba7888201a25d2c3dd0689076e03781da97470f7c06f4ba186fa2c42082c3cb020a10a25cfc30b05992e76570872a96cb00fc5b24b9b8dfe13f25ccc4f315e12c5e58b8b0c906b042c13083f510692e5e57586ff0a092e5638285049727096c07e472b80421caa5c8c4d1067d2e3e56f833a9703132c37c4b758b7615625aac2df157d2d2623f814e8a0f0f8422d83968a0b141c2598504967b1bf427e4b1b86ee01ca58bcb17161d2c6658784cb00461bfc575833e961b00ec5ba473589ce06a2395c37f162115762e9855d0ba11c8626485068e3b18f4191471189ea06ea387c4cb1671193e01b864e8df3139c58d46f389ce2c62378c4e70a091ba62738b808ccb00dc33246e785b22cf2131c04304c51b961948b48871f175c1c7469f875a2c322f8c5d70be10cee193833a82af04f40ab41a582fa06921a4c329069106a60be81a8834f05f40d346098bb21822302c5d90c0917b62eb85ec8bdf175c2f746078bb2181a331c69f0cc51a4e37986928d7f1bcc37846978de61afa329c6970ca5002e374800a8d671ba435946bd8e221af2342c7210d091916395864485671cac15946b98e561ae236ec7350db91a2639a86888dc71c3c38e44bd8df212f2224c6e708911b8637084488dbf1b8c22446dd8dba1122349c6e50891191636f844885671a4c159400b8c8a002a391c1430e452cd60218b549583060c59a45f98bb617e20a2c143158103060a280c08acf177c2b341db830e076a305c5dd0c15183e2ee860e8c23177430841bb830a)) (q (ReplayFast.packedGroup 6 0x5740b188008e8705e43a1474b82d21d2a26ac88917d6225a065c0cb09a9345e18782cc872713ec261402d872600b268acaf90825337e10b88ec801f005400780848bf712042fd491988d2119c48c4bb789ae14ca54accdf165913561e184d493032604055895e951b120456e806d19351ce617d873904cd2a2e0bb8167101102c65468a95016202ec54544d584522eda016c4d500592e7e2ee8227173d21b64368871042e21da3a5c1630e9521b610d821910d9219e0bd816710cd24ce37388708b0711ac234846712650ffe24e817481fb120c1ff4011802203f22bcc48f01d2055a23cc5790b0508e623c823885e70bd417988a09a270ad43074d11851e0c8a441c165110506d607881b504e9343e4628d0d82ca21a2685c0d502a9332626d85889177135c0d048178f1205943ea40e381c6205a45ac8bb116a09ec4624b33853a3322547c07d01a20532546ca95151a02bc5474563804e01a2248c5310afa17d2118c5630461080e2d3820304e603840ab43a7892202341d3414f88fe03440a7485d81da2cca426c85d02de0594426485d90ba056c449469d8d3a2faa42cc87902b62162132c0e904c9342607980450271053e03f814e8df705f437d81a69a0f167c2d485208ac313dc2b04c178542305a682c89910e619fe0e882170cfd245617c83011229340e0e882d505650206296808099b315bc44d43a78a7a0e9a2f8c2d70be108ee1688c6d01bd079633882b304760792101c65b0cbe0acc33e821f19b2080a63ec2eb18f934060c781c899ff0a9c0e645658aca0f0c1184cfd8a5633c42fa42438442090a67dc619113d2b6e0d6830915b533e62b686a8830b060c0c281c899ef063c2c44bef88f22fba1d3c373075e0e9a67ac22d04e50c8616e83208a5f11f42978c4d8afa17ca11cc57f0be5078e11c81e2976b19ec6264b33845a2cca157c43b0ba508d6157823503c5099617d859504ca2faa22dcaf308b62c2a019c033176933ce007801300d1160e2c184c299e307cc0f88cef80562ef2199c333065e0f7a676c02b00520942623c2e70532311a027c20f0416013c593400d802200340424ceb85ca2fa2674c44106dd2fa60698bd718790e261c48be9071d334666888c496370b6c59045eb92ce17944b1442d83ae01ec58d41df83be17aa072c3350719038e07280e311390ef621683bd15e70d045794ce79982246a672ccbf1859061e0c38185041515ee0d8820c86db11041b641b7844e16142bd81b696b317845ac4ce3877a10b423b834107bd33861d5855499bf00a40158256837b083c10484f5037931fe173858118fd33762c0861f1855336e10180e1034609ba5ebccbb17ae094265dc25109b6095233fc2ff011a14f424883af06e619fa471c8e319b62402621c0c305a1094e12984d71975302660482bd1885336e10c821711d133660d1827099af0c1c3158c4299ab14d46624c4d85fe02346264b3b85b230b459d8caa99a7150c30643e188ba11441f04cbd827604c421a810097eb12445fa4049808a012410443c18782167c2bd8cbc883310d420c40d985c6036403e814c967b1c9c3998bea965701240de4593839e07240248b2a8b1f163c2c9864116793346411827d1175333e2c08c62810f021c0d1820c999718bc6654ccd8882174a665c52b18f133262c2819304ad07d615f81f48c0f12443034cc78af6302265cc0f3069a10620c4c189197132d60e9830d0a8e324c65a84f915b533163128afc885f10bc1de8b449987080c157826699830e3c65fcbe9068532be1da8b6c970f02440068b2c868711c428b8cae85e30f3c58c42c785e20bcc43c42c386862e1a0ecc2c305720b1c0ec4817908603a440b4cbd8456159a323c647172132ee1298255005e0672581c5a5160532e61148018996f085c0e882d908e2145c03b8cab0cee1a5c6104cb5841632d41074cb3957e32cc0a941d995b2076416642ef85e60bbc44548e38432086c4714cb5809e06f2659c02901090d160268094805b00b41a240fd802a03f25c3c36f170e0d92658c34107cb10e41f24caf80ee30861d78c209957145c6554c578872315a040c2e9010207ca656c5470aa519d633a8214992f063464b825081bb0b9406e41b7898616840db82708ad715ac35445a18b4216ac2614cab80ee079a654c1e70716329e34b8676994b15042a94ca385ca2afa2a0c5410a8a130a650c4e7169931d601b8c74993f13845a64c99899231da624c2e118912b362488acc98130b946044c0785c6301a100c03704012a960118aa496a700ec5a94c0b892a302a5f5c2fb17d531e61738c9897c3010c5f04c1988de306261fc2e1187d2e460118b90985b0b6461640dd88f60372372c0410dc9136616f81508493135c63c40bf849202fa018c4d900612ec60198bb0985712046154ac180662b0264ec30d0a9206c456d4c9b82a631b40424c0b86021812599c1ad16652fae2468bea92ff0ba46054463930225fc2314c0f8b0e303a64cc5810be9325e16182b7031a07c25ffc20b041e01b45ff4c958b4a1732649c30d0a8e18325b0c5a316c131e601581ed03411b7e2698c788abf007c265865109ca132c59c801f0dfe1bf457586ad067e108c63d42ad855a0aac36f40bf817e157a39ac0370e692e962658ae116ad00c60188ba49923011c05e811f01f9323e27f81a8991b) (ReplayFast.packedGroup 6 0x13c452589a300ce02ba142c5e10bba0fac1a48b648237096c00b80990e0e1ab40e3811b144a264c510868d142e2c7c5a883eb1436049c404411b802e026438386ad1646269c541868d149e2f8c58f40af8d5a2c7c1f58808802300f40e181c7002e0ccc2828703018e1ab416082c513ce02bc4f5834907d62a5408d82710021046e2ef85dd09e216d412d8313050a046c05d89ef06c627b254ac2c9058203e61058d27152900460e18c91135e27ac00b85050dfe2bac356802713f22d444f7812700220d841b189e913da008c3958ba1162225cc4f9837903da0212057c1c3038e141437f8aeb05820b14057827101f226bc5c2835513d12e1636b883986b627ba07cc047023e03e20fec2c50582070c0e380af04e20cc401385e10bbe114422e81830cd2130c4f484db032627dc5c889af1922047c05e8409174502be19885e108c20b2c22c8451030613dc1ad85610cd227bc1ac84d709b627a44f689f3099a27da01ec1fd00aa07f400081c3038e005c19985050dfe2bac04c85e10bba00f402180af107207ec5b2c6fb149520e6021883705760b040d3825b06360c4c41c811b021a29144db840b192102be16485df058217740fb820b034e13c412d86690b6a28ac20584cb067e29141e280eb083626dc526811f028d00f60e181c7106e07f400080170666141438086810dfe2bac16482c113d600f44c78b6503ee082c278866913d22c441bc8313043a02bc0ee8b4712e52d964f5803d152b025c4c7483980ce20b20fec1c3038e005c19985050e06031c0fe8837058a0b0413882bb08b2177422e831b06262d944fc8b85152a019c41f8595107210c42094b85850a2a5608d810d13de2a544d74b658086293c12f82850236043452289b7152b10c46484837942e010c4f3483393da010c52041fd838607f434682c105921ece10580968d1b071c1ad83310bc2177c0c184f3184a130a0fec1fd0386071c00b833301321ecc58689a704be264a0fec2c10386071c00b83330132178416485dd0d1a082441981fd161a07ec41589a483fb17842ee898f03fa20ac4fa4833834e1ece4c78359014e27b2346c2c50582070c0e38271002e026434681a70f651a360e181c7002e0ccc2f085dd03ee1a344fc81fb150620ae279854a8d1b0b1416081c3038e09c434687b393ce0d6c4f7845908a2019c1ac89ed0956128408d88368d1b070c0e38017066607ec0fb82c5058209c4023871900ce0cc42f085df0bba060c04a801107d60d2c2cd84c30a96156c26d8a80866702644f289fd09ce2d944e585050dfe2bac1998a0f04be2c8c59a8a0106b62814346835513fd1a3600080270dae1c5c20d89b1078a283412784ed823e2cba199c09913fa141437f8aeb16ca272c35685e108c20b2c22c845103060ccc50284ed14020cc427b85610cd20d6426b84db13fe280c50484cd141913b64fe8b65139617745f08b35163e07dc12d83eb0982324450589b1073603ac501835f13fd0cce04c85dd06b6102c0938a0117c22cd40fb825b0982282c1d188091321005e37e80170a0a281a00bc6fd0d42071c0e182c1058a141450e89f109da291c02180170b162d3c131825f164609c453189d90cd6049c3598b1f07d632444de8a1d05760b0418d8313021a20ca00bc1c3038e1bf428289f10d4213b452384ef0086009c0c18a77105606a433586b3163e0fac19984f10cd228cc5e5801686670b24160820b14e60e8c4cf8045012a01b40578982802f1a8434685e10bbe0b042ee82c50b6a130c12d826f170a298c19985b714ea2e444de811f002d0cce50e8a79062a046c142401794c6005c16482c108a20b142b484d117220f2420d8333137a0cec01087b301be0de44c18209180e2a525c2c017143a1a8434685bb0b72049c53c8a75062a2e4414089bd086e2e125e5c1c3038e1bf42828a3313e21a842768a4709de010c41581a90cd61acc58f83eb14ee009c2ef82c108a21774162845d097e136c0c985b514ea09bc5c889bd023e02f406f843707bd20ae53b81c313e217842ee81f703f629cc37dc4f10a9519a62f085df03060cbc26e84c2899b13341e4837d067513b62f0846105961164228818306620d5451984ed14ee15841ad84c509ae136c5318a7114ea0f2419d837d06b2295a276c1c3038e0d545198327066227c450e85e10bbe0b042ee82c50306162c276825f04e220ac26184c509ae136c5388a750ab61bec539866911fb07dc2a5466993e2097c276804b034e19a43718bcb0b351bee0fd85090df520ae4f8825f05920b04279820b14e607ec1a5806706b623f44158a6307ea04544ec8c9113791c8619885e10bbe060c39084c309be13cc5878afb146d34b653d8b7314691c8626b84db1a56139c39089f69a572d345c18a7c9a53139427389ea9a4f026458689f5074627aa692c9ef140a2c344ce4d238996132451c4d218086323a68fc03b03f2323a68ec2df0299323e2738c8e9a37007c267833e9a1f219c6874cef849a33ba58fc4ef163d07861c1802103c13466152863b199920ee21f883a98af14a411c4c0985c218dc6184bff861a183211cc62f0471149e60c856f0a4d2e4e180815690bb0a5c604457988f6315a248c2eb09210be617c857885270a4c42e460785fe181a404c04d1725061e0c38bfe8c970c043254801900220240b688469003))) (q (q (ReplayFast.packedGroup 6 0xa1412786510abe007c27285d5022224f414ec70f0dfe1bf457586ad07ba2c4463d846d07760f541b9848b177d0a1626d85df0bb616241e2870f15be0f720a3c10b14720a14081811d0222042451889b513a20f6c0a34285821628e42728039053a0a1463d429d8d6a1acc329870500ba02a45a6801d12f228d44da824f04910a161f5810b147200fc01c828513a209b451d86f7146202a44bc85050e0a09dc02e801d136a093c5d6426d8bbe177427c826d0b690a161f986e504b328c42dc8a3a8217042c0fec0b513fd042e01f81c100722dbc3828277172a045c05a89fc815f00bc5584095812a27bc1ab80b913d9025619885e108c20b2c22c8451030602544fc856109b627dc5cb8b56812b132c00f85df0bb6138c63b86d70dfe26bc575824b07ba106c1e28cc913ed00fe01f89e5002202d44a9403f812a00440fe82850dfa02640858955007e256c021870712ca2f840fb81ed09e225a412c8951054e2c34057894c83db17842ee854a807f025400881fd050a1bf404c84e70bc2177c0c1833106a6257c01f84f3040219a426181f712b2136c0d487170792259a01fc01103fa139c04a8955050a1bf404c842904b6177c2ee89650e0e00fc4a881ed101225a20f6c095002225940f6810b12aa0a1437e80990e0e00040fe83530b16172404d855706a225620f6c011021602544aa82850dfa02643838001001207f4273829d06a6257c37f8aeb02fa16f42e1896912ce13242ad841b0d5225642848ac106a2258c0f6895d081302cc4a54353812a0044085895503fa0a1437e8099161a253402884e70852096c37f8aeb0b8a16fc4b3896904b22544204868f129e2e441a9895889df144c19d4429834e2cd40fb81fb12b608044b24095812a026437e86f103f90f762658b5a87b307b42994095821607f404a80b5022508062f085dd1055044e273803713fe007c265809b141a140c26586ff0e0a2bac13b8b5b17222e541e289b1020600bc12580df017a041c4e5409b8996177c2ed824d09b616241e2833f15be2e2204ac1fd021619a404d8095022613cc57d8a0a822702545008b6f141a2ddc26e85df0bb609342c483dd07b226c40898a04812b19a437e86ad012a282c27984f11402283c12c86f71396281409480af13220e740a0c35d1405025639a81f70402264402680951405013637e84e7009a02a44ba404d8d5a0d741a8806d140a28042868b63009a272a04ac0ad12ea01b41cd8a0100a2025204dc0370e0e13bc04d80b914b5026e0fe850503fa042c273803716fa2c34277866909e213fc39a81f716ee19ac12c80ab04b61bf43568b1f08520fac14e81fd02161a3404d896d02823492346c9d712e2050612481408cd702e452f44ff8cd213cc05c8a4089df00dc38381fd161a19a439a81f709ce0a1437e80ab082213cc27884ef132e293c4bd825900da0d144e944ef8cd207f42738b0d006e1c1c14286fd0e0a09dc055841109e21ab45be825b02160044214835d161a29ac4c0899d04b201b45e389d688532c7c1f584e70a1a044c37b89e1138a269c026868e88231ab44d2898706ba0d440368a6714962d8c286804d13b90a1628281fc84df27c401b8a0714e61c1c33586b309d20d741a88a63148e143404889d884bb178416482c10bba08244cf854b073a13cc52341fd8022071c4b041f98142267a048ca0705920b041058a730746267c02680ab0122260a0e3c0b5140d05062e38558827f04fc0a0894102fa002a0d2c1111729046e27f8b5e821700440e640f9880e16d201ec4cb17b900ee4f38a21106e1c1a00bcc651099004600880170076291a00bc011002e02640e38a1d038627c4503803d13b21ab42ee804309de2f8459a8b1f0e0e2d4c0fb825b02360fac2608a728077004400b8099038e28740e189f1140e00f44ec85df0bba03e44cf81f900762d4c0d28b2309be096c2088a7681f3070c0e38011140e005c04c8a1d13e200f44ec82c905821ecc02a868c807b17842ee803f1786097438384df034a23f45394011802e1ab404c81c70386178416085dd058a0ccc28286ff15d60044137803d09ce2c3408580f90bbe11642ee845d139a26344eb804503fa278414289d3082a010c2da870709e22772142c5e108c20b2c22c845103060cc427b85610cd2135c26d89d113b6277c266835913a907f64eb845908ba162c12f8b4f082e069c4e981fb17322772085c10b139a07f44f0825f166a0d6c4e941fd8bba0d6c4e9804317c22c7c38381f707d613044ee410b89ce17842ee80f9807e2f0c12c81a90e0e288451281f70df500f60e182c50582071c008826f002e0ccc35682c90bbe17744e4803d1a5227ac02086e5069227e41f585b509e203e201ec011038627240e389e7058a0b0413780170a0a1c0c569871908b2117401e84f713f20d6c4f7841700ce20d201ec10b066217842ef81830cd2130c4f484db13ee00f44fc82610ab6166c1fa8838807b177c2ee85b506b600f2085c3310bc2177c2ee818309be138c33484c313f227a426d85b506b627dc01ec3eb13de0f2408584288023070c28286ff15d6004426f84e703fa34a2008c1c3038e005c19980990bbe177401e8011161a06a45be81f704b6046c142880989ee104620885b4850b1ab404c870716fa096c0d481f7161a11842ef845908a2177422e82850b6a) (ReplayFast.packedGroup 6 0x4a413483c5015e26d42e38a3f003a28cc0088651018a04342b942698b8a28cc69184eb09fa0d8c4ac86ff0e2628e42ad80110ae2171c51f810d8bca28d4642810c83f304a421b80ae828f2b845c841178996004425f84d704d202444b38a7d13ee2d6c56f8ca08123132c2ad84fd0dfe2bac38983dd067e0cec2b8814712c5014e275858b068e0a740488a631436132c14284fd13de1bf435686e513ae014c00882bb08a20ee41b58563023e2afc2e8863b002d024614e8011022e07e41b1896107720e4c2a780908727281c50e82bb0582176c2ee8a79063a0c541a4c349119107e650e858b068e116416082c508ba276420e827307fa098445c4091940e15445388a73099e07844c181f90122014c59341f983f2281a08bc29d099613ac19480110bba2c3c37f86fd0e0a1ab413b811706c6255c01c8c7b172a05dc0fe858d0726289c2a8854f0952287c510879b0a121aa20fec3b911bd045e00885dd022e0ee422088df02ee209a08bc4cb050a0d8c1ca85ff03fa045c4b541fd89d6132c14283950c0217fc1b183ab065215442548397161e1bfc26580110baa176c2ee893b12c607f42e08966872f132c08b439589960e4c1ca854f06c6045c4b2439580222a144fd8363040e28444b580a113550e4e30a801105760b042ed85dd07722d0c18e8349918a185c463429d8b16004415d82c10bb628c450a829d147e0d2418e89ff062a0d4e46383b90c2e23121a4ca1500220d242e58bd313690d262ee8363088225640888826853b28cc518894309d60eac19480110baa176c2ee86150aa2153c2548a35146e131c5a686ff0dfa1ab41b1895918f60fec0fe85c1147107f6284855b0d5205fc0c087a10f361e7c30181fc850b010c3744281804e28c426584eb08a2117419283df14d213f437f86fd15d61ab45c886e51376275c12584ec84ff281c0088c85130602ac1b1896084db00bc5e44117803e045c32841fd8bce17a464184a6838f2a045e989c0824726fc5e98a7c82330464332410d92f202ac4ff40f9802211842288397190a0e5201fc39b134900f62ef85dd09ee03e2008c03f007a280405a8010807f048c0868011007e060c0c884db038d00d601a81091729071e0e381c1803e02d45068a0306ae141450286a30dfd06565758b5706ae298a0c7cadf1721048e09181fd0021048e008803d007e060c26e8191016a2802086c011007a00fc0c1810d09b60702086c011007e060c086818f032a13ec0c88669098a010428086ff15d607b4091424f97aa0dba0cac011007a06520f6c01f1741063e008803d007e060c0c784dd038306440cac0b91401063e008818f09ae064e05c8a08831f063c0868011007a00fc2f085db030606445268a2b1706007c5bd86ff12f62bac588837907b229220c8c5e10bbe0cc41c9418f807a00fc2f085df0306291c538833109f60642086c011007a17842ef818309be19a4086818f148e29c4198819189ae130a0c7c01109be19a408684e3017200f42f084610596116422881831402283c504833109ae1582086c10d024702e44ff410d8966007c1be833d15d61bfc28280418172281a008c03d007e070400885e108c2177c228818312c2255c4ad833109f619a42618959098a135c26d818f032a064c193896312ce141437f870915d61c4c020835712ba0e545d0837d000a0cec0868519021617ac271896b0b7625a2086c2bb0582176c25c810d0ae61104594884104fe2472086c56f0a2a239a085c7090ad61462020c95712ce141438180c70dfe2bac4ac832700ae13ec4af84cd0792106c4ae833b000a00841bc894b0216259427080408217153c2e9404192aa14d428486a90ab625a40208af7037e096c5ce895080830b241608b2d041d00f601f81c1002217842ef82bb08b20b042ee845d068e00f44ab89550082257c0858959065e1374334871b036213e44b2896908260fc418d83130321042e0088041068e0cd41b54041802200f44b084e5021625642658b4b007e070415d82c10636060c2ef85e10246004401f81c1007a258420f810b12b201044a8814112d210c40f684c30e1e1c0c063895512ae176c2ee83130fb21f343ef843d086e11041fb85950faa1f243a7828108d6185c08641ed92b21c3c37e84cb09ca25544ab832905760b042ee81b1036613d44b2831b062607b2086c10d0a4d07b60c881ed0fb6244c48285910a7219020f6c5950a7a23ea0c8c9290a7a23fa0a0c40b04d90106091803f002200f44b084e512aa07044ab85e10bbe0aec16085dd03060104372834912d20fac27c85bb0b6a130c18e896b035a0c540f687df0f6214f44b24123807e004401e89610216256426584e50652177c2ee84bf09ae136c0ca819312c6259c69586ff15d62e444a7814106920fac09189510dca25a42dd85b5035a07b42a9412395d62e444a7871304da048c05e896901be156c1e2857106760cfc0a3c513000a1aa20a0c4e500821c5c4a883c502462cba085c03f002200f42f085df065e137438d896506ba0e6c4ae403d838e141401f803d0cd213e42f085df09ba0cbc38d86fd0d5a02d45078a0b0dee0e6c0a08a04807b00fc0e0810b007a27f450a8a23050a06440c6870f003e1bfc5758b1106f202ac0508977165a264a01ec10b09ca17540a3801f0abe093c4a3803d02220a72127c4cb003e)) (q (ReplayFast.packedGroup 6 0xcf41b486a10d4a009c343819d03ba1474539871b03e609745e289f0803b011c003801105760b042ed85dd003a295c2728b1907960f3c52a8a5d0b8a17040824103818e2982071ca65190a118a00ec01d008e001c07c843701c6040c0878a71024b00446428982821f00441bf88cb079e29d2081c04701c61c44387818f00b9038e00882bb0582176c2ee85c50b82038c388810f020629fa087c01105760b042ed85dd190a040c4c5405d802229f46428988808f011c003834706d1011e02e8047000e280c003834706ca0044017812d021b01a402280a381462662083c0210ca904165308103863a031e21e811680bb011c02e8007068e0d941b4812d06fe0df4008802f00d201140638c851342028c50440c7873a25b202ec01d000e03e4008843d0762233200ec0070039011e00380f9068e00444dc80c700ba011c465810313760d9c1e483251385040e00885db119e17742e289c30ade22c42e3843d0532045c4e3405d800e26e41e2805d1379031e008837d06fe02be4df8c8512dd0176272805d16f625ba02ec4cb002232144df837d171e2d32023c00701f226e402e80471376004405785c1137a1c444b78c850ab102be003834700220aec1628255033e009c1b4405d80220aec22885db058a117426b84db197626fc4e183e706fa232c467856f1161011e003841f003b0d1c1b240078022177c2ed85dd003a107c00384e500ba136c5e983e10b1208cc12680af0996157c58786d70dfa1c0c4d9894f01321ab406380270a1a26b402389c515f226bc02181ab03522c7c12d81f707d613044e0853d03fa108446b404789ca14344d68047083e0d1c19485e10bbe11642ee845d0b160fc414284130f32236c3cb89af0e3601a44e081030a6e163c14140af80ba136c2ef85db003a107c0088bd307c2162412682bb136a285408a8233000e13942288abf015e28d45a68703018e2b4c143831702f628fc21585b707e228ea057ca1500220aec1608c8512f2052c4ff405d800e139400e841f068e348c02e8a390a061bf4356850d13a204141e689b5015e0daa082ca39083e117422883df00220aec162836b015e26d408381051429041e092810f1041017600e841f08ba11441ef800709ca0d1c008805d06d6009c029810716de1bf436b86ad0a1a2ebc4d6410789ca043202ec007003a157c272805d07920f2c4b389c3015e2c3c4ef86fd0d5a143202ec0071a46007420f845d08a20f7c272834700220aec2ed82c50f2a23541b5802700ba02bc12a819f1166135c083810d8dae270a083c4e506522dbc2b686ff0dfa1b5c3208aeb09de26fa02ec5dd11ae176c46a84e5083e0d1c2ea845908ba105446883f107e60fbc1f689df127e2e0c37f85d315d6185419d847106e6191439b8c1d0c76230a003c01d083e0d1c008845908a21174519800707be29d41e4836b00ba041c057841513b20fcc4684107943a29d415d82c5137a041612a82411165001e00e841f0022177c2ed84db17a60f842c48233049a001a06fc24d07c21622003c41f07c228cc4de8a1d0796001c53b85b701bd001e08a83f1000e190a06fca1d083e0aec22c82c108a229e418f84ad09460c5c49040af808e004408f856280bb134402989bd154a1a9c569805d13b20fcc082405d804e00445d740538022037a00ec011015e007402985690ba60ee431d8d0e80a710f408680af003a15a42e581070992014c00882bb0582176c2ee812b00ba0444513412b887a04341b180af00220aec16085db0bba04444b5411796860d2202ec4e50a061bf435686ff15d61c1400882bb0582176c2ee805d147e04465a1831d0691017601c82770652175401a805d003e24fc0a0813e821b0d8c00e8107099202bc02985d50b76252451d8a2512d21c3c37f86fd0e0a2bac356827700b9041e057805314ee298c2dd80e3887a00441c9401d80a600745318a750b7229da00ec053003a132c12c8d22803b02bc02985d516721bfc37e870515d61ab413b8107003a288c4a38a3900ba0d8c4b3405d89ca007c5ad803518f60cf41dd848b06e611b4201401d815e014c0088bd301c628544da836312b200e400e811100b9038e0088bd30b7228944e280e306c625a2083c01105760b042ed85dd143629ac53485b714de281418e831506a62322071c039034902be02980e30b8a02bc2df8a86815f038c2e28053021a29dc51d84e51a460d8c4b484fd0dfe2bac5c88b5b138a0f1409780af14760d8c4b4801f0b8a29dc69189e1020e0d8c3288968821b16fc071c34714c613945188a6309960044228845d06d60c941ef8a6901be051c4dd40df804e092c0958cf301bd014e1a3805301c6298c140836a81c7014c2758329002217141b1810d01c625844b384cb09fa1bfc37e8aeb0d5a2e44372894f12a209b409780af078a045a071c053021a0ee4275801102d609b409784c501c613f437f86fd15d61ab45ad86e5078a02bc05a89ca81c70044125819b025e1714275858b068e1164160845d14ea156c0fc841d13b21b941fe86b10dc6171c2cd832107fe038a0b5c053021a17141dc816b14ea26f4268855b17220f3c35387150b8e15c453c85e504fe29c20b5c03909d6004415d8451099613f43828277172a05dc0b58abf10a504361b185c509d628cc51c89591a4613f42ad86ff0dfa1c4c35686e513a2) (q (ReplayFast.packedGroup 6 0xcc42f085df0306282c50284f316ae130c26d8a0c8007007400d84c709c2000c0288091013627fc4aa89fd003e02a42808aeb0e0a09dc1ab8a05174a03ac63a8a0d0022060c26d8bd300a502a627080a3898e2e6a04dc09100a2026a050c0110bbe176c26d8bd30175026e4aa809502262792048c0071401014600383591401000e00e805106b20074028833109c2006c29a84c700220b2416081830122256428086fd0e061c1404c865715a609dc04d89e9037613ec1f480570322025412d8af109b628541ab83eb147228c45b3811d136a02a4001802f12f2274405e8186813707ec39a40958022116422e84fb07d2015c54b826b15e20d5c20b4091803a0144270801b098e144400881e1012a02d44a58cef12ce2b8419384e10022026c1e4841b012200044b486f915d2254a04dc35712bd025604d8b730e021a0437f8aeb003a0144270801b098e004422885db08ba0cec68d8b1912ae02544a78bd301420d5c1ef40a191aa145c189821c81372dcc37f8aeb003a014400880b506ae257c07583c9129e2f4c4b3409583ee07ec0dd895280a706444d74051800e28ac5b986ff15d6014405a895a80a3001c5158011008e0d8c522805101d62f4c4db4051948a285c51582bb0582114422e8a4d07be0c6c1e483131185011e0038a2b08a211741928a4d172226dc029836307bd006e003801b14920044642897b1402011c4ad84d7004e067c15d82c10bb6177404e8997008a15440348a510772310408b4047802232144bd80ab1401006e008801b14e232144c18a07015600f61ac896080370cc400885e10bbe11442ed85dd08ba060c00d84f30986135c26d854f146a29f453f8357077229941ef80218792235446b861711a5006e01e8021003629ec1da8102803713845b986ff15d6006c023801f06b2258a023c01b002201440ce84db14fa106c0234035806a276a028c02706ae014200dc0111876040c00d8c88807b060c51a8a3713fe135c0c889e90de600dc1ac89588043060c0108d2d09ae06443904021866200442f08461059611642288183007a282464284d712ea06442b0802113ca15441ab85c90136174201ec6ff15d6004401e8a7b190a261c010835714ce03ac20d81c680a30044532896301d62e94091403d89c20cc42f084610bbe0b2c22c8451030600f427b85610a42136c53e835912c62e94023c35714c900f638086810dfa02640ee801105920b042ed85dd008e082c01e89f9152607ec2a888af115a087430c8a88808f0cc400882c90bbe0aec22c82c108ba060c0dd84fb07d2015c0c8852103322bc40f9818706ae03dc20b403d85920b04105803d0aa227cc1ac81fb0e6a258a01ec011007a0d5c1ac85d1012a254a01ec5dd03f61cd445785ff06b225aa00ec0070022178416484610bbe0b2c22c82c108a217740c18a41145a0cc452b801d007a296426b85210322158450184df09e627b41058a5f14b607ec5b988af0dfa0d2c04c88ab0b2a069a01ec5110aaa00740c185df0bc2001c520833109e6130c0cc819714ae014402380110a0a1bfc37e8a03007a139c4f68207014500f652e8a2d15d62e444dc8a5709960c9c22885db08ba028401e8a5507be106c1e4800506762354459851319f1028650c8a5714ba28b426583270bb6297c2ad80a107d227b40be86e904be190457185131179028650182c1058a09c41398057049e047c0864051800e290452b804714ba00740ee8a2d0996251400885d500a227b41f48a9704b609ac4ea8a5f0ab6138c06f8a5b040e280c4cc84fd0dfa1c642cd83f514aa0d6c050895c81bf138c2ad84cb064e142464f85990dfe1bf430186010e122bac35487190a3a146c0bf80050302166c1bd83810bd21a5419f4051800e29040238a5d003a28b406f819914ae132c198818317121bfc575810712fa280c68f899900a201b41a7801881bf295c273817d09960c9c19880110bc211842ef82cb08b211440c1856104da130c52f89b909e6156c5c88ac514b5011e0038a4114ae0cc451680110bc211842ef82cb08b211442ed818309b62f4c0c88561098626e426f80470177171406f404794be27b42658a1902361b5c4ae835b14a9007651680071482295c26580f90022060c00e897d020629640838aeb0dfe011c52e84db032232844f64047945a132c1c183270ad2041405d8046820b176c46741038bc2176c5db401d94ae28b4008802b1682067411984db14ba040c125801d1371040e0038a4114ae0044015819d09b629746428a59145a132c193894501f217542ed85dd1432011c20f80bb11c2233c1ad843d088210dc1bd83810862257446e882511aa23642438109078e2de420040bb8bca298405d85bb14bd02ee64c855b09c61bf405d88a50f1e144c32040bb8a2a145c3c88640808f297451684510bb6117452a83df0792232c453851711a900f615d85db0bba00f42dd86c7020500762658b910c8e2bac25a8b9a800f001c00e8a2d017627fa011ca35190a25e405989fe803b007402380230186001c07c801108a2117408284db07ce043c272812b05e22972095cba115be1c3a087ca5714ea0df41e788ca820b00742678511008e008c003810509ca140458c86ff07960f3c5758559174229542e08a5c820b00742678511008e008c00380f9068e00442f082c90bbe0aec52b837d0f26) (ReplayFast.packedGroup 6 0x11741b08a71000a0c9413683e30a5a2f3a002c01d00020d845318035148e19a426e832f0bc2177c50e801f13e21c6c002401f969e0e6c53b84f114e5007600e8011000602e45048c85015a25d200ec0030022258c4aa8c850811000e1d580010cd2144405b80230006256c00880011762144416482bb03e60cbc26e8669016e008c4b084c7004201b41a3801d12a6007c69084f103ee25a4131834512a1007605b80230002137419785e10bbe1c6c00e402192aa25842f085df129a347c4a984fb0e3600844ad4023802200045d8851105920aec0f98669006a008c27a8bbb006e265c5238a0113d6131c68f4037804600440008bb10a220b2415d81f3177619a427884f509be0e744c789a7133e010c26385010dfa0264356836116a23492011c01100022ec428882c9057607cc0118bbb0041008e01a8023149500d61aa800080471444008800117620b2415d81f300020d541cf8bbb132d00861ce803e803f256c00ec39b12c9006e00886db0065001e13683e2800b0e6c539400389e61552000c0030756000402d8005000e13ec02b8af108620dba003c007000a00040018041098e006c4ff89e9006e024437c81f7040228da00dc003000e0004002804103da2bac37f8720800f001c00081930005001e00380050662000400183ab01f200442ef8183190a135c0818521032213cc00d837f1306261c4ba89730996322a00dc183000a135c0c880011466008c4ff89e9006e1bca003c00500060eac07c801105920b040c18007146a008c26b8535032227fc105801b13d1001e000800714e204940558a06800f000400f805b000a000c1d5836f09962c443558aeb0ca61bfc0038b7100a5001e2658007171227ca003c0050002060c0c884db14fa326454985bf028200d450f40058002016c00183ab06d10006003800112b6000c0038a2b148e0084524837d004e0eac07c8011057611440c18a01000a25ec01e89eb162e1e4c4cb8045003900f60038011000628ac5238021149228041be83ab01f20aec1608559007a014450b403d8006001c5158021149202840e28a4d149e138c01e85c71489001626581e1013a00145258207132d00860038a2b0996000c0088c8512f628043958aeb0dfe02744cb8005040e2dc452540059a522dea000c00300220014010800112c6256464280531902252a000c33100060eac07c8011057611440c18027009600040118053008e261400e89a1014e2822023c00100460d6c02984cb00061cac57586ff009613f4273804713e5014e1988003002217842ef8183190a135c26184df09e62dec4c34023866217842ef8183146a28dc26b84f309850006001801100461384001801109960d6c27e86ff15d61cac02980eb000201745e980ae80a70044230845908a21174071400189c2000c26584fd0dfe2bac395804b004e0cc41d580f90022060c20d800100a6321426b819112ea2e044b94053857611444c2801d073e2682010c0050662000c1d580f90022178416485df0582060c5388a33190a135c4c181910986281c1bf89f109e629cc105801b83f622a2002c33100060eac07c85e10bbe114422e8183003600140108a3314e60df427984c309b629d41ad8a6307be0f2453183ab08b2114425584a1126100860108a370306000c01383ab01f2004402989e913fe131c02583310576114468f8995003a02cc4bc40538006004410389ff014e2652010c35b0042012c023405186360c4c46040478306064426d801107d213ec5788b8b0022116422e8a9716b90086001837d0a220cc41d580f9002217842ef845108ba060c2aa84f30986136c01089f706b627bc1ef83c9119500f602984cc8043139c27984c70bc2177428086ff15d62e8400088fd191d001600d85110662000c1d580110bc2177c0c1896112ca256426384f3064e0df426184db12ce00845a686ff0dfa2bac38c8ba1099a0cec002800112be042c25c803d12a6323c0fb8200807b13cc1f4805704b62bc41f584070b3625a2010c96109c625a45ba836e803b01b404180690032032455f401b8a2214d46708003800e0074001801b007a291a00dc003000e291c001802114e628cc00f801d0036133c00882c90582281c0f08983008e01440dd8057164e083a028ca1d140e29cc4f884e903f6193c1ab811d14c5011e00e8003140e00845398a330142025453a89f1006e1c1c0ca86668043000c519801d00360cc400885e10bbe11442ed845d030613cc26184db06ae153c53a83df14c629e41e485e511a9000e00e801b000e00442f082bb0582176c2ee84c7000600845158a3706b213cc2a789590a9628fc1dc81f7022e024418e809513d10086001801d00a2001c00880470042292c15d82c10bb617742a783b902222942010c0110bc2177c0c1833106b2259427984c309b60082023c0110142011c1ac896500430ee42a7896b06ae259c22885db0bba11741ef802112bd011e00d84c7000e256c0238aeb0dfe13f42718d29038a293a028c003003a006c003801100b60144525809b014229341b585db0bba153c52885e511c210f42df8431022e293c46c82910b2a22f204dc00700b60dac525801105760b042ed85dd0a9e0c740638a50812300dc6474051803a0d5c1988003003a17842ef818300a2137c26184db0381014600d805100a72bac0514051816a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee0c68592836f0cac196864483570d0421c847701aa15e428383bf00f601941b741a9876a0dba0d3c88902ce24420d2c2ed151905f6174815282970af4109410d82960432082c14b020900760a5801c80cb052c032410f8296043a088c14b0221040e0a5810281f3052c07c40eb829603aa06dc14b01b5035e0a580d6818f052c06340bd829602f205dc14b017502e60a580b8816f052c05b40df8296037a059c14b0165006600c814b8352052c0be8b3f034e06920d4cb3f0f3a059c3b841a7834e1e140d2874b02c21d5a0d3c74b0e8506963bc874b0fa1067e23586bf183106761f48d14804f073401381c8833711c41b984488333145c1c44197876e2cc20cac2ed0bf504be30d861710790416312843b198a0a542d3853f0a8604142e6410d8c3e04bc2bf810c81f30a3407c410988420422096c621025904ae186812a832712545c940f7857e03da0c8c2f7198503e618480f8831f0aa411a418985b232aa07bc2c901ed061e2bf8c62830b0bb40c1c621186106061838629042102060e9808082ff0884132403f8c6e30241708481007e32ca01ec481007905f6151818482d714f4047860882970a9c0c24141827a124c0a0414788da006a0a0c373179904fe03381ca825f168c2ce80b9047104b628f812d0c22112c22b8aed0572143a096c2b5057e2bb4227850e8257151c309412583862caa091c2270516095208ec5d708de191208dc5a30a922ffa089c627087e044a08cc4970c6212b200dc13d0035045e0f285f0822b0a7c09a411388ea1262032c06500c20062014c5f70896114c3078ad901d500760368029003904461758c7d09222bb429180b2821f142c27980b2821b2fbc11c82b7056a2c1c30685430171042e2d38afe82130eec2418400803b00745654107803a0622082c01d08f1040e00e8d0681f300740db40f7803a0762075c01d16c1038e00e86de81bf00744bf40db803a148206bc01d0a81031e00e8ca4817b00742d040bb803a31ba05cc01d18d502de00e80da816b007459240b3803a130a00cc01d003102be24d85a50c1502b60698c1481571b3435d40a987aa15a463140a785d614ac58440a38a223182050c63717f5027631d85d0812b0b7c0f5403985fe14f40468bf4803b007459f8038802310fc008401d803a18ec5fd8094800718ec001409b999e08ea00ec17b0039026615e81bc812b059c0bb874681230c1c3148c3481071af437740698a5217e202ec2df16d1016e16d862b060e30e202bc5810c6630aa029c52b18c101462948c60808b120417685f918620112026c2eb0a5617d2023c2eb0e6101162958c9a808714441cc40418c6e00fe2958c44807300e43ad815f0f1100f6176815480470b6c011403b85ce095201ccc03102d00de1698c12806b0b5c39f8c188047089c1448254804318545fd401f960a129a00ec1670ef9006e1b983af0c95004631c83b9095d001e2c485d2800b0b745b4400385be2fb2000c1830bbe17840088001065e2ec426e80330cd208cc0018005000e295400e8a1900360f145e78a0314ae008419785e108c20b2c22c845113da007c1aa856112ba046452f401f93da29044198b4f0de6297c2788a5a8037001c0018a57000e000c00e8a19000a295400086690022006c5e989b9022a007c52d84f309ea13c452088330c86297a00fc0070022006c0008033176214d42c38b6d179d006e0038003000219a426f8a5d1706000c00380010cd200440198233000a295452e84c90036296c37f87130aea156c52f84f709f229044f68c73140500760028003000e29540088001006608cc33484dd1762114422e824d04da29741f189b9179e0f3452b84c916da006e27984f509e22904419801f14bd001e00880010066001c2c3801a800f00440008005000e1374136845108ba0f8c00d40078002001c00dc3b5179d001e00280010cd200440198233078a0d7c1a8800712ae287450d8a23142e132401c801f144a13c427c8a2113ce1bcc4fe4007800219a400384f909e20d7c00d826f12c1006e000835f0cd2001c27c84f106a2004401982bb058a095406b801b0a0a1bf404c801d13d6292c3868a00803b0b24160820b0002007450589e5074601344c8401d800219a426f86fd0072026400280111a4e00744fa80ab082100762ee870713de0474580401b92b625544b2895300861bca003c001002200cc36d8005800a000c000836112ba02d4501400586ba0002001c001003a0d8400380050006004400080330036008c2c385d308ba1144607866909f213c427b801d07562ec428286fd01320ccc01d8b6d0c7618e466883ad118222dc13e881e8047000433485ab0037001c001801b0001001e001801d00021374008845108ba0c940034003802200045d884dd065e17842ef8bcf0006008638d8cae800700045e78011176232bc0008bcf003a0d840018011176200842968a648043000426e801d06c219a42788bcf000600445d88021004600d45e9826d0b9d0086000801d06aa0d8433484f1179e001400184df00222ec401083250ba218e41d888d28047000400e8355179e000c0088bb1079a008c192852d1492287c4f98b4f152500d629689be80430084011c52d14f9008626484fd0a5a1bf452489f315261ab40218b50803f156c5a886af0ae9001600e80030002004426e8bb108a2) (ReplayFast.packedGroup 6 0x1f5c3e382ed1856097421a8069102228ba0f5c0fd01aa030c01180e10212185400480a50386121c2fe85d903d6093c105878a83d707ac07e420b827a09720f5c2a5040d070e5fd87ca8213038400480a501fa121c08480c301aa059c193832d0f161e0423383d30d961bb425383b30481042624385d9064e0cb419582d10fae2d5468e878b08ca11fc03a813d0fce1b7435b869e81c305ec052cb3f02122cfc07e800900461fcc59f823b0eb21e1c24a813d09b2176405287f905a2030c60481ea814b2cfc11d87590f0e125409e84d90fda1764193832d065611bc08e81c30dba196c14b80d3175630f435b87e500ea10d41c38135014a03840c941eb967e0c9c196832b0fda09f40f542078c5e02ec21a85a90ba1078607a85ad18b1060e31d8aee801303f40118b3f0012060c0f08201040e1fcc0c087d2840f081c02e87ca840f11ac2eb832d06520cac24d81810c4a314c05787af0a6a1dec242808f027a2f6c1d442018fea06043eb41f9967e1fe40b4878a83ef04f424d8b3f06520cac3128c53015e1ed429a8493011e06dc36183a883c32cfc0bd8262838f05a43c64183967e1fec0b3878c801318bc0e385f9001214a43f44009838e002403487e280130bb45f78c2b0bf21204004818318d1038e319861f0fb900262bb84d309760c9c00484b706521694057810f01c62ae455a8aaf0b2e2dac38f8ab30cda097c5be41c786f22cfc193832d065631840c38c63017618bc288827d0ad2071c1e886cf0d7a0e141d687f302521fea0e3c7eb0fe204a62a180ae81fb2cfc3b580ab81561d943b0816318061d02055c761167e05a43b540a386520cac24283a48047008c3b0802301561d940518b3f0ed6120c10e813d01fa1dbc2ec820103ee0a9407080e90b161d8c181825481fb03f401180ab0eca0c1c09e80a3167e1dac241821d025203840748763051e30fc3b685d703ee162c13982b70c522f92094c02301561d940518b3f0ed6120c10e81e10bae1db43118c3f14da04a44f140fd804602ac3b28307027a028c59f876b0906087407e876301d207842eb8c490ed903f630a8d1081572cfc011876b02d2008c3b040a380462cfc3b584670ed211a43b3846b18ae1db2011c21d04da008c05580a3185209f2051cb3f0fca028c360848b038e022c3c340a389020c9c19586b70d9207e407e80a3071907e659f8327065a030c06a83d30fd902ae136820b043a09b401183b305a2030c06a8add00ea02ac0b3878080470a1401181f9050605ec3e283b3040e120c2eb81b70dda129c0b3827e83f3008c59f81098fa62cfc13140fd967e01d403b815505d21eaa011c0fd050a0a0c59f83270656347403a81090fca008c1d7838680472cfc26c87ed064e0cb435b86bb0e661b341e885690ade02443de87fb10ba008c30a8beb0f85042607e8d1d09b20a1414185d702120a0c0fc820a813b0a94220809c8417059c3bf41f98906347403a85d7064e0cb419583b3070e1adc35d86b90dba1b34376813d07a2129c2b4856f0c2a21743bb4109890601d4193832d0656042207ec2850506175c193832d0656030c06a80d3046a082c03a826f090603f4084c7e107660e1c35b86dd027a1e0207ec26f09060b7c14185d7064e0cb419483d304ba1b2436582ab05621b4c37680fd021209140fc84a707661ee2122c32705060cb41e986d10c9a18542528be501561f043dc8261048909be59f87ed0fca0ebc055423581a6035459f82350f0e04f424781c2846b0354069823501860a0c241826f05020a1e0bd87c68503120c193832d07a61b2c376827f0766129a13fc61d0ef508d659f87e50f8a1f8413f87b88417035406182850bae2cfc10587e50fc2120c12e813d0efd082e16f80d301aa030c1418b3f064e0cb411a87ed0f7a0f4c132856f0d9a18543968c2d0be21eac288820a846b03541d9816709061e0411a8280850b2cfc3fc81670f150a0e59f846b08e21f9213ecb3f04fa1fb423687e4850302443c6427f8c3a09920ecc32706561dec3b9877f0c3a076213ec46708d21f820e1cb3f0fda070c3de427182d21f5a137c13d02d209ba136c21d00a209b40b3827109b209b413bc17b0ef509c6138878104da09c43c58bab0eee120c13281c3094a0c9c194844114a6290c1a88a2e84e3059c136426f8f8e070c3db426d967e1fe42458787027a09b43f681c317561ef2136cb3f04d71364134c1650fa5099623781f884c705943c341c38bae0c9c196832b08de15bc0e1425d864e0cb4195846703d5087610e8745167e059c3ac425b8e9a05a43a2425985be1cea12ac273056e1cea041c4a701060e1a127c7ef0c2e1fc2126c163049705e43bd42418efe30243bd423b967e08e60af878680770a3401d423588ce0c9c1968add1a3a1e2c061861707a62dfc253421d82be2cfc0bb878681570c9c196832b0155084e1db883a84172ecc1904207827a1dea0fbc32d065207da100c5d9091a0782055c46d070e02ac1e941fd864e0cac2388c11071d07ee23a8c4a83c30cb419481e083f30c9c1968c190ade2c520fbc1b717a107b624a86dc83d72efc1e941e995ba003c04d41e58bb20cb4195848d0d262faa0f0c1b70daa10020ecc38f0a2e1cbc35e838c838f0ca419583af074907162b48ce283872fc437041c183d2021201dc227007506f629586210bf1)) (q (ReplayFast.packedGroup 6 0x244134402380462cfc00e878702ca18ec3e94023967e007401687ed00da1fe423785d70f0e027c3ac802301072cfc00e802d0fda01b43fc846f0f0e04f4004841f065a0cac24a8083023a1c9c39b8bfb0fa60b4c30c8c190bda302c3de85690b160a7c2e6409f803a2cfc03687f90f0e00b43f6809f0f7a05845f987d2813f11bc2eb8b3f064e0cb4062856f07ae1b24041802280db007459f876b00a22cfc00e8787027a00b43f6876b00120c9c196832906561f9413e8c69013e1fcc211848f0eb2028c3fd8cdd0c3e02443de8c2b0bf201b43e985770afa1b74514810f15fa1f0c074827b139e284c09082d081472cfc00e802d0fda1e1c13e87e50ed6020c317806c813f18bc016827d003a2cfc3f287870fda1dac03680830ff604a405d4083827a0cb419585d903d901b62fc8511185615a4193832d06561adc364838d07ae01d4061803c805b2cfc00e802d0f0d018e031829300be0062018c0f100fd00b600e8b3f005a1d6459f801d04d61daa016c02d167e00743b5847b02c22d543e9402d803a2cfc3b580d504721d62011c1f70ff50076055801d02ee020a00ec009006200740b380dc803b00240118031014a028c00e810905a2032462783270652070c01684190356047c6348a91013e2a7a016cadd064e0ca42db85bd032a00b41248ab715662ab411f80e0803b0b440648c6d15ba107c036801d00320d346848c270385028e3f78467090e17641d880e3036e1b0c051808b0f15038e09e878a814b00c4011800901f602943f884210fee04240e181c701c504261a580ba814b0024011803101f6042405280fd8c3e02bc27980ba814b03740b480fd0149042630f81c281fb042407e41c38bf20c9c1948add005a128c55d41ab81e62b7403fc07b00fe006207dc7fd0fde10840fc82008063008c0c3878b0062058c3ae40318f1613641384023801200c401180fa81fb03f421384250fe206043f540fd8ebe1d4c0c084210ea903ee25180fd05be0c9c19484a103561d7c0c086290eaa1b1c3a2874901f603a45538aa906a22aaa0d5c42502c61e0c0c0878c81fb093412d402382f611ac195832d0bae002424f803101fa1c9c36e813d0046070c26c877a81fb008c251846b01fa13640a880d5059e17b42b481ab19621f120d5c0fd01aa11ac2518151059e17b42b4802302d232c43bf40fd8046128c0e181690efe2eac3c08c190eed008e25084a3093e11ac2eb8327065a0cac1bc802301fa14440fe820b03561b7435b838700ea1c8c61e8bcf03b2189410e842118321eec3d1821105d207d20d5c20b093e128c25081fd00460de409e878d027a06ac5e7878108d6128c15585ed0ad2107c2108c19038a034c0f5420b893e128c250846b0bae0c9c196832b046a01d41c386b70dba04f4105878c846b127c25184a103fa11ac0118723187a076410e8c1901c1087639187a7000a0a1a0fec46b0046175c193832d06561c9c39786dd0d7a0e1c03a81fc84170c9c3128a3c83b31fc43df81d90f5907f661e813d08d607f43b9877703b30ba461b81d883fb1c8c3c041eb853e095a0ecc327065a15bc60c8b1307ad07163dd85a50c4a17220e1c1090386071424481810ef5071624d846b0bae0c9c196832b03021f1c3e2877b08fe2b0c5d5813d0f4a1edc36e85a505b215bc364872707ae17b406186151a262afa0e1c109083e1fa43ee847f029e2b9c5aa807b019201941528c550031042605280910fee10843f84031801200c408441ab95ea1dca0ccc3b503550426084842502f6059c3bd80dd09b21d12084c617090e06643f1810902ee05ec3aa87cb09b22eac3f58c190f75042623585d7065a0cac0844199890e11ac2eb832d06560664084c1090e4d066630b84a100461ea4174846b064e0cac0cc838700ea05f40a6847b0fd6109c60c875501a61eea0ccc46b090e175c196832b0d6e042636e813d0f0503f6193832d06560e1435e872f055a17ba06ec78308421e02052c7cb08421f1a018c0a50c2e121c23585d7065a0cac01884d902a210bc167856901fa17b2018c0a50012037430b841f0062034c0658bab187a01d40848297026a04ec0798025003201e40b383270efe1dcc1d981988213032c0b38c3d00ea2eac069846b03b20a7c03c8065027500c630b848708d6175c196832b0062038460c80fd8e4e1b7409e827680630b7c30b848708d6175c196832b01c23064018872681c3059c3bb40318e661b7409e803081bb02946018286814b00240418427014a058c3c040a582c611ec12586d900ea0b7c06e877705ae185c235832700621cdc35c87290d3e17b40e2877e8063181c3ba863b17d9008e28b81fc801303f400480a5004605dc018808382ce1d12018c617090e059c2358327065605ec3bd84d90f0209943bb8bab187a1dfc03a83b30105008e0118009014a03f401880e1090e176416880c3021204f40b1825d185e1d4a084c1770e89038601180a50eba058c3c540318046029401887d702f21d72018c0230012029407e80e10212014430d84870bb20c9c196832b03d6070c23484a70dd61bb436e86b9070a14442fc81950062170451741eb875a070e0bc87508213008c3a681770149038616880fc8047042430a80e101fa008c1688bfb0fad008e01180fd01c2042430a8009014a070c24385d9064e030c06a80d103d6) (q (ReplayFast.packedGroup 6 0x2d6407c419b833608b2057cc1b07fd01b631b80b4805f085c59b4003983602ac125816302f6000c21a802f00da02bc0c1c167030502be1268167000601b40578894849b05ec094c167111902be04f8932805f18942d28129015e14fc01785c882f318940bc424b87fe2eac632416382c6300c124c16702f621da0bcc29f025205e4057853f005d070621a8c5e82f310d464a416999da01bc0e0416382d221d40b1882882d3306c0bc882d02d220320bcc16302f221da013c1c9004e22ea123c1771062185c4174243892a03a42ca8738845b0bf45fc41df84420b5434d81df0d06090a0efc5d70d321a6c348872903bd045e0768cf481d70b5c2eb8729022d010e1b88335008502ce30388a0804711f431785290be615dc61882b50a5e008c0758cd30165033611680cd1819091656081ce80570bb42408c330055039634b80e4848302fc68b423f85ea1a7211dc22719d508e632d82f8846b022c3044211967e0842117c517045e0e3a118cb3d071d08be33a872e843b122c62d421182ea18ec40288228337198c0cd420b88da308205acc790b020b9c6658299188e201405a403d920a00f462e41bb8a2217c20d7c163030501360118621008e01342258491037615dc30585430165036e312854701b6331465a418f831e340a01dc5810075060635e8342811f15142bd4003811e060400183fe83170c2458e41838316186c30e88a28303200c04783050306083a047c3ff0302023c0b381771025023e04783ff035e18ec402881c835f058c1ff808f0c762014432408f893a023c04f81af0961023e04f81770402082c30b808e841f18ec40288008417059c40d420182ce2062047c08f159a202a0fec171100d07e665381e6816b0af41294073816a01ca0cdc5d7033506ee30f81ba815b0a6c05641f7854e1c2a036c62f00d900b6312802c82531894094409b830e026a004c339066e00220d0c67f11d5007e00f8606807b337c482402f87821614059402b834200bc015803c83eb2b041b541cd80ce07320ecc23103b1073615081cc80b30d3402c41f38116023443e41d588be0752003c55d000d07be0f180fc83db07cc26b81ee83ab11742b282cc80e700640b98072838707540e141eb854e34020f4c08b011a21da0f2c5850ba507161718c9682ab0ba40b980b501a205520c4c1cb179e0daa088c4810b5206240884195889a2ee205bc377016d00ce019836a8313167c2db8189032906a603c80ef81e603ba0b9c079035104ae0798415009604ca062c4331971027e24e809f002e300c258409f8256027c06283fe825705cc04f8615180a05ec0b382e90256014c0c5c8970c2e22520b9c2e9013e002c0c5412b83a6126c1868547025616bc2d881728317059c0bd82e902a2223c04f8053112a071443f818b112e151c581418b890e10d40b0809f03a612742b78c1905ae1c9c39687330d0a07940d385ad01ea0c2414a8c8704e632e410f818a83cb058417482fb044218142c58cb903162afc0a6844d089601e420b80ef81de00620c5c2e9018603241238019031601e40f741c79036185c40c409f838e027c052c63b06460a8c545408f85fa023c05241e381de032409a41c581b2071207ec43301f9076605a82cc838f300c04f40fd8032019462a409f87fe05840e280fd0946059c561817b111a0ecc17483ff02a210d443f8615111e21dc1748053112a185c2b788970b6602bc10882bf012e02345508aa30a9a027c67840fd87fe058407e81c581a6032c61e8079003203cc08ac435022903f60bd816707fe071444b8161038e22541688add019201e400c80f30b4a03f420c41c782ce05ec43f81c5112e2b0c44682e902f60ffc0a88167111e306439386c110ee126c1d985a50c4a182c29a8485011a30020e2c167158605ec44680cf10ed070e03c8073089e05f2056c2e9015906de31a804483630e4425740b98c4202e2063c62f0a5601342488577018d04b60d88c8c8173151c0968c530896324c2d1859d036e02e462641bb892203aa0dbc0eb17fd06be0c381e88357078c68141a980fa0062014c3bf0051062629885230165036e64e8547061a1894656860d0b3a036a0b6c1af00be33fa04fc2a70ba2027c2e9855d19ee164a055cb3f015605b20b9c0db009e2b5a0b6c15d02da059444e416d82f605720b0c2e9151d057649381671121056616f800b854a2c82004c00b001102ae60180aa821f177c1174009801212f2005c0090015042630c80ce81f70b7439d40e388de15bc2f840e1842e07440c440ab967e02aa06ec341086e06a2067c3a70d8a181a055c0ab1086057c44e40c58c763012055c16702ee2052052c53d075a2fda020c4810081028e16f862c813f06ec2e8408381ae083a014c0cf15e5007630f80288013002400e816d02e605743bd8c030e8901b621a83c118f2160414f80b90b521732014c5db18fe31e41738581089a112c292851f005203ac15e85670c16150c05c402d853e161c66640238a7e04b200ecb3f0f0e2cfc1348b3f0f0e002459f815918061d62004cb3f003a1dac004841f065a0cac01687ed0f0e04f403687f90bae11bc01187f30846123c3ac86dd0e4e027c3fd80830c2a079460c87c30f7a0a5411382e501a630f455e813502762f5c076807900c9027e59f801d0f0e00b43f680230fe6002421187590ed6) (ReplayFast.packedGroup 6 0x400282ed030a24b45f3807b036d00160008015000a024459f8938800b001430a801505be2f940a185db185617e456e82d1017e076c1668307182e1c7400e40158002002c00286150bf2144400a8c2915ba01d400f8113124a247c47683af06e611b416a838b194e00f200fc0011236240449088e9075e0dcc23682d5042e074465440058002122c04b801f05be136401180051272228c49a893703e618fc09e837308da0eec4d48be50c8a08e448b400581460012011c2df012e0fac0a185db15ba0b440648637182e010461585f917ca00340ed80bf02020b3418381f3153622fc074886a803f0004005809715ba30a403a801f0c6a17e42888113112e249448f81f3077611b41d789a90281007e0008893123624b4490808b075e2b941dd846d0bf226a42888140803b000446f4015800211cc0de892c801724ac089892e800b00040488938800305ec0004003853e06340568bfd020d000600180050002052410740059806000e000814918c9000600080a507fe00066018005093a005c00580a9013e02ac241846b00062bd45618015041204a421081670766000200ac00b01522b0c00a8167111a033c124401582ce000c44b4001805a129c00086eb0e661352002c177000a00540fe8c0310bd005600287ff0142002c0548005002a031c42b4015801602a400e8015090e0ec401c8443003d007604f80ab000a10840538124800b05dc0028201000a300c0f74005803a00fc005800507fd00560018167109e05dc0018015125e300c42240158016008c020863701520052011c0030016001441f400183a60ba40a1809510fe034c1458ba90002062a010c0d5009a033421d8173009203c200ec00b000b014c0544003893a001402580850006007400b8c3d07fd000e025808505c60084002849d02c6000c05780171586034c0118c4f187a160c03a816703ae0ec40bd81ef0412108404d404f81d2016a025c021000a05ec0b3887e805b120c00580f8804300840028c64804705441ff402182f600140058021013e02a41ff4021800a02ac241800b07fe02a45618af512320ec410484210776067c25381ef0dda187c05e401d83a60c342a3804e800b01743ff800b000a02a2005c02100460074005861b199e05c404e400b804600840b3800b199e05c44254023803a059c0058023110e186c43f40218016060c00ec17b02ce002c011887f003a059c005802310fe18540108c53089605c442586f507fd00861d881670016008c43f8003015e00b4447842102c62254235849d0096034c010888d187a01d404dc29f0bae026c65b83730d6e21c41c58511038a343a04dc09703d20dcc10e8441133500860b3800b0046008443f405b827a066a010c24b0017185401080b502ce05dc011880f0042016c30a809b02ce008c0108c0911020b84005816300b6221c33f886e8137027c04d40218246016c0118021048d016e02d8cd7015d016e011805b02ce05dc407405b8122008c02d80ec817b30ac3658569029d02de15381b3017a043413a8127039502760b3884e8047008c30a804b013a02dc00a812e816f012c05b80bb00a6185403481a5013a127406e808f1a1d037602580b70046027456e82d10c2a011403785f90a3e30ac2be82ed0bb6050c30a82410882043205bc09d0046060a04ec04b0c2a008400a802302ce05dc01081c6802b0054022404b84763192014c3b501ba0d0421b802906ca012c03f8b0b016e116a04dc0fb06420afc0fa809d1a322e340e6403f807e005600a809a821b0a5405e85d0809b11ec685402380460c1c02682df01222ca4545404d8476008e0bd8189017201340868023049224640b38c65026e075c4368c6105aa074403b851103f230820c4c3ff0c2a08cc433811b054e07046328055854e110403381f70ba204e406a81bf00aa001c122818882370a9c0e080db023605b4578844100ce073a122c4bf076a110416140c181de030400c423b8c2a20146018800835f175c2b78bc0825f06bc09740038466000a0fac2eb19f9073e0fa81ce841b0194567801881db059c0b888488153300c09b817b01da02a466081ee8413059c44741ef82ce2252054c0a918ca06d616880bb040e16a41a58121083102a663280ed02f602ac0b3848305a2030c6148469111e0ecc21083bb015103b60bd80ed025106661538067048a33a20a7cc4307a904de0bd816710e103b60b3817b090a31940a7808510fe0ec4076889510ce04dc03d81b50332223a0dac19f083e108415381ef015504de0a7847f02861c8c5a48153111e032415d819f083e108415380ab076a019c1b6813901fa103c2068ad481db014463240cd81da0332078c29501e204da08bc295036a0c2408b80188153129c37686cb015103e6210819e810b048c1ff820d175608cc0428003187a003e006800f01a60a7c07c81f70475075e0bd888c81f30fac0eb4085841a03e45d58c3d001a003c069829f010a075e0808441026902161068c3d17560034007829f01a603e465e8025010a075c5a386f50896113417283c1086a04540418be9033a0af4104420d82463192092c17102f6216a091cc03015d03de3128c5281072ccc04780f701ae020c10682bd024a094207cc0d305ca050c113830901f2048a126cc3d1756003c0068100825f04bc41f861d108908b62de855881f3)))) (q (q (ReplayFast.packedGroup 6 0xdc22281de803b000400f8911000a002400e88e9004e246c44985e301160be4330873d118a0a9c015892d17d600a4011402b8c4a046a013c001122233942b4856f124210ec5a2845501ee24b41188615118a0a9c2e9401f800200744748009000a007c48d80211189008e30a83eb08820914003402188fe0a540b68293035a31c403f81c9004e018c560842d00e20e6200fc001052a145c0c0872f185a0e3c07185690c2a0abc490401d80020024002889301b60204496891b08e200744888021003e15bc016401f8b2a0c0416b801b0c2a007a010c5350469007e07482210aa614442f887270cb21a2417c808704cd007600080050012074c1748309003a15bc0108920803b00041748143000a074c184810f00120034040891b06e6224c045829508e2036c496813d05ae175c00e861502c22bd4490821d003e1c9c0dd81f0803f2ef4666401d8602123c09e85d70bda1c9c32c87330dba064c1fc8604801b2b6c0d681eb01ad00260008009003e00040048005003a00ac05d812d1a190026000892b00120014449800d004600ac017861500d202ec0d2808f118900be0008911044205fc1218279116a068c09f4023800224ac00ec0c700090036000892b000a031c015862f18c6318405d857d0a3e02dc462400980020014004801f0002001405c800b82ca2282004c001125602e44964005800a0034628800b003a0b7c26c80a310ea23d447c813d091e0eec00488f70c7a0c0c47780e90b2a022c0c980230c1100760068c51000a002c478816510e90026002800d18a2002c61488f507762b7403a811311f2176443a843f0c6212bc2fc81b10756144400488f28017300c00e800b001a31440028031158600bc01c887f0212220201cc16502d6241a018c01d001600346288005006218640b28acd10dd00c6628843f11ca32dc0cb8908805f0a54006843f01be05140b080790026083200ec00d02263144002890f001a044c0028c5102ca221a005c00d0e3a00346288005001622140b2890c8017044c628800a801b00040068879000205946018900801b300c006401b967a17b2006c005003600bc14f80d307d630f45d5800d0002001400d802f187a0b945d58151003a058403c803102ca000c43440318002069c449891b124203a42478030801b09340068131026a00940338ba680630eec02d401d989e007200dc2590002001401780d3007600740188bab0036059444c81091141006e0008005005e00c437a84651756224c496801b123500c617280d3052a089c5d48143173e30f45d58168803b000444f8165003900be000801512150076000892b189e242a00ac0011105001659f8001003a005400282d7058e21e410c802f01aa00e430c88a1020a222c1108af510e600c40e885d708e2145c03b8b3b01c22f642b48677088e03941f24039800200bc00e8879000a2bd443986e7006300a444c402f800200740028015005e21e410c8311062e025c0468d0f054e2a72017c001113621e42f1823318321c9c434873301660fac3128054803b059400acb3f180600040028893120204f4247808905fa00e4496801d11d2085c0e8803d12220a5400a872312420eec2b78b3b123611fc5a4815301860adc15a802f08de15bc36580eb023a010c1eb4015800200144498901011200e4496801d11d2085c01e8911052a00fc00a892101aa10ec066803102690056000807b08fe01d44808089007224b400e88e9042e00f4488829503a2123c1dd856f08de005406180c900fe2ed400086cb07aa107c56888c4802b074417e813d157e0adc15a8015005f196c33d8cdb02ad0056237856f0bae1b2c017801507aa2a6420f8345026900fe0008075120223a40e8821711260bf4044813d05ae175c48d8b870a2e2cec5ec856f046e08f449080d5153100760008039125a240417481511586248400e891a807b0bf409e82d70bae03a4110859505f2182432d865f0cba0acc33e868b03fe064201cc00112020bf4044848f027a0b5c2eb803911d2085c0e8803d0566087c1108911052a0c2c101403d80020bf432d867b05f2081466a891080730004016800105d21894480848f027a0eec2378ac3123600e448885a7021603fc20f8abf06e6030c0d74039891e013a017c1d105ae175c33881aa805b2bd449040238cb6197408e86490742101200ec46f00350016002801d0046059443d40238046000400e800502ca21e200ecb3f0039008e00283110466044c005c63515ba0b442fc81db001500760008005003a007e0b2889e803b0004002801d02ca01440298d04803b00040b288a1037a06143108873113217e403b8511042a19dc34b81870416226a004c46d02810016601800500122b0c00e83b7003e23ac60f8615159a240a00fc63500d10076000800900a224aa00ac671031d00260028009112a240c48e801515ea0682004c5fd046612041768c2915ba0b440048473196601bc005c6350bf2147c61584d305da176c0a1843f0aee0434005400980020b440618add00ea120424685d90f9e224c48d8901124204f41808089077611b43178c2b0bf2011402385690a2201ac47482d5042e07445ec81e7044a088c33786730cb219e436e86cd02ae00bc1ba83d701ce14ec0044015923a051c491400b97be345a002c001000a002c0488c09042624e2005c0010016) (ReplayFast.packedGroup 5 0x8e014815b00450086018815b004100ee03c80ef0229000600082108073000448a4037800221e201ac00110c500ce000889c8063000444c402f8002224a016c001125500ae000891a805300044394027800223a2011c00110a900860008860803f0004480401d8002227a00dc4750dea003200ac00110b1001e0038005053602b406980ab045230f40b0807902e603bc02f8130801b00140558435001a0054003801b00020ed40cc88c4803700140558435001a000400d8015000e23a4485891b003e248406a81f70039007e000892b0a2e32fc071401b802a001405584350902046410382a70039005600280ab086a003400a400f8002003a00ac0150c4a0014055801503820a9c68740158002007c003800501560bcc0b28015113e21cc450821b0c32006c5668879004200d444d80d507790086000827904f6222c0f08d0e803f00140da80aa80370004011889e802700044748ce71255004600088e2801300044344007980600140558435001a001405580090022074c0b082e9086a001c0818ad703e201e400982a700360304049809880370d3403080328027001405580ef03c604e400c805f1a1d001e00280ab05d210d40038013019204840ca8153018a05ca009c16105d22afc0a681a90329001e00280ab0012014c0b081d305d2054421a81e301fa01e40be814d032a047c56b81ed01621544003401182c210d417485ad01ea045c0ca807902a5002600280ab086a0024006c49703f5002600280ab001a16b42d2830f020604440b08ac305d210d404b81c301de002415381b90026006c0088abf0266112c20a83590459004e00280ab0026019402c4009800a02ac07781e30272006402f8008801b025c00280ab02c2070c0778435032a319c1748abf018a0032004c01d00020594450889f0c32002200ec0011189006e174814301a20324006846103b10046174844d078605540ea400f99f62282006c0d1019201ca004c00110f2226406788a0800b00140048ac70007000c0048c3d1756003a005c29f0456331a001c00918a230f406c80790006343a004c01100020014004815912160054004c00502b200040028009003a002c30a861902ca2284000811b10d1002e000800b003a002416b8005001a0204177801b111621cc13d821b006a007c11f889b0ad2228406a843b0e4a115407b401b82ca0072006c02700020b5c06d81651142222c44c847100362bd466c400b800200740048005001a1864611800a801b0004002801d001a02040108d0c801b001400e8009001a009e0b28022801b0004184814305d2074c087800d1a19008e00088731982226200fc2d70632)) (q (ReplayFast.packedGroup 3 0x30f4069829f000a00cc21a813b168e00fc627801d006201d400582e5005e003c11780370106002200fc0291806007c0698005006600f403e803a803f300c0178311002d003e0bc800e803318ec4028008802b2c6c00a401380da313c00b4011806a056c00e4003805a004c30a801702ea11fc015844b089a175c006803d0006034c172800b053e01d40ae8179086a00fc065811503ca04ac09d8173004a009c5a380190a2e0b64037801101ae020c5eb819d02950046013802f007204f42298451003e0c3c0088ac88027005c0ba800d007a000c0ae80cb01a611fc08a80f302e6004a01fc0d301ea045201ecc3d0019) (q (ReplayFast.packedGroup 2 0x64001c1751806005c002800d01a6000a002c017000e00345d580048007005c004800d0dea0b44001400982de002400d8d0e8013211c0b28850800b300c00580d31946002400181650009002e00b8009052e008c0108015042e074400886e7167618542b48ccc8013004c0ba80570961001600f81dd1756) (ReplayFast.packedGroup 0 0x167e000c601800102be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19311 : (runProg 6 (evenMask 217) (s19311,get4 s19311 0) p19311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h79 h80 h88 h100 h103 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4905 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,(R Z6460 u88 88),Z1167,Z1167⟩,Z2211,Z3228⟩,⟨⟨Z293,(R Z5238 u79 79),Z293,Z293⟩,⟨(R (R Z1435 u20 20) u60 60),Z6692,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u109 Z2365 109),Z3547⟩,⟨⟨(R Z564 u79 79),Z5537,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u29 Z1569 29),(R (R (R Z2651 u20 20) u36 36) u56 56),Z3795⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6076,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1941,(R u124 Z2985 124),(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4945 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z6520,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2243,(R u120 Z3292 120)⟩,⟨⟨(R u8 Z359 8),(R Z5306 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1456,Z7145,Z1456,Z1456⟩,(R u16 Z2453 16),Z3632⟩,⟨⟨Z594,Z5733,Z594,Z594⟩,(R (R Z1656 u80 80) u88 88),(R u120 Z2764 120),Z3861⟩,⟨⟨Z934,Z6152,Z934,Z934⟩,(R u39 Z1989 39),(R u124 Z3029 124),(R Z4309 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5027,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,Z6572,Z1323,Z1323⟩,(R u124 (R u100 Z2288 100) 124),Z3318⟩,⟨⟨Z455,(R Z5364 u20 20),Z455,Z455⟩,(R u93 Z1492 93),(R u113 Z2515 113),Z3680⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5902,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u100 Z1749 100),(R u120 Z2817 120),Z4051⟩,⟨⟨Z1017,Z6220,Z1017,Z1017⟩,(R u109 Z2121 109),(R u124 Z3090 124),Z4479⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5160,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1370,Z6628,Z1370,Z1370⟩,(R u109 Z2325 109),Z3465⟩,⟨⟨Z512,(R Z5417 u20 20),Z512,Z512⟩,(R u93 Z1530 93),(R u49 Z2576 49),Z3737⟩,⟨⟨(R u16 Z783 16),(R Z6008 u116 116),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u100 Z1859 100),(R u113 Z2933 113),(R Z4123 u79 79)⟩,⟨⟨Z1111,Z6288,Z1111,Z1111⟩,Z2184,(R u109 (R u93 Z3151 93) 109),Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4921 u20 20) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1195 u88 88),(R Z6476 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2224,Z3237⟩,⟨⟨(R u8 Z308 8),(R Z5247 u79 79),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1440,Z6712,Z1440,Z1440⟩,(R u45 Z2386 45),Z3572⟩,⟨⟨Z573,Z5599,Z573,Z573⟩,(R u93 Z1590 93),(R u49 Z2682 49),Z3811⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1947,Z2997,(R Z4236 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4966,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),Z6535,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2266 u36 36) u60 60),(R u124 Z3297 124)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z5331 u20 20),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1469 29),Z7369,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2478,Z3639⟩,⟨⟨Z601,Z5742,Z601,Z601⟩,(R u49 (R u1 Z1675 1) 49),(R u120 Z2774 120),Z3874⟩,⟨⟨(R Z959 u20 20),Z6167,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u39 Z2003 39),(R u124 Z3033 124),Z4347⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5060 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,Z6584,Z1343,Z1343⟩,(R u45 Z2312 45),Z3333⟩,⟨⟨Z486,(R Z5372 u20 20),Z486,Z486⟩,(R u93 Z1497 93),(R u49 Z2524 49),Z3707⟩,⟨⟨Z671,Z5946,Z671,Z671⟩,(R Z1789 u36 36),Z2831,Z4075⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z6244,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z2150,(R u124 (R Z3099 u116 116) 124),Z4528⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5203 u20 20) u79 79),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1394,Z6644,Z1394,Z1394⟩,(R u45 Z2331 45),Z3503⟩,⟨⟨Z531,Z5459,Z531,Z531⟩,(R u93 Z1534 93),(R u49 Z2588 49),Z3756⟩,⟨⟨(R u16 Z787 16),Z6024,(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R u100 Z1867 100) u116 116),Z2946,Z4163⟩,⟨⟨Z1127,Z6412,Z1127,Z1127⟩,Z2188,Z3176,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4926 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1199 u88 88),(R Z6492 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2235,Z3261⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5262 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u124 Z1446 124),Z6839,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 (R u39 Z2396 39) 45),Z3589⟩,⟨⟨Z579,Z5658,Z579,Z579⟩,Z1606,Z2734,Z3830⟩,⟨⟨Z923,(R Z6124 u88 88),Z923,Z923⟩,Z1966,Z3015,(R Z4277 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1304,Z6544,Z1304,Z1304⟩,(R u124 (R u100 Z2276 100) 124),(R u124 Z3302 124)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z5343 u20 20),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u29 Z1478 29),(R Z7680 u88 88),(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R Z2487 u80 80),Z3647⟩,⟨⟨(R Z612 u80 80),Z5797,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),Z2778,Z3878⟩,⟨⟨Z969,(R Z6188 u88 88),Z969,Z969⟩,(R u39 (R u8 Z2039 8) 39),Z3042,Z4380⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5077 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,Z6600,Z1354,Z1354⟩,(R u109 Z2316 109),Z3357⟩,⟨⟨Z496,(R Z5397 u20 20),Z496,Z496⟩,(R u29 Z1502 29),(R u49 Z2530 49),Z3715⟩,⟨⟨(R Z720 u80 80),Z5968,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u100 Z1845 100),(R u120 Z2880 120),Z4087⟩,⟨⟨(R u29 Z1044 29),Z6256,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2157,(R u124 (R Z3103 u116 116) 124),Z4534⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5211 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1408,(R Z6656 u116 116),Z1408,Z1408⟩,(R u45 Z2337 45),Z3528⟩,⟨⟨Z546,Z5510,Z546,Z546⟩,(R u29 Z1555 29),(R u113 Z2612 113),Z3762⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z6040,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,Z1871,(R Z2967 u60 60),(R (R Z4190 u20 20) u79 79)⟩,⟨⟨(R Z1143 u88 88),(R Z6428 u116 116),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2197,Z3183,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4935 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1209 8),Z6504,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2239,Z3268⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5280 u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u124 Z1452 124),Z7042,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2411 109),Z3614⟩,⟨⟨(R u16 Z583 16),Z5718,(R u16 Z583 16),(R u16 Z583 16)⟩,Z1628,(R Z2755 u56 56),Z3850⟩,⟨⟨Z928,Z6140,Z928,Z928⟩,Z1975,(R Z3021 u60 60),(R Z4292 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5006,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1315,Z6560,Z1315,Z1315⟩,(R u100 Z2283 100),(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R u8 Z372 8),(R Z5357 u20 20),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1486 93),Z7739,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2499 49),Z3672⟩,⟨⟨(R Z616 u80 80),Z5868,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1730,(R u39 Z2803 39),Z3883⟩,⟨⟨Z984,Z6204,Z984,Z984⟩,(R u120 (R u100 Z2073 100) 120),(R u124 Z3081 124),Z4435⟩⟩,⟨⟨⟨Z139,Z5110,Z139,Z139⟩,⟨Z1359,Z6612,Z1359,Z1359⟩,(R u109 Z2320 109),Z3460⟩,⟨⟨Z502,(R Z5406 u20 20),Z502,Z502⟩,(R u29 Z1509 29),(R u113 Z2556 113),Z3726⟩,⟨⟨(R u16 Z778 16),Z5992,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u100 Z1851 100),(R u120 (R (R Z2892 u88 88) u116 116) 120),Z4103⟩,⟨⟨(R u93 Z1083 93),(R Z6272 u116 116),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2176,(R u45 (R u29 Z3121 29) 45),Z4548⟩⟩,⟨⟨⟨Z281,(R Z5230 u79 79),Z281,Z281⟩,⟨Z1413,(R Z6672 u116 116),Z1413,Z1413⟩,(R u109 Z2361 109),Z3536⟩,⟨⟨(R Z559 u79 79),Z5520,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u29 Z1565 29),(R u113 Z2616 113),Z3773⟩,⟨⟨(R u16 Z796 16),Z6064,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1924,(R u124 Z2975 124),(R Z4210 u79 79)⟩,⟨⟨Z1154,Z6444,Z1154,Z1154⟩,Z2205,Z3208,Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4910,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1169,(R Z6464 u88 88),Z1169,Z1169⟩,Z2212,Z3229⟩,⟨⟨(R Z295 u72 72),(R Z5242 u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6696,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u45 Z2383 45),Z3564⟩,⟨⟨Z565,Z5540,Z565,Z565⟩,(R u93 Z1580 93),(R (R (R Z2652 u20 20) u36 36) u60 60),Z3797⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6080 u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1943,(R u124 Z2986 124),(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4947 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1260 29),Z6524,(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2246,Z3294⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z5312 u79 79),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u124 Z1457 124),Z7155,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u16 Z2454 16),Z3633⟩,⟨⟨Z595,Z5736,Z595,Z595⟩,(R (R Z1657 u80 80) u88 88),Z2769,Z3866⟩,⟨⟨Z936,Z6154,Z936,Z936⟩,(R u39 Z1996 39),(R u124 Z3030 124),Z4319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1329,Z6573,Z1329,Z1329⟩,(R u45 Z2299 45),Z3324⟩,⟨⟨Z459,(R Z5366 u20 20),Z459,Z459⟩,(R u93 Z1493 93),(R u113 Z2521 113),Z3682⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5914,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u100 Z1750 100),(R u120 Z2818 120),(R Z4054 u79 79)⟩,⟨⟨Z1018,Z6224,Z1018,Z1018⟩,(R u109 Z2122 109),(R u124 Z3091 124),Z4495⟩⟩,⟨⟨⟨Z181,Z5185,Z181,Z181⟩,⟨Z1380,(R Z6632 u116 116),Z1380,Z1380⟩,(R u109 Z2328 109),Z3467⟩,⟨⟨Z518,Z5426,Z518,Z518⟩,(R u93 Z1531 93),(R u49 Z2577 49),Z3738⟩,⟨⟨(R u16 Z784 16),Z6012,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u100 Z1862 100),(R u113 Z2934 113),Z4143⟩,⟨⟨Z1116,Z6291,Z1116,Z1116⟩,Z2185,Z3158,Z4599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4922 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1196 u88 88),(R Z6480 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2225,Z3258⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z5253 u79 79),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1442,(R Z6719 u88 88),Z1442,Z1442⟩,(R u45 (R u39 Z2393 39) 45),Z3575⟩,⟨⟨Z575,Z5603,Z575,Z575⟩,(R u93 Z1592 93),(R u113 Z2708 113),Z3813⟩,⟨⟨Z883,Z6100,Z883,Z883⟩,Z1948,Z2999,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4967,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),Z6536,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2267 u36 36) u60 60),(R u120 Z3299 120)⟩,⟨⟨(R u8 Z365 8),(R Z5334 u20 20),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1471 29),Z7376,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R Z2483 u80 80),Z3641⟩,⟨⟨Z605,Z5745,Z605,Z605⟩,(R u49 (R u1 Z1678 1) 49),(R u120 Z2775 120),Z3875⟩,⟨⟨(R Z960 u20 20),Z6168,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2030,(R u124 Z3034 124),Z4351⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5062 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1347,Z6588,Z1347,Z1347⟩,(R u109 Z2313 109),Z3335⟩,⟨⟨Z488,(R Z5383 u20 20),Z488,Z488⟩,(R u93 Z1498 93),(R u49 Z2525 49),Z3708⟩,⟨⟨(R u16 Z682 16),Z5956,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u100 Z1799 100),(R Z2839 u103 103),Z4078⟩,⟨⟨(R Z1039 u116 116),(R Z6248 u88 88),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2151,(R u124 (R Z3100 u116 116) 124),Z4531⟩⟩,⟨⟨⟨Z194,(R (R Z5207 u20 20) u79 79),Z194,Z194⟩,⟨Z1395,Z6648,Z1395,Z1395⟩,(R u45 Z2332 45),Z3505⟩,⟨⟨Z536,Z5462,Z536,Z536⟩,(R u93 Z1535 93),(R u49 Z2589 49),Z3758⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z6028,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,(R (R u100 Z1868 100) u116 116),Z2952,Z4171⟩,⟨⟨Z1131,Z6416,Z1131,Z1131⟩,Z2189,Z3180,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4928 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z6495,Z1200,Z1200⟩,Z2236,Z3263⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z5263 u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1447,Z6876,Z1447,Z1447⟩,(R u45 (R u39 Z2397 39) 45),Z3591⟩,⟨⟨Z580,Z5662,Z580,Z580⟩,(R u16 Z1623 16),Z2742,Z3843⟩,⟨⟨Z924,Z6128,Z924,Z924⟩,Z1969,Z3017,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4991,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,(R Z6548 u116 116),Z1307,Z1307⟩,(R u100 Z2277 100),(R u124 Z3303 124)⟩,⟨⟨(R u8 Z369 8),(R Z5345 u20 20),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1483 29),Z7688,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2490 49),Z3649⟩,⟨⟨(R Z613 u80 80),Z5800,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u113 (R u65 Z1705 65) 113),Z2785,Z3880⟩,⟨⟨Z971,Z6192,Z971,Z971⟩,(R u8 Z2045 8),Z3044,Z4396⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5083 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,Z6601,Z1355,Z1355⟩,(R u109 Z2317 109),Z3359⟩,⟨⟨Z497,(R Z5398 u20 20),Z497,Z497⟩,(R u29 Z1504 29),(R u113 Z2553 113),Z3716⟩,⟨⟨(R Z721 u80 80),Z5980,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u100 Z1846 100),(R u120 (R (R Z2888 u88 88) u116 116) 120),Z4095⟩,⟨⟨(R u93 Z1070 93),Z6260,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2158,(R u124 (R Z3104 u116 116) 124),Z4535⟩⟩,⟨⟨⟨Z244,(R Z5217 u79 79),Z244,Z244⟩,⟨Z1409,(R Z6660 u116 116),Z1409,Z1409⟩,(R u109 Z2358 109),Z3530⟩,⟨⟨Z547,Z5512,Z547,Z547⟩,(R u29 Z1556 29),(R u113 Z2613 113),Z3763⟩,⟨⟨(R u16 Z793 16),Z6052,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u45 (R u39 Z1873 39) 45),(R Z2968 u60 60),(R Z4195 u79 79)⟩,⟨⟨(R Z1145 u88 88),Z6432,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2198,Z3205,Z4675⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4936 u79 79),Z35,Z35⟩,⟨(R u8 Z1215 8),Z6508,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2240,Z3274⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5293 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1453,Z7067,Z1453,Z1453⟩,(R u109 Z2420 109),Z3615⟩,⟨⟨(R u16 Z584 16),Z5720,(R u16 Z584 16),(R u16 Z584 16)⟩,(R (R Z1653 u80 80) u88 88),(R Z2756 u56 56),Z3854⟩,⟨⟨Z930,Z6141,Z930,Z930⟩,(R u39 Z1983 39),(R Z3023 u60 60),(R Z4293 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5007,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,Z6564,Z1316,Z1316⟩,(R u124 Z2284 124),(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z5358 u20 20),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u93 Z1488 93),Z7740,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2502 49),Z3674⟩,⟨⟨(R Z617 u80 80),Z5874,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1733 u36 36),Z2805,Z3884⟩,⟨⟨Z985,Z6208,Z985,Z985⟩,(R u45 Z2084 45),(R u124 Z3084 124),Z4447⟩⟩,⟨⟨⟨Z141,Z5141,Z141,Z141⟩,⟨Z1360,Z6616,Z1360,Z1360⟩,(R u109 Z2322 109),Z3462⟩,⟨⟨Z503,(R Z5407 u20 20),Z503,Z503⟩,(R u93 Z1527 93),(R u113 Z2557 113),Z3729⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5996,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,(R u100 Z1853 100),(R u49 Z2895 49),Z4104⟩,⟨⟨Z1091,Z6276,Z1091,Z1091⟩,Z2178,(R u109 (R u93 Z3141 93) 109),Z4549⟩⟩,⟨⟨⟨Z282,(R Z5233 u79 79),Z282,Z282⟩,⟨Z1414,Z6676,Z1414,Z1414⟩,(R u109 Z2362 109),Z3538⟩,⟨⟨(R Z561 u79 79),Z5521,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u29 Z1566 29),(R u113 Z2617 113),Z3774⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z6068,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z1930,(R u124 Z2976 124),(R Z4211 u79 79)⟩,⟨⟨Z1155,Z6448,Z1155,Z1155⟩,Z2206,Z3209,Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4916,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1172,(R Z6468 u88 88),Z1172,Z1172⟩,Z2215,Z3234⟩,⟨⟨(R Z296 u72 72),(R Z5245 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6700,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u45 (R u39 Z2384 39) 45),Z3566⟩,⟨⟨Z569,Z5541,Z569,Z569⟩,(R u93 Z1581 93),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z3799⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6084,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1945,(R u124 Z2987 124),(R Z4234 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4950 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1261 29),Z6528,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2249,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5318 u20 20),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u124 Z1458 124),Z7165,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u16 Z2455 16),Z3635⟩,⟨⟨Z599,Z5737,Z599,Z599⟩,(R (R Z1658 u80 80) u88 88),(R u120 Z2771 120),Z3868⟩,⟨⟨(R Z957 u20 20),Z6156,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u39 Z1999 39),(R u124 Z3031 124),Z4327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5056,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,Z6576,Z1330,Z1330⟩,(R u45 Z2301 45),Z3325⟩,⟨⟨Z475,(R Z5368 u20 20),Z475,Z475⟩,(R u93 Z1495 93),Z2522,Z3684⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5922,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1763,(R u120 Z2820 120),(R Z4055 u79 79)⟩,⟨⟨Z1023,Z6228,Z1023,Z1023⟩,Z2136,(R u124 Z3094 124),Z4519⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5194 u20 20) u79 79),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1383,Z6636,Z1383,Z1383⟩,Z2329,Z3498⟩,⟨⟨Z522,Z5432,Z522,Z522⟩,(R u93 Z1532 93),(R u49 Z2578 49),Z3739⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z6016,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R (R u100 Z1865 100) u116 116),(R u113 Z2939 113),Z4147⟩,⟨⟨Z1117,(R Z6404 u88 88),Z1117,Z1117⟩,Z2186,Z3169,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4923 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1197 u88 88),(R Z6484 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2230,Z3259⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z5259 u79 79),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u124 Z1443 124),Z6723,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2394 45),Z3581⟩,⟨⟨(R u16 Z577 16),Z5606,(R u16 Z577 16),(R u16 Z577 16)⟩,(R u93 Z1594 93),(R u113 Z2714 113),Z3816⟩,⟨⟨Z920,Z6108,Z920,Z920⟩,Z1949,Z3011,(R Z4251 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4968,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),Z6540,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u100 Z2270 100),Z3300⟩,⟨⟨(R u8 Z366 8),(R Z5338 u20 20),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1472 29),Z7522,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R Z2484 u80 80),Z3642⟩,⟨⟨Z606,Z5746,Z606,Z606⟩,(R u49 (R u1 Z1679 1) 49),(R u120 Z2776 120),Z3876⟩,⟨⟨Z967,Z6172,Z967,Z967⟩,(R u39 Z2032 39),(R u124 Z3035 124),Z4367⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5068 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1348,Z6592,Z1348,Z1348⟩,(R u109 Z2314 109),Z3339⟩,⟨⟨Z489,(R Z5385 u20 20),Z489,Z489⟩,(R u93 Z1499 93),(R u49 Z2527 49),Z3710⟩,⟨⟨(R Z718 u80 80),Z5960,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u100 Z1800 100),(R u120 Z2869 120),Z4079⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z6252,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z2152,(R u124 Z3101 124),Z4532⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5208 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z6651,Z1406,Z1406⟩,(R u45 Z2334 45),Z3506⟩,⟨⟨Z541,Z5463,Z541,Z541⟩,(R u93 Z1536 93),(R u49 Z2590 49),Z3759⟩,⟨⟨(R u16 Z790 16),Z6032,(R u16 Z790 16),(R u16 Z790 16)⟩,(R (R u100 Z1869 100) u116 116),Z2953,Z4183⟩,⟨⟨Z1140,Z6420,Z1140,Z1140⟩,Z2191,Z3181,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4931 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,Z6496,Z1203,Z1203⟩,Z2237,Z3264⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5266 u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u124 Z1449 124),(R Z6974 u88 88),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2398 45),Z3595⟩,⟨⟨Z581,Z5701,Z581,Z581⟩,Z1624,Z2743,Z3847⟩,⟨⟨Z925,Z6132,Z925,Z925⟩,Z1971,Z3018,(R Z4285 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4996,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1309,Z6552,Z1309,Z1309⟩,(R u124 Z2278 124),(R u120 Z3304 120)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5347 u20 20),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u93 Z1484 93),Z7734,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2496 49),Z3651⟩,⟨⟨(R Z614 u80 80),Z5816,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1712,Z2787,Z3881⟩,⟨⟨Z979,Z6196,Z979,Z979⟩,(R u120 (R u100 Z2068 100) 120),Z3051,Z4403⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5097,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z6604,Z1356,Z1356⟩,(R u109 Z2318 109),Z3413⟩,⟨⟨Z498,(R Z5401 u20 20),Z498,Z498⟩,(R u29 Z1505 29),(R u113 Z2554 113),Z3718⟩,⟨⟨Z722,(R Z5984 u88 88),Z722,Z722⟩,(R u100 Z1848 100),(R u120 (R (R Z2889 u88 88) u116 116) 120),Z4099⟩,⟨⟨(R u93 Z1076 93),Z6264,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2159,Z3105,Z4536⟩⟩,⟨⟨⟨Z247,(R Z5222 u79 79),Z247,Z247⟩,⟨Z1410,(R Z6664 u116 116),Z1410,Z1410⟩,(R u109 Z2359 109),Z3531⟩,⟨⟨Z548,Z5514,Z548,Z548⟩,(R u29 Z1557 29),(R u113 Z2614 113),Z3765⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z6056 u88 88),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,(R u45 Z1879 45),(R Z2970 u60 60),(R Z4199 u79 79)⟩,⟨⟨Z1146,Z6436,Z1146,Z1146⟩,Z2199,Z3206,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4938 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z6512 u116 116),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,Z2241,Z3280⟩,⟨⟨(R u8 Z356 8),(R Z5298 u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u124 Z1454 124),(R Z7107 u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2435,Z3619⟩,⟨⟨Z585,Z5723,Z585,Z585⟩,(R Z1654 u88 88),(R Z2757 u56 56),Z3855⟩,⟨⟨Z932,Z6144,Z932,Z932⟩,(R u39 Z1984 39),(R u124 Z3026 124),(R Z4294 u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5010,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1317,Z6565,Z1317,Z1317⟩,(R u124 (R u100 Z2285 100) 124),(R u124 Z3309 124)⟩,⟨⟨(R u65 Z434 65),(R Z5361 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1489 93),(R u49 Z2505 49),Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5886,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z1735 u36 36),(R u39 Z2807 39),Z3885⟩,⟨⟨Z986,(R Z6212 u116 116),Z986,Z986⟩,(R u109 Z2110 109),(R u124 Z3085 124),Z4451⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5143,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1368,Z6620,Z1368,Z1368⟩,(R u109 Z2323 109),Z3463⟩,⟨⟨Z504,(R Z5410 u20 20),Z504,Z504⟩,(R u93 Z1528 93),(R u113 Z2558 113),Z3733⟩,⟨⟨(R u16 Z781 16),Z6000,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u100 Z1855 100),(R u113 Z2921 113),Z4115⟩,⟨⟨Z1095,Z6280,Z1095,Z1095⟩,Z2182,(R u109 (R u93 Z3147 93) 109),Z4551⟩⟩,⟨⟨⟨Z290,(R Z5234 u79 79),Z290,Z290⟩,⟨Z1419,Z6680,Z1419,Z1419⟩,(R u109 Z2363 109),Z3540⟩,⟨⟨Z562,Z5526,Z562,Z562⟩,(R u29 Z1567 29),(R (R (R Z2649 u36 36) u56 56) u60 60),Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6072,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1936,(R u124 Z2983 124),(R Z4212 u79 79)⟩,⟨⟨Z1158,(R Z6452 u88 88),Z1158,Z1158⟩,Z2209,Z3211,Z4731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4919,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,(R (R Z6472 u88 88) u116 116),Z1193,Z1193⟩,Z2223,Z3235⟩,⟨⟨Z300,(R Z5246 u79 79),Z300,Z300⟩,⟨(R (R Z1439 u20 20) u60 60),Z6704,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u45 Z2385 45),Z3570⟩,⟨⟨(R u16 Z570 16),Z5587,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u93 Z1583 93),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z3800⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6088,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1946,(R u124 Z2988 124),(R Z4235 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4951 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),Z6532,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2255,(R u124 Z3296 124)⟩,⟨⟨(R u8 Z363 8),(R Z5320 u20 20),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u124 Z1459 124),Z7361,(R u124 Z1459 124),(R u124 Z1459 124)⟩,Z2456,Z3637⟩,⟨⟨Z600,Z5738,Z600,Z600⟩,(R u49 (R u1 Z1669 1) 49),(R u120 Z2773 120),Z3873⟩,⟨⟨(R Z958 u20 20),Z6164,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u39 Z2001 39),(R u124 Z3032 124),Z4343⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5057 u20 20) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1332,(R Z6580 u116 116),Z1332,Z1332⟩,(R u45 Z2310 45),Z3326⟩,⟨⟨Z483,(R Z5371 u20 20),Z483,Z483⟩,(R u93 Z1496 93),(R u49 Z2523 49),Z3688⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5942,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1765,(R u120 Z2822 120),(R Z4056 u79 79)⟩,⟨⟨Z1029,Z6232,Z1029,Z1029⟩,Z2144,(R u124 Z3097 124),Z4527⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5197 u20 20) u79 79),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1386,Z6640,Z1386,Z1386⟩,(R u45 Z2330 45),Z3500⟩,⟨⟨Z530,Z5434,Z530,Z530⟩,(R u93 Z1533 93),(R u49 Z2579 49),Z3741⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z6020,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,(R u100 Z1866 100),Z2942,Z4155⟩,⟨⟨Z1119,Z6408,Z1119,Z1119⟩,Z2187,Z3175,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4924 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R Z6488 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2233,Z3260⟩,⟨⟨(R u39 Z320 39),(R Z5261 u79 79),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1445,(R Z6821 u88 88),Z1445,Z1445⟩,(R u45 Z2395 45),Z3585⟩,⟨⟨(R u16 Z578 16),Z5607,(R u16 Z578 16),(R u16 Z578 16)⟩,(R Z1604 u79 79),Z2731,Z3823⟩,⟨⟨Z922,Z6120,Z922,Z922⟩,Z1950,Z3012,(R Z4253 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),Z6541,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2272,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z5339 u20 20),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u29 Z1477 29),Z7588,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2486 u80 80),Z3644⟩,⟨⟨Z607,Z5752,Z607,Z607⟩,(R u113 (R u65 Z1695 65) 113),Z2777,Z3877⟩,⟨⟨Z968,Z6184,Z968,Z968⟩,(R u39 (R u8 Z2034 8) 39),Z3037,Z4379⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5072 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,Z6596,Z1353,Z1353⟩,(R u109 Z2315 109),Z3351⟩,⟨⟨Z492,(R Z5388 u20 20),Z492,Z492⟩,Z1500,(R u49 Z2528 49),Z3712⟩,⟨⟨(R Z719 u80 80),Z5964,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1817 u103 103),(R u120 Z2874 120),Z4080⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z6255,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z2156,(R u124 (R Z3102 u116 116) 124),Z4533⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5209 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,Z6652,Z1407,Z1407⟩,(R u45 Z2335 45),Z3527⟩,⟨⟨Z542,Z5509,Z542,Z542⟩,(R u29 Z1554 29),(R u49 Z2591 49),Z3761⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z6036,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,(R (R u100 Z1870 100) u116 116),Z2965,Z4187⟩,⟨⟨(R Z1142 u88 88),Z6424,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2194,Z3182,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4932 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1204 8),Z6500,(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2238,Z3267⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5267 u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1451,Z7029,Z1451,Z1451⟩,(R u109 Z2409 109),Z3613⟩,⟨⟨(R u16 Z582 16),Z5707,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u16 Z1625 16),Z2754,Z3848⟩,⟨⟨Z927,Z6136,Z927,Z927⟩,Z1972,(R Z3020 u60 60),(R Z4289 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4997,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,Z6556,Z1311,Z1311⟩,(R u124 (R u100 Z2282 100) 124),(R u120 Z3305 120)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5354 u20 20),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1485 93),Z7738,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2497 49),Z3671⟩,⟨⟨Z615,Z5852,Z615,Z615⟩,Z1729,(R u39 Z2801 39),Z3882⟩,⟨⟨Z980,Z6200,Z980,Z980⟩,(R u120 Z2070 120),(R u124 Z3079 124),Z4427⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R Z6608 u116 116),Z1357,Z1357⟩,(R u109 Z2319 109),Z3422⟩,⟨⟨Z501,(R Z5402 u20 20),Z501,Z501⟩,(R u29 Z1507 29),(R u113 Z2555 113),Z3719⟩,⟨⟨Z750,Z5988,Z750,Z750⟩,(R u100 Z1849 100),(R u120 (R (R Z2891 u88 88) u116 116) 120),Z4102⟩,⟨⟨(R u93 Z1082 93),Z6268,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2161,(R u45 (R u29 Z3115 29) 45),Z4547⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z5224 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1411,(R Z6668 u116 116),Z1411,Z1411⟩,(R u109 Z2360 109),Z3533⟩,⟨⟨Z554,Z5519,Z554,Z554⟩,(R u29 Z1564 29),(R u113 Z2615 113),Z3767⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z6060,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,(R u109 Z1906 109),(R u124 Z2973 124),(R Z4203 u79 79)⟩,⟨⟨Z1148,Z6440,Z1148,Z1148⟩,Z2203,Z3207,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4943 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z6516,Z1254,Z1254⟩,Z2242,(R u124 Z3291 124)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5305 u79 79),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u124 Z1455 124),Z7128,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u16 Z2442 16),Z3620⟩,⟨⟨Z593,Z5724,Z593,Z593⟩,(R Z1655 u80 80),(R u120 Z2762 120),Z3857⟩,⟨⟨Z933,(R Z6148 u116 116),Z933,Z933⟩,(R u39 Z1987 39),(R u124 Z3028 124),(R Z4305 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5011,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z6568,Z1322,Z1322⟩,(R u124 Z2287 124),(R u120 Z3310 120)⟩,⟨⟨(R u65 Z440 65),(R Z5362 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1490 93),(R u113 Z2506 113),Z3677⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5890,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R Z1736 u36 36),(R u120 Z2815 120),Z3886⟩,⟨⟨Z988,Z6216,Z988,Z988⟩,(R u109 Z2116 109),(R u124 Z3088 124),Z4467⟩⟩,⟨⟨⟨Z175,Z5146,Z175,Z175⟩,⟨Z1369,Z6624,Z1369,Z1369⟩,(R u109 Z2324 109),Z3464⟩,⟨⟨Z509,(R Z5411 u20 20),Z509,Z509⟩,(R u93 Z1529 93),Z2575,Z3735⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z6004,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R u100 Z1857 100),(R u113 Z2928 113),Z4119⟩,⟨⟨Z1102,Z6284,Z1102,Z1102⟩,Z2183,(R u109 (R u93 Z3150 93) 109),Z4552⟩⟩,⟨⟨⟨Z291,(R Z5236 u79 79),Z291,Z291⟩,⟨Z1425,Z6688,Z1425,Z1425⟩,(R u109 Z2364 109),Z3543⟩,⟨⟨(R Z563 u79 79),Z5536,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u29 Z1568 29),(R (R (R Z2650 u20 20) u56 56) u60 60),Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6074,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1937,(R u124 Z2984 124),(R Z4219 u79 79)⟩,⟨⟨Z1161,(R Z6456 u88 88),Z1161,Z1161⟩,Z2210,Z3216,(R Z4904 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19311 ok19311)
